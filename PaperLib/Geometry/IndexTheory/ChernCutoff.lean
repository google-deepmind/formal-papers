/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.ChernAnnulus
public import PaperLib.Geometry.IndexTheory.ChernFrame
public import PaperLib.Geometry.IndexTheory.ChernTransgression
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Local Radial Cutoffs, Local Annulus Forms, and Hessian Model Operators

This module defines the local normal-coordinate radial cutoff `TauCeti.localChernCutoff` and the
associated local annulus top form `TauCeti.localAnnulusForm` around a point `p` of a
`2r`-dimensional oriented smooth Riemannian manifold, proves their smoothness and support bounds,
and establishes helper lemmas for the local scaling limit:
* `TauCeti.exists_hessian_equiv`: represents the critical Hessian at a nondegenerate critical
  point as a symmetric automorphism `H : E ≃L[ℝ] E` whose annulus integral is
  `(-1) ^ manifoldMorseIndex f p`.
* `TauCeti.hasFDerivAt_unitField` and `TauCeti.norm_fderiv_unitField_le`: derivative formula and
  operator-norm bound for radial normalization `ζ ↦ ‖F ζ‖⁻¹ • F ζ`.
* `TauCeti.scaledBasisEquiv`, `TauCeti.mfderiv_smul_model`, and
  `TauCeti.isOrientationPreservingAt_smul`: scaling maps for normal-coordinate pullbacks.
-/

open Bundle CovariantDerivative FiberBundle Metric Set TauCeti.Manifold
open scoped ContDiff RealInnerProductSpace Manifold Topology

namespace TauCeti

public section

/-! ### Section 1: Local radial cutoff and local annulus form -/

section LocalCutoff

/-- Local smooth radial cutoff around `p` in normal coordinates of radius `R`: equals
`chernCutoff (ε⁻¹ * ‖log_p x‖)` on `exp_p '' ball 0 R` and `1` outside. -/
noncomputable def localChernCutoff (r : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
    [IsManifold (𝓡 (2 * r)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    (p : M) (R ε : ℝ) (x : M) : ℝ :=
  @ite _ (x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R) (Classical.propDecidable _)
    (chernCutoff (ε⁻¹ * ‖riemannianLog (𝓡 (2 * r)) M p (Metric.ball 0 R) x‖)) 1

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
  [IsManifold (𝓡 (2 * r)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

/-- Inside the normal ball `exp_p '' ball 0 R`, `localChernCutoff` evaluates the radial cutoff
on `ε⁻¹ * ‖log_p x‖`. -/
@[simp]
theorem localChernCutoff_apply_of_mem {p : M} {R ε : ℝ} {x : M}
    (hx : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R) :
    localChernCutoff r p R ε x =
      chernCutoff (ε⁻¹ * ‖riemannianLog (𝓡 (2 * r)) M p (Metric.ball 0 R) x‖) := by
  simp [localChernCutoff, hx]

/-- Outside the normal ball `exp_p '' ball 0 R`, `localChernCutoff` equals `1`. -/
@[simp]
theorem localChernCutoff_apply_of_not_mem {p : M} {R ε : ℝ} {x : M}
    (hx : x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R) :
    localChernCutoff r p R ε x = 1 := by
  simp [localChernCutoff, hx]

/-- `localChernCutoff` is everywhere nonnegative. -/
theorem localChernCutoff_nonneg (p : M) (R ε : ℝ) (x : M) :
    0 ≤ localChernCutoff r p R ε x := by
  by_cases hx : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R
  · rw [localChernCutoff_apply_of_mem hx]; exact chernCutoff_nonneg _
  · rw [localChernCutoff_apply_of_not_mem hx]; exact zero_le_one

/-- `localChernCutoff` is everywhere bounded above by `1`. -/
theorem localChernCutoff_le_one (p : M) (R ε : ℝ) (x : M) :
    localChernCutoff r p R ε x ≤ 1 := by
  by_cases hx : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R
  · rw [localChernCutoff_apply_of_mem hx]; exact chernCutoff_le_one _
  · rw [localChernCutoff_apply_of_not_mem hx]

/-- On `ball 0 R`, `localChernCutoff r p R ε (exp_p v) = chernCutoff (ε⁻¹ * ‖v‖)`. -/
theorem localChernCutoff_comp_exp {p : M} {R ε : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    {v : TangentSpace (𝓡 (2 * r)) p} (hv : v ∈ Metric.ball 0 R) :
    localChernCutoff r p R ε (riemannianExp (𝓡 (2 * r)) M p v) =
      chernCutoff (ε⁻¹ * ‖v‖) := by
  rw [localChernCutoff_apply_of_mem (mem_image_of_mem _ hv), hN.riemannianLog_riemannianExp hv]

/-- Inside `exp_p '' ball 0 ε`, `localChernCutoff` vanishes identically. -/
theorem localChernCutoff_eq_zero_of_mem_ball {p : M} {R ε : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hε : 0 < ε) (h2ε : 2 * ε < R)
    {x : M} (hx : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε) :
    localChernCutoff r p R ε x = 0 := by
  rcases hx with ⟨v, hv, rfl⟩
  have hvR : v ∈ Metric.ball (0 : TangentSpace (𝓡 (2 * r)) p) R := by
    rw [mem_ball_zero_iff] at hv ⊢; linarith
  rw [localChernCutoff_comp_exp hN hvR]
  apply chernCutoff_eq_zero
  rw [mem_ball_zero_iff] at hv
  have h1 : ε⁻¹ * ‖v‖ < 1 := by
    rw [inv_mul_lt_iff₀ hε]; linarith
  exact h1.le

/-- Outside `exp_p '' closedBall 0 (2 * ε)`, `localChernCutoff` equals `1`. -/
theorem localChernCutoff_eq_one_of_not_mem_closedBall {p : M} {R ε : ℝ}
    (hε : 0 < ε) {x : M}
    (hx : x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) :
    localChernCutoff r p R ε x = 1 := by
  by_cases hmem : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R
  · rw [localChernCutoff_apply_of_mem hmem]
    apply chernCutoff_eq_one
    set v := riemannianLog (𝓡 (2 * r)) M p (Metric.ball 0 R) x
    have hv_not : v ∉ Metric.closedBall (0 : TangentSpace (𝓡 (2 * r)) p) (2 * ε) := by
      intro hv
      apply hx
      exact ⟨v, hv, riemannianExp_riemannianLog hmem⟩
    rw [mem_closedBall_zero_iff, not_le] at hv_not
    rw [le_inv_mul_iff₀ hε]
    linarith
  · exact localChernCutoff_apply_of_not_mem hmem

/-- The closed normal ball image `exp_p '' closedBall 0 ρ` is compact for `ρ < R`. -/
theorem isCompact_image_closedBall_exp {p : M} {R ρ : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hρ : ρ < R) :
    IsCompact (riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 ρ) := by
  have hsub : Metric.closedBall (0 : TangentSpace (𝓡 (2 * r)) p) ρ ⊆ Metric.ball 0 R :=
    closedBall_subset_ball hρ
  exact (isCompact_closedBall 0 ρ).image_of_continuousOn fun v hv ↦
    (hN.isLocalDiffeomorphOn ⟨v, hsub hv⟩).contMDiffAt.continuousAt.continuousWithinAt

/-- The open normal ball image `exp_p '' ball 0 ρ` is open for `ρ ≤ R`. -/
theorem isOpen_image_ball_exp {p : M} {R ρ : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hρ : ρ ≤ R) :
    IsOpen (riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ρ) := by
  by_cases hρ0 : 0 < ρ
  · exact (hN.ball (ball_subset_ball hρ) hρ0).isOpen_image
  · rw [Metric.ball_eq_empty.mpr (not_lt.mp hρ0), image_empty]
    exact isOpen_empty

/-- `localChernCutoff` is globally smooth when `0 < ε` and `2 * ε < R`. -/
theorem contMDiff_localChernCutoff [T2Space M] {p : M} {R ε : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hε : 0 < ε) (h2ε : 2 * ε < R) :
    ContMDiff (𝓡 (2 * r)) 𝓘(ℝ) ∞ (localChernCutoff r p R ε) := by
  intro x
  by_cases hx : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 R
  · have hlog : ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ, TangentSpace (𝓡 (2 * r)) p) ∞
        (riemannianLog (𝓡 (2 * r)) M p (Metric.ball 0 R)) x :=
      hN.contMDiffOn_riemannianLog.contMDiffAt (hN.isOpen_image.mem_nhds hx)
    have hsm : ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ) ∞
        (fun z ↦ chernCutoff ‖ε⁻¹ • riemannianLog (𝓡 (2 * r)) M p (Metric.ball 0 R) z‖) x :=
      (contDiff_chernCutoff_norm.comp
        (contDiff_const_smul ε⁻¹)).contMDiff.contMDiffAt.comp x hlog
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hN.isOpen_image.mem_nhds hx] with z hz
    rw [localChernCutoff_apply_of_mem hz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  · have hcl : IsClosed (riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) :=
      (isCompact_image_closedBall_exp hN h2ε).isClosed
    have hx' : x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε) :=
      fun h ↦ hx (image_mono (closedBall_subset_ball h2ε) h)
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hx'] with z hz
    exact localChernCutoff_eq_one_of_not_mem_closedBall hε hz

/-- The local annulus top form `d(localChernCutoff r p R ε) ∧ chernTransgressionForm o hr s`. -/
noncomputable def localAnnulusForm [T2Space M]
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (p : M) (R ε : ℝ) (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) :
    RoughForm (𝓡 (2 * r)) M ℝ (2 * r) :=
  castForm (by omega : 0 + 1 + (2 * r - 1) = 2 * r)
    ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε))).wedge
      (chernTransgressionForm o hr s))

/-- Defining formula for `localAnnulusForm`. -/
theorem localAnnulusForm_def [T2Space M]
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    (p : M) (R ε : ℝ) (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) :
    localAnnulusForm o hr p R ε s =
      castForm (by omega : 0 + 1 + (2 * r - 1) = 2 * r)
        ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε))).wedge
          (chernTransgressionForm o hr s)) := by rfl

/-- `d(localChernCutoff r p R ε)` vanishes on `exp_p '' ball 0 ε`. -/
theorem mextDeriv_localChernCutoff_eq_zero_of_mem_ball {p : M} {R ε : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hε : 0 < ε) (h2ε : 2 * ε < R)
    {x : M} (hx : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε) :
    mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε)) x = 0 := by
  have hopen : IsOpen (riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε) :=
    isOpen_image_ball_exp hN (by linarith)
  rw [mextDeriv_ofFunction_apply_eq_zero_iff]
  have hev : localChernCutoff r p R ε =ᶠ[𝓝 x] Function.const M (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact localChernCutoff_eq_zero_of_mem_ball hN hε h2ε hz
  have hmf : mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (localChernCutoff r p R ε) x =
      mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (Function.const M (0 : ℝ)) x := hev.mfderiv_eq
  rw [hmf]
  exact mfderiv_const

/-- `d(localChernCutoff r p R ε)` vanishes outside `exp_p '' closedBall 0 (2 * ε)`. -/
theorem mextDeriv_localChernCutoff_eq_zero_of_not_mem_closedBall [T2Space M] {p : M} {R ε : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hε : 0 < ε) (h2ε : 2 * ε < R)
    {x : M} (hx : x ∉ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) :
    mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε)) x = 0 := by
  have hcl : IsClosed (riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) :=
    (isCompact_image_closedBall_exp hN h2ε).isClosed
  rw [mextDeriv_ofFunction_apply_eq_zero_iff]
  have hev : localChernCutoff r p R ε =ᶠ[𝓝 x] Function.const M (1 : ℝ) := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz
    exact localChernCutoff_eq_one_of_not_mem_closedBall hε hz
  have hmf : mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (localChernCutoff r p R ε) x =
      mfderiv (𝓡 (2 * r)) 𝓘(ℝ) (Function.const M (1 : ℝ)) x := hev.mfderiv_eq
  rw [hmf]
  exact mfderiv_const

/-- The topological support of `localAnnulusForm` lies in `exp_p '' closedBall 0 (2 * ε)`. -/
theorem tsupport_localAnnulusForm_subset [T2Space M]
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {p : M} {R ε : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hε : 0 < ε) (h2ε : 2 * ε < R)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) :
    _root_.tsupport (α := EuclideanSpace ℝ (Fin (2 * r)) [⋀^Fin (2 * r)]→L[ℝ] ℝ)
      (localAnnulusForm o hr p R ε s) ⊆
      riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε) := by
  refine closure_minimal (fun x hx ↦ ?_) (isCompact_image_closedBall_exp hN h2ε).isClosed
  by_contra hnot
  apply hx
  ext v
  change localAnnulusForm o hr p R ε s x v = 0
  rw [localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
    mextDeriv_localChernCutoff_eq_zero_of_not_mem_closedBall hN hε h2ε hnot]
  simp

/-- `localAnnulusForm` is globally smooth whenever `s` is smooth on an open set containing the
closed normal annulus `exp_p '' (closedBall 0 (2 * ε) \ ball 0 ε)`. -/
theorem isSmoothForm_localAnnulusForm [T2Space M]
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {p : M} {R ε : ℝ}
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (Metric.ball 0 R))
    (hε : 0 < ε) (h2ε : 2 * ε < R)
    {U : Set M} (hU : IsOpen U)
    (hsub : riemannianExp (𝓡 (2 * r)) M p ''
      (Metric.closedBall 0 (2 * ε) \ Metric.ball 0 ε) ⊆ U)
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U) :
    IsSmoothForm (𝓡 (2 * r)) ∞ (localAnnulusForm o hr p R ε s) := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  rw [isSmoothForm_def]
  intro x
  by_cases h1 : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.ball 0 ε
  · have hopen := isOpen_image_ball_exp hN (by linarith : ε ≤ R)
    have hzero : ∀ᶠ z in 𝓝 x, localAnnulusForm o hr p R ε s z = 0 := by
      filter_upwards [hopen.mem_nhds h1] with z hz
      ext v
      change localAnnulusForm o hr p R ε s z v = 0
      rw [localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
        mextDeriv_localChernCutoff_eq_zero_of_mem_ball hN hε h2ε hz]
      simp
    have hmk : (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) z
        (localAnnulusForm o hr p R ε s z)) =ᶠ[𝓝 x]
        fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) z 0 :=
      hzero.mono fun z hz ↦ by simp [hz]
    exact (contMDiff_zeroSection ℝ
      (fun z : M ↦ TangentSpace (𝓡 (2 * r)) z [⋀^Fin (2 * r)]→L[ℝ] ℝ)
      x).congr_of_eventuallyEq hmk
  · by_cases h2 : x ∈ riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)
    · have hxU : x ∈ U := by
        rcases h2 with ⟨v, hv, rfl⟩
        exact hsub ⟨v, ⟨hv, fun hvb ↦ h1 ⟨v, hvb, rfl⟩⟩, rfl⟩
      have hdχ : ContMDiffAt (𝓡 (2 * r))
          ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (0 + 1)]→L[ℝ] ℝ)) ∞
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin (0 + 1)]→L[ℝ] ℝ) z
            (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε)) z)) x := by
        have hsm : IsSmoothForm (𝓡 (2 * r)) ∞
            (RoughForm.ofFunction (𝓡 (2 * r)) (localChernCutoff r p R ε)) :=
          (isSmoothForm_ofFunction_iff (n := ∞)).2 (contMDiff_localChernCutoff hN hε h2ε)
        exact (isSmoothForm_def _ _ |>.mp
          (isSmoothForm_mextDeriv hsm (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))) x
      have hη : ContMDiffAt (𝓡 (2 * r))
          ((𝓡 (2 * r)).prod 𝓘(ℝ, E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) z
            (chernTransgressionForm o hr s z)) x :=
        contMDiffAt_chernTransgressionForm o hr hU hxU hs
      exact contMDiffAt_castForm (by omega : 0 + 1 + (2 * r - 1) = 2 * r)
        (by
          simpa only [RoughForm.wedge_def] using
            hdχ.wedgeWith_form (ContinuousLinearMap.mul ℝ ℝ) hη)
    · have hcl : IsClosed (riemannianExp (𝓡 (2 * r)) M p '' Metric.closedBall 0 (2 * ε)) :=
        (isCompact_image_closedBall_exp hN h2ε).isClosed
      have hzero : ∀ᶠ z in 𝓝 x, localAnnulusForm o hr p R ε s z = 0 := by
        filter_upwards [hcl.isOpen_compl.mem_nhds h2] with z hz
        ext v
        change localAnnulusForm o hr p R ε s z v = 0
        rw [localAnnulusForm_def, castForm_apply, RoughForm.wedge_apply,
          mextDeriv_localChernCutoff_eq_zero_of_not_mem_closedBall hN hε h2ε hz]
        simp
      have hmk : (fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) z
          (localAnnulusForm o hr p R ε s z)) =ᶠ[𝓝 x]
          fun z ↦ TotalSpace.mk' (E [⋀^Fin (2 * r)]→L[ℝ] ℝ) z 0 :=
        hzero.mono fun z hz ↦ by simp [hz]
      exact (contMDiff_zeroSection ℝ
        (fun z : M ↦ TangentSpace (𝓡 (2 * r)) z [⋀^Fin (2 * r)]→L[ℝ] ℝ)
        x).congr_of_eventuallyEq hmk

end LocalCutoff

/-! ### Section 2: Critical Hessian operator in an orthonormal basis -/

section HessianOperator

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

/-- Represent `criticalHessian (𝓡 (2 * r)) f p` in an orthonormal basis `b` of `T_p M` as a
symmetric invertible operator `H : E ≃L[ℝ] E` whose flat annulus integral equals
`(-1) ^ manifoldMorseIndex (𝓡 (2 * r)) f p`. -/
theorem exists_hessian_equiv (hr : 1 ≤ r)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (2 * r)) 𝓘(ℝ) ∞ f)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint (𝓡 (2 * r)) f p)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p)) :
    ∃ H : EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * r)),
      (∀ v w : EuclideanSpace ℝ (Fin (2 * r)),
        ⟪H v, w⟫ = criticalHessian (𝓡 (2 * r)) f p (b.repr.symm v) (b.repr.symm w)) ∧
      integralTopForm (stdOrientation r) (chernAnnulusForm hr H) =
        (-1 : ℝ) ^ manifoldMorseIndex (𝓡 (2 * r)) f p := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let h2 : ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ) 2 f p := (hf p).of_le (by simp)
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E (TangentSpace (𝓡 (2 * r)) p) ℝ).flip
      b.repr.symm.toContinuousLinearMap).comp
      ((criticalHessian (𝓡 (2 * r)) f p).comp b.repr.symm.toContinuousLinearMap)
  let Hlin : E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp B
  have hHlin (v w : E) :
      ⟪Hlin v, w⟫ = criticalHessian (𝓡 (2 * r)) f p (b.repr.symm v) (b.repr.symm w) := by
    change ⟪(InnerProductSpace.toDual ℝ E).symm (B v), w⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hsymm : (Hlin : E →ₗ[ℝ] E).IsSymmetric := by
    intro v w
    change ⟪Hlin v, w⟫ = ⟪v, Hlin w⟫
    rw [hHlin, real_inner_comm, hHlin, criticalHessian_apply_swap h2]
  have hinj : Function.Injective (Hlin : E →ₗ[ℝ] E) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hzero : criticalHessian (𝓡 (2 * r)) f p (b.repr.symm v) = 0 := by
      ext w'
      have hvw := hHlin v (b.repr w')
      rw [LinearIsometryEquiv.symm_apply_apply] at hvw
      rw [← hvw]
      change ⟪(Hlin : E →ₗ[ℝ] E) v, b.repr w'⟫ = 0
      rw [hv, inner_zero_left]
    have hbv : b.repr.symm v = 0 :=
      hp.isInvertible_criticalHessian.injective (hzero.trans (map_zero _).symm)
    exact b.repr.symm.injective (hbv.trans (map_zero _).symm)
  have hbij : Function.Bijective (Hlin : E →ₗ[ℝ] E) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let H : E ≃L[ℝ] E := (LinearEquiv.ofBijective (Hlin : E →ₗ[ℝ] E) hbij).toContinuousLinearEquiv
  have hH_apply (v : E) : H v = Hlin v := rfl
  refine ⟨H, fun v w ↦ by rw [hH_apply, hHlin], ?_⟩
  rw [integralTopForm_chernAnnulusForm hr H]
  let QT : _root_.QuadraticForm ℝ (TangentSpace (𝓡 (2 * r)) p) :=
    (criticalHessian (𝓡 (2 * r)) f p).toBilinForm.toQuadraticMap
  let QE : _root_.QuadraticForm ℝ E := QT.comp b.repr.symm.toLinearMap
  have hQE (v : E) : QE v = ⟪H v, v⟫ := by
    rw [hH_apply, hHlin]
    rfl
  have hHsymm : (H : E →ₗ[ℝ] E).IsSymmetric := hsymm
  rw [det_sign_eq_neg_one_pow_sigNeg H hHsymm QE hQE]
  congr 1
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
  have heqv : QE.Equivalent QT := ⟨⟨b.repr.symm.toLinearEquiv, fun _ ↦ rfl⟩⟩
  exact heqv.sigNeg_eq

end HessianOperator

/-! ### Section 3: Radial normalization derivative and scaling maps -/

section UnitDerivAndScaling

/-- Derivative of the radial normalization `ζ ↦ ‖F ζ‖⁻¹ • F ζ` at a point where `F z ≠ 0`. -/
theorem hasFDerivAt_unitField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {F' : E →L[ℝ] E} {z : E}
    (hF : HasFDerivAt F F' z) (hFz : F z ≠ 0) :
    HasFDerivAt (fun ζ ↦ ‖F ζ‖⁻¹ • F ζ)
      (‖F z‖⁻¹ • F' - (‖F z‖⁻¹ ^ 3 • ((innerSL ℝ (F z)).comp F')).smulRight (F z)) z := by
  have hsq : HasFDerivAt (fun w : E ↦ ⟪w, w⟫) ((2 : ℝ) • innerSL ℝ (F z)) (F z) := by
    have h := (hasFDerivAt_id (F z)).inner ℝ (hasFDerivAt_id (F z))
    refine h.congr_fderiv ?_
    ext v
    simp [two_smul, real_inner_comm]
  have hpos : 0 < ⟪F z, F z⟫ := real_inner_self_pos.mpr hFz
  have hnorm0 : HasFDerivAt (fun w : E ↦ ‖w‖) (‖F z‖⁻¹ • innerSL ℝ (F z)) (F z) := by
    have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt (f := fun w : E ↦ ⟪w, w⟫)
      (F z) hsq
    have heq : ((fun x : ℝ ↦ √x) ∘ fun w : E ↦ ⟪w, w⟫) = fun w ↦ ‖w‖ :=
      funext fun w ↦ (norm_eq_sqrt_real_inner w).symm
    rw [heq] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ← norm_eq_sqrt_real_inner]
    ring
  have hnorm : HasFDerivAt (fun ζ ↦ ‖F ζ‖) (‖F z‖⁻¹ • ((innerSL ℝ (F z)).comp F')) z := by
    have hc := hnorm0.comp z hF
    refine hc.congr_fderiv ?_
    ext v; simp
  have hinv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hFz)).comp_hasFDerivAt z hnorm
  have hsmul := hinv.smul hF
  have hfun : (fun ζ ↦ ‖F ζ‖⁻¹ • F ζ) = ((fun t : ℝ ↦ t⁻¹) ∘ fun ζ ↦ ‖F ζ‖) • F :=
    funext fun ζ ↦ (Pi.smul_apply' ζ ((fun t : ℝ ↦ t⁻¹) ∘ fun ζ ↦ ‖F ζ‖) F).symm
  rw [hfun]
  refine hsmul.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Function.comp_apply, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  field_simp [norm_ne_zero_iff.mpr hFz]

/-- Norm bound on the derivative of the radial normalization `ζ ↦ ‖F ζ‖⁻¹ • F ζ`. -/
theorem norm_fderiv_unitField_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {F' : E →L[ℝ] E} {z : E}
    (hF : HasFDerivAt F F' z) (hFz : F z ≠ 0) (v : E) :
    ‖fderiv ℝ (fun ζ ↦ ‖F ζ‖⁻¹ • F ζ) z v‖ ≤ 2 * ‖F z‖⁻¹ * ‖F' v‖ := by
  rw [(hasFDerivAt_unitField hF hFz).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  calc ‖‖F z‖⁻¹ • F' v - (‖F z‖⁻¹ ^ 3 * ⟪F z, F' v⟫) • F z‖
      ≤ ‖‖F z‖⁻¹ • F' v‖ + ‖(‖F z‖⁻¹ ^ 3 * ⟪F z, F' v⟫) • F z‖ := norm_sub_le _ _
    _ = ‖F z‖⁻¹ * ‖F' v‖ + ‖F z‖⁻¹ ^ 3 * |⟪F z, F' v⟫| * ‖F z‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) 3)]
    _ ≤ ‖F z‖⁻¹ * ‖F' v‖ + ‖F z‖⁻¹ ^ 3 * (‖F z‖ * ‖F' v‖) * ‖F z‖ := by
      gcongr
      exact abs_real_inner_le_norm (F z) (F' v)
    _ = 2 * ‖F z‖⁻¹ * ‖F' v‖ := by
      have hne : ‖F z‖ ≠ 0 := norm_ne_zero_iff.mpr hFz
      field_simp [hne]
      ring

/-- Continuous linear scaling equivalence `z ↦ b.repr.symm (ε • z)` for `ε ≠ 0`. -/
noncomputable def scaledBasisEquiv {r : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    {p : M} (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    {ε : ℝ} (hε : ε ≠ 0) :
    EuclideanSpace ℝ (Fin (2 * r)) ≃L[ℝ] TangentSpace (𝓡 (2 * r)) p :=
  { toFun := fun z ↦ b.repr.symm (ε • z)
    invFun := fun v ↦ ε⁻¹ • b.repr v
    map_add' := fun x y ↦ by rw [smul_add, map_add]
    map_smul' := fun c x ↦ by rw [smul_comm, map_smul]; rfl
    left_inv := fun z ↦ by simp [smul_smul, inv_mul_cancel₀ hε]
    right_inv := fun v ↦ by simp [smul_smul, mul_inv_cancel₀ hε]
    continuous_toFun := b.repr.symm.continuous.comp (continuous_const_smul ε)
    continuous_invFun := (continuous_const_smul ε⁻¹).comp b.repr.continuous }

/-- Evaluation formula for `scaledBasisEquiv`. -/
@[simp]
theorem scaledBasisEquiv_apply {r : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    {p : M} (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    {ε : ℝ} (hε : ε ≠ 0) (z : EuclideanSpace ℝ (Fin (2 * r))) :
    scaledBasisEquiv b hε z = b.repr.symm (ε • z) := by
  simp [scaledBasisEquiv]

/-- On a model space, `mfderiv (z ↦ ε • z) z = ε • id`. -/
theorem mfderiv_smul_model {r : ℕ} {ε : ℝ} (z : EuclideanSpace ℝ (Fin (2 * r))) :
    mfderiv (𝓡 (2 * r)) (𝓡 (2 * r))
      (fun ζ : EuclideanSpace ℝ (Fin (2 * r)) ↦ ε • ζ) z =
      ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * r))) := by
  have hf : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin (2 * r)) ↦ ε • ζ)
      (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * r)))) z :=
    (hasFDerivAt_id z).const_smul ε
  rw [mfderiv_eq_fderiv, hf.fderiv]
  rfl

/-- Positive scaling `z ↦ ε • z` preserves the standard orientation on `ℝ^{2r}`. -/
theorem isOrientationPreservingAt_smul {r : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin (2 * r))) :
    Manifold.Orientation.IsOrientationPreservingAt (stdOrientation r) (stdOrientation r)
      (fun ζ : EuclideanSpace ℝ (Fin (2 * r)) ↦ ε • ζ) z := by
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let L : E ≃L[ℝ] E :=
    { toFun := fun ζ ↦ ε • ζ
      invFun := fun ζ ↦ ε⁻¹ • ζ
      map_add' := fun x y ↦ smul_add ε x y
      map_smul' := fun c x ↦ smul_comm ε c x
      left_inv := fun ζ ↦ by simp [smul_smul, inv_mul_cancel₀ hε.ne']
      right_inv := fun ζ ↦ by simp [smul_smul, mul_inv_cancel₀ hε.ne']
      continuous_toFun := continuous_const_smul ε
      continuous_invFun := continuous_const_smul ε⁻¹ }
  have hdet : 0 < LinearMap.det (L : E →ₗ[ℝ] E) := by
    have hL : (L : E →ₗ[ℝ] E) = ε • LinearMap.id := by ext ζ; rfl
    rw [hL, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hε _
  exact Manifold.Orientation.isOrientationPreservingAt_of_det_pos (stdOrientation r) L hdet z

end UnitDerivAndScaling

end

end TauCeti

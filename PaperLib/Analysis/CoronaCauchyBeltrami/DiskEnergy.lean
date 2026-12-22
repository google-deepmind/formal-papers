/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DiskCarleson
public import TauCeti.Analysis.Green.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Green.Examples.Disk.Basic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Disk Green Identities and Carleson Energy Measures

This module proves disk Green's theorem for `C¹` fields on open neighborhoods of disks,
the planar Laplacian identity `Δ(|f|²) = 4 |f'|²` for holomorphic functions, and a single
master Möbius-weighted Green–Laplacian energy identity on the unit disk.

As direct corollaries we obtain:
1. Parseval Littlewood–Paley energy bound `∫_𝔻 |h'|² (1 - |z|²) dA ≤ π ∫_𝕋 |h|²`,
2. Carleson measure bound for `|f'|² (1 - |z|²) dA` (in particular for finite Blaschke products,
   with universal Carleson constant `400`),
3. Carleson measure bound for `(1 - |z|²) Δu dA` and `(1 - |z|) Δu dA` for smooth bounded-below
   subharmonic functions vanishing on the unit circle.
-/

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Real

namespace Complex

/-! ### 1. Disk Green's Theorem for Local `C¹` Fields -/

section DiskGreen

local instance instFactFinrankRealComplex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by rw [Complex.finrank_real_complex]⟩

private lemma exists_smooth_cutoff_ball {R : ℝ} (hR : 1 < R) :
    ∃ ψ : ℂ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ z ∈ ball (0 : ℂ) ((2 + R) / 3), ψ z = 1) ∧
      (∀ z : ℂ, (1 + 2 * R) / 3 ≤ ‖z‖ → ψ z = 0) := by
  let a : ℝ := (2 + R) / 3
  let b : ℝ := (1 + 2 * R) / 3
  have ha1 : 1 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have ha0 : 0 < a := by linarith
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  let ψ : ℂ → ℝ := fun z ↦
    Real.smoothTransition ((b ^ 2 - (z.re ^ 2 + z.im ^ 2)) / (b ^ 2 - a ^ 2))
  refine ⟨ψ, ?_, ?_, ?_⟩
  · have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2) :=
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.sub hnsq).div_const _)
  · intro z hz
    have hzn : ‖z‖ < a := mem_ball_zero_iff.mp hz
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hge : 1 ≤ (b ^ 2 - (z.re ^ 2 + z.im ^ 2)) / (b ^ 2 - a ^ 2) := by
      rw [hsq, one_le_div hden]
      nlinarith [norm_nonneg z]
    exact Real.smoothTransition.one_of_one_le hge
  · intro z hz
    have hbz : b ≤ ‖z‖ := hz
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hle : (b ^ 2 - (z.re ^ 2 + z.im ^ 2)) / (b ^ 2 - a ^ 2) ≤ 0 := by
      rw [hsq, div_nonpos_iff]
      exact Or.inr ⟨by nlinarith [norm_nonneg z, ha0], hden.le⟩
    exact Real.smoothTransition.zero_of_nonpos hle

private lemma contDiff_mul_cutoff {R : ℝ} (hR : 1 < R) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) R)) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ0 : ∀ z : ℂ, (1 + 2 * R) / 3 ≤ ‖z‖ → ψ z = 0) :
    ContDiff ℝ 1 (fun z ↦ ψ z * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < R
  · have hfa : ContDiffAt ℝ 1 f z :=
      hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
    exact (hψ.of_le (by simp)).contDiffAt.mul hfa
  · have hlt : (1 + 2 * R) / 3 < ‖z‖ := by linarith
    have hev : (fun w ↦ ψ w * f w) =ᶠ[𝓝 z] 0 := by
      have hopen : IsOpen {w : ℂ | (1 + 2 * R) / 3 < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hlt] with w hw
      simp [hψ0 w hw.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma hasDerivAt_unitDiskBoundaryLoop_coe {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ (TauCeti.Green.unitDiskBoundaryLoop.extend s).val.val)
      (2 * Real.pi * Complex.I * (Circle.exp (2 * Real.pi * t - Real.pi) : ℂ)) t := by
  have he : (fun s ↦ (TauCeti.Green.unitDiskBoundaryLoop.extend s).val.val) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ Complex.exp (((2 * Real.pi * s - Real.pi : ℝ) : ℂ) * Complex.I)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [TauCeti.Green.unitDiskBoundaryLoop_extend hs]
    exact (TauCeti.sphereDiffeomorphBoundaryClosedBall_apply_coe _).trans (Circle.coe_exp _)
  have hθ : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s - Real.pi) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (((2 * Real.pi * s - Real.pi : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((2 * Real.pi * t - Real.pi : ℝ) : ℂ) * Complex.I) *
        ((2 * Real.pi : ℂ) * Complex.I)) t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hθ).mul_const Complex.I).cexp
  refine (hcomp.congr_of_eventuallyEq he).congr_deriv ?_
  rw [Circle.coe_exp]
  ring

private lemma intervalIntegral_circleExp_eq_unitAddCircle (g : ℂ → ℝ) :
    (∫ t in (0 : ℝ)..1, g (Circle.exp (2 * Real.pi * t - Real.pi) : ℂ)) =
      ∫ s : UnitAddCircle, g (AddCircle.toCircle s : ℂ) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ g (Circle.exp θ : ℂ)) (2 * Real.pi) := by
    intro θ
    change g (Circle.exp (θ + 2 * Real.pi) : ℂ) = g (Circle.exp θ : ℂ)
    rw [Circle.periodic_exp]
  have h1 : (∫ t in (0 : ℝ)..1, g (Circle.exp (2 * Real.pi * t - Real.pi) : ℂ)) =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..(Real.pi), g (Circle.exp θ : ℂ) := by
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun θ : ℝ ↦ g (Circle.exp θ : ℂ)) (a := (0 : ℝ)) (b := 1)
      (by positivity : (2 * Real.pi : ℝ) ≠ 0) Real.pi
    have ha : 2 * Real.pi * 0 - Real.pi = -Real.pi := by ring
    have hb : 2 * Real.pi * 1 - Real.pi = Real.pi := by ring
    rw [ha, hb] at hsub
    exact hsub
  have h2 : (∫ θ in (-Real.pi)..(Real.pi), g (Circle.exp θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Circle.exp θ : ℂ) := by
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    have ha : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have hb : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [ha, hb] at hshift
    exact hshift
  have h3 : (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Circle.exp θ : ℂ) =
      Real.circleAverage g 0 1 := by
    rw [Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [circleMap, Circle.coe_exp]
  have h4 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h4
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [h1, h2, h3, hvol, h4]

private lemma green_curl_eq (P Q : ℂ → ℝ) (z : ℂ) :
    TauCeti.Green.curl P Q z = fderiv ℝ Q z (1 : ℂ) - fderiv ℝ P z Complex.I := rfl

private lemma green_circulationFun_eq (P Q : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    TauCeti.Green.circulationFun P Q γ t =
      P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im := rfl

/-- Green's theorem on the open unit disk for `C¹` fields defined on a slightly larger disk. -/
public theorem green_unitDisk_of_contDiffOn {R : ℝ} (hR : 1 < R) {P Q : ℂ → ℝ}
    (hP : ContDiffOn ℝ 1 P (ball (0 : ℂ) R)) (hQ : ContDiffOn ℝ 1 Q (ball (0 : ℂ) R)) :
    (∫ z in ball (0 : ℂ) 1, TauCeti.Green.curl P Q z) =
      2 * Real.pi * ∫ t : UnitAddCircle,
        (-P (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ).im +
          Q (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ).re) := by
  obtain ⟨ψ, hψ_cd, hψ1, hψ0⟩ := exists_smooth_cutoff_ball hR
  let P' : ℂ → ℝ := fun z ↦ ψ z * P z
  let Q' : ℂ → ℝ := fun z ↦ ψ z * Q z
  have hP' : ContDiff ℝ 1 P' := contDiff_mul_cutoff hR hP hψ_cd hψ0
  have hQ' : ContDiff ℝ 1 Q' := contDiff_mul_cutoff hR hQ hψ_cd hψ0
  have ha1 : 1 < (2 + R) / 3 := by linarith
  have heq_nhds : ∀ z ∈ closedBall (0 : ℂ) 1, P' =ᶠ[𝓝 z] P ∧ Q' =ᶠ[𝓝 z] Q := by
    intro z hz
    have hzm : z ∈ ball (0 : ℂ) ((2 + R) / 3) := closedBall_subset_ball ha1 hz
    constructor
    · filter_upwards [isOpen_ball.mem_nhds hzm] with w hw
      simp [P', hψ1 w hw]
    · filter_upwards [isOpen_ball.mem_nhds hzm] with w hw
      simp [Q', hψ1 w hw]
  have hcurl_eq : ∀ z ∈ closedBall (0 : ℂ) 1,
      TauCeti.Green.curl P' Q' z = TauCeti.Green.curl P Q z := by
    intro z hz
    obtain ⟨hPz, hQz⟩ := heq_nhds z hz
    simp only [green_curl_eq, hQz.fderiv_eq, hPz.fderiv_eq]
  have hgreen := (TauCeti.Green.green_unitDisk P' Q' hP' hQ').2.2
  have hae_ball : (ball (0 : ℂ) 1 : Set ℂ) =ᵐ[volume] closedBall (0 : ℂ) 1 := by
    have hdiff : closedBall (0 : ℂ) 1 \ ball (0 : ℂ) 1 = sphere (0 : ℂ) 1 :=
      closedBall_sdiff_ball
    have hempty : ball (0 : ℂ) 1 \ closedBall (0 : ℂ) 1 = ∅ :=
      sdiff_eq_empty.mpr ball_subset_closedBall
    rw [ae_eq_set]
    constructor
    · rw [hempty]; exact measure_empty
    · rw [hdiff]; exact Measure.addHaar_sphere volume 0 1
  have hlhs : (∫ z in ball (0 : ℂ) 1, TauCeti.Green.curl P Q z) =
      ∫ z in closedBall (0 : ℂ) 1, TauCeti.Green.curl P' Q' z := by
    rw [setIntegral_congr_set hae_ball]
    exact (setIntegral_congr_fun measurableSet_closedBall hcurl_eq).symm
  rw [hlhs, hgreen, TauCeti.Green.curveIntegral_oneForm_eq]
  let g : ℂ → ℝ := fun w ↦ -P w * w.im + Q w * w.re
  have hloop_ae : ∀ t ∈ Ioo (0 : ℝ) 1,
      TauCeti.Green.circulationFun P' Q'
        (TauCeti.Green.unitDiskBoundaryLoop.map
          (continuous_subtypeVal.comp continuous_subtypeVal)).extend t =
        2 * Real.pi * g (Circle.exp (2 * Real.pi * t - Real.pi) : ℂ) := by
    intro t ht
    have hmap_ext : (TauCeti.Green.unitDiskBoundaryLoop.map
        (continuous_subtypeVal.comp continuous_subtypeVal)).extend =
        fun s ↦ (TauCeti.Green.unitDiskBoundaryLoop.extend s).val.val := by
      ext s
      rfl
    rw [hmap_ext, green_circulationFun_eq]
    have hpt : (TauCeti.Green.unitDiskBoundaryLoop.extend t).val.val =
        (Circle.exp (2 * Real.pi * t - Real.pi) : ℂ) := by
      rw [TauCeti.Green.unitDiskBoundaryLoop_extend (Ioo_subset_Icc_self ht)]
      exact TauCeti.sphereDiffeomorphBoundaryClosedBall_apply_coe _
    have hder := (hasDerivAt_unitDiskBoundaryLoop_coe ht).deriv
    rw [hder, hpt]
    set w : ℂ := (Circle.exp (2 * Real.pi * t - Real.pi) : ℂ)
    have hw_cl : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]
    have hPw : P' w = P w := (heq_nhds w hw_cl).1.eq_of_nhds
    have hQw : Q' w = Q w := (heq_nhds w hw_cl).2.eq_of_nhds
    have hre : (2 * Real.pi * Complex.I * w).re = -(2 * Real.pi) * w.im := by
      simp [Complex.mul_re, Complex.mul_im]
    have him : (2 * Real.pi * Complex.I * w).im = 2 * Real.pi * w.re := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hPw, hQw, hre, him]
    dsimp [g]
    ring
  have hint_eq :
      (∫ t in (0 : ℝ)..1, TauCeti.Green.circulationFun P' Q'
        (TauCeti.Green.unitDiskBoundaryLoop.map
          (continuous_subtypeVal.comp continuous_subtypeVal)).extend t) =
      ∫ t in (0 : ℝ)..1, 2 * Real.pi * g (Circle.exp (2 * Real.pi * t - Real.pi) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]
      have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with t ht hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    filter_upwards [hIoo] with t ht hmem
    exact hloop_ae t (ht hmem)
  rw [hint_eq, intervalIntegral.integral_const_mul,
    intervalIntegral_circleExp_eq_unitAddCircle g]

/-- Green's theorem on an arbitrary disk `ball 0 r` (`0 < r < R`) for `C¹` fields on `ball 0 R`. -/
public theorem green_ball_of_contDiffOn {r R : ℝ} (hr : 0 < r) (hrR : r < R) {P Q : ℂ → ℝ}
    (hP : ContDiffOn ℝ 1 P (ball (0 : ℂ) R)) (hQ : ContDiffOn ℝ 1 Q (ball (0 : ℂ) R)) :
    (∫ z in ball (0 : ℂ) r, TauCeti.Green.curl P Q z) =
      2 * Real.pi * r * ∫ t : UnitAddCircle,
        (-P ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ).im +
          Q ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ).re) := by
  let Pr : ℂ → ℝ := fun w ↦ P (r • w)
  let Qr : ℂ → ℝ := fun w ↦ Q (r • w)
  have hR' : 1 < R / r := (one_lt_div hr).mpr hrR
  have hmaps : MapsTo (fun w : ℂ ↦ r • w) (ball (0 : ℂ) (R / r)) (ball (0 : ℂ) R) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    have hlt : ‖w‖ < R / r := mem_ball_zero_iff.mp hw
    exact (lt_div_iff₀' hr).mp hlt
  have hsmul_cd : ContDiffOn ℝ 1 (fun w : ℂ ↦ r • w) (ball (0 : ℂ) (R / r)) :=
    (contDiff_const_smul r).contDiffOn
  have hPr : ContDiffOn ℝ 1 Pr (ball (0 : ℂ) (R / r)) := hP.comp hsmul_cd hmaps
  have hQr : ContDiffOn ℝ 1 Qr (ball (0 : ℂ) (R / r)) := hQ.comp hsmul_cd hmaps
  have hcurl_scale : ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.Green.curl Pr Qr w = r * TauCeti.Green.curl P Q (r • w) := by
    intro w hw
    have hwm : r • w ∈ ball (0 : ℂ) R :=
      hmaps (ball_subset_ball hR'.le hw)
    have hPd : DifferentiableAt ℝ P (r • w) :=
      (hP.contDiffAt (isOpen_ball.mem_nhds hwm)).differentiableAt one_ne_zero
    have hQd : DifferentiableAt ℝ Q (r • w) :=
      (hQ.contDiffAt (isOpen_ball.mem_nhds hwm)).differentiableAt one_ne_zero
    have hL : HasFDerivAt (fun u : ℂ ↦ r • u) (r • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).const_smul r
    have hPfd : fderiv ℝ Pr w =
        (fderiv ℝ P (r • w)).comp (r • ContinuousLinearMap.id ℝ ℂ) :=
      (hPd.hasFDerivAt.comp w hL).fderiv
    have hQfd : fderiv ℝ Qr w =
        (fderiv ℝ Q (r • w)).comp (r • ContinuousLinearMap.id ℝ ℂ) :=
      (hQd.hasFDerivAt.comp w hL).fderiv
    simp only [green_curl_eq, hPfd, hQfd, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring
  have hball_smul : r • ball (0 : ℂ) 1 = ball (0 : ℂ) r := by
    ext z
    simp only [mem_smul_set, mem_ball_zero_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    · intro hz
      refine ⟨r⁻¹ • z, ?_, smul_inv_smul₀ hr.ne' z⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_lt_iff₀ hr).mpr (by simpa using hz)
  have hchange := Measure.setIntegral_comp_smul (μ := (volume : Measure ℂ))
    (fun z ↦ TauCeti.Green.curl P Q z) (ball (0 : ℂ) 1) hr.ne'
  rw [hball_smul, Complex.finrank_real_complex,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), smul_eq_mul] at hchange
  have hunit := green_unitDisk_of_contDiffOn hR' hPr hQr
  have hlhs_r : (∫ w in ball (0 : ℂ) 1, TauCeti.Green.curl Pr Qr w) =
      r * ∫ w in ball (0 : ℂ) 1, TauCeti.Green.curl P Q (r • w) := by
    rw [setIntegral_congr_fun measurableSet_ball hcurl_scale, integral_const_mul]
  have harea : (∫ z in ball (0 : ℂ) r, TauCeti.Green.curl P Q z) =
      r ^ 2 * ∫ w in ball (0 : ℂ) 1, TauCeti.Green.curl P Q (r • w) := by
    rw [hchange, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  calc (∫ z in ball (0 : ℂ) r, TauCeti.Green.curl P Q z)
      = r * (r * ∫ w in ball (0 : ℂ) 1, TauCeti.Green.curl P Q (r • w)) := by
          rw [harea]; ring
    _ = r * ∫ w in ball (0 : ℂ) 1, TauCeti.Green.curl Pr Qr w := by rw [hlhs_r]
    _ = r * (2 * Real.pi * ∫ t : UnitAddCircle,
          (-Pr (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ).im +
            Qr (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ).re)) := by rw [hunit]
    _ = 2 * Real.pi * r * ∫ t : UnitAddCircle,
          (-P ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ).im +
            Q ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ).re) := by
        simp only [Pr, Qr, Complex.real_smul]
        ring

end DiskGreen

/-! ### 2. Planar Laplacian and Master Möbius-Weighted Green–Laplacian Identity -/

section PlanarLaplacian

/-- The real planar Laplacian `Δv = ∂_xx v + ∂_yy v` on `ℂ`. -/
@[expose] public def planarLaplacian (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w ↦ fderiv ℝ v w 1) z 1 +
    fderiv ℝ (fun w ↦ fderiv ℝ v w Complex.I) z Complex.I

public lemma planarLaplacian_def (v : ℂ → ℝ) (z : ℂ) :
    planarLaplacian v z =
      fderiv ℝ (fun w ↦ fderiv ℝ v w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ v w Complex.I) z Complex.I := rfl

/-- The Möbius weight `φ_w(z) = 1 - |b_w(z)|²` on the unit disk. -/
@[expose] public def diskPhi (w z : ℂ) : ℝ :=
  1 - ‖blaschkeFactor w z‖ ^ 2

public lemma planarLaplacian_const (c : ℝ) (z : ℂ) :
    planarLaplacian (fun _ ↦ c) z = 0 := by
  simp [planarLaplacian]

public lemma planarLaplacian_neg (v : ℂ → ℝ) (z : ℂ) :
    planarLaplacian (fun w ↦ -v w) z = -planarLaplacian v z := by
  simp only [planarLaplacian]
  have h1 : (fun w ↦ fderiv ℝ (fun u ↦ -v u) w 1) = fun w ↦ -(fderiv ℝ v w 1) := by
    ext w; simp [fderiv_fun_neg]
  have h2 : (fun w ↦ fderiv ℝ (fun u ↦ -v u) w Complex.I) =
      fun w ↦ -(fderiv ℝ v w Complex.I) := by
    ext w; simp [fderiv_fun_neg]
  rw [h1, h2, fderiv_fun_neg, fderiv_fun_neg]
  simp only [neg_apply]
  ring

public lemma planarLaplacian_const_sub (c : ℝ) (v : ℂ → ℝ) (z : ℂ) :
    planarLaplacian (fun w ↦ c - v w) z = -planarLaplacian v z := by
  have h1 : (fun w ↦ fderiv ℝ (fun u ↦ c - v u) w 1) = fun w ↦ -(fderiv ℝ v w 1) := by
    ext w
    have : (fun u ↦ c - v u) = fun u ↦ c + (-v u) := by ext u; ring
    rw [this, fderiv_const_add, fderiv_fun_neg]
    simp
  have h2 : (fun w ↦ fderiv ℝ (fun u ↦ c - v u) w Complex.I) =
      fun w ↦ -(fderiv ℝ v w Complex.I) := by
    ext w
    have : (fun u ↦ c - v u) = fun u ↦ c + (-v u) := by ext u; ring
    rw [this, fderiv_const_add, fderiv_fun_neg]
    simp
  simp only [planarLaplacian, h1, h2, fderiv_fun_neg, neg_apply]
  ring

private lemma hasFDerivAt_re_sq_add_im_sq_of_holomorphic {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f w) :
    HasFDerivAt (fun u : ℂ ↦ ‖f u‖ ^ 2)
      ((2 * (f w).re) • (Complex.reCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (deriv f w)).restrictScalars ℝ)) +
        (2 * (f w).im) • (Complex.imCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (deriv f w)).restrictScalars ℝ))) w := by
  have hfd : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f w)).restrictScalars ℝ) w :=
    hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hre : HasFDerivAt (fun u ↦ (f u).re)
      (Complex.reCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv f w)).restrictScalars ℝ)) w :=
    Complex.reCLM.hasFDerivAt.comp w hfd
  have him : HasFDerivAt (fun u ↦ (f u).im)
      (Complex.imCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv f w)).restrictScalars ℝ)) w :=
    Complex.imCLM.hasFDerivAt.comp w hfd
  have hsq : (fun u : ℂ ↦ ‖f u‖ ^ 2) = fun u ↦ (f u).re ^ 2 + (f u).im ^ 2 := by
    ext u
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hsq]
  simpa [pow_one, mul_assoc, mul_comm, mul_left_comm, smul_smul] using
    (hre.pow 2).fun_add (him.pow 2)

/-- For a holomorphic function `f` on an open set `U`, `Δ(|f|²) = 4 |f'|²` on `U`. -/
public theorem planarLaplacian_norm_sq_eq {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    planarLaplacian (fun w ↦ ‖f w‖ ^ 2) z = 4 * ‖deriv f z‖ ^ 2 := by
  have hfx : (fun w ↦ fderiv ℝ (fun u ↦ ‖f u‖ ^ 2) w 1) =ᶠ[𝓝 z]
      fun w ↦ 2 * ((f w).re * (deriv f w).re + (f w).im * (deriv f w).im) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hfd := (hasFDerivAt_re_sq_add_im_sq_of_holomorphic
      (hf.differentiableAt (hU.mem_nhds hw))).fderiv
    rw [hfd]
    simp [smul_eq_mul]
    ring
  have hfy : (fun w ↦ fderiv ℝ (fun u ↦ ‖f u‖ ^ 2) w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ 2 * (-(f w).re * (deriv f w).im + (f w).im * (deriv f w).re) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hfd := (hasFDerivAt_re_sq_add_im_sq_of_holomorphic
      (hf.differentiableAt (hU.mem_nhds hw))).fderiv
    rw [hfd]
    simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]
    ring
  have hf1 : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  have hf2 : DifferentiableAt ℂ (deriv f) z :=
    (hf.deriv hU).differentiableAt (hU.mem_nhds hz)
  have hL1 : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) z :=
    hf1.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hL2 : HasFDerivAt (deriv f)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv (deriv f) z)).restrictScalars ℝ) z :=
    hf2.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hfre : HasFDerivAt (fun w ↦ (f w).re) _ z := Complex.reCLM.hasFDerivAt.comp z hL1
  have hfim : HasFDerivAt (fun w ↦ (f w).im) _ z := Complex.imCLM.hasFDerivAt.comp z hL1
  have hdfre : HasFDerivAt (fun w ↦ (deriv f w).re) _ z := Complex.reCLM.hasFDerivAt.comp z hL2
  have hdfim : HasFDerivAt (fun w ↦ (deriv f w).im) _ z := Complex.imCLM.hasFDerivAt.comp z hL2
  have hxx : fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ ‖f u‖ ^ 2) w 1) z 1 =
      2 * ((deriv f z).re ^ 2 + (deriv f z).im ^ 2 +
        (f z).re * (deriv (deriv f) z).re + (f z).im * (deriv (deriv f) z).im) := by
    rw [hfx.fderiv_eq]
    have hprod := (((hfre.fun_mul hdfre).fun_add (hfim.fun_mul hdfim)).const_mul 2).fderiv
    rw [hprod]
    simp [smul_eq_mul]
    ring
  have hyy : fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ ‖f u‖ ^ 2) w Complex.I) z Complex.I =
      2 * ((deriv f z).re ^ 2 + (deriv f z).im ^ 2 -
        (f z).re * (deriv (deriv f) z).re - (f z).im * (deriv (deriv f) z).im) := by
    rw [hfy.fderiv_eq]
    have hprod := ((((hfre.fun_neg.fun_mul hdfim).fun_add (hfim.fun_mul hdfre))).const_mul 2).fderiv
    rw [hprod]
    simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]
    ring
  rw [planarLaplacian, hxx, hyy]
  have hnsq : ‖deriv f z‖ ^ 2 = (deriv f z).re ^ 2 + (deriv f z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnsq]
  ring

public lemma diskPhi_eq_diskEnergyKernel_mul {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskPhi w z = diskEnergyKernel w z * (1 - ‖z‖ ^ 2) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hden_ne : 1 - starRingEnd ℂ w * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 hw1
  have hden_sq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_ne)
  have hdiff : ‖1 - starRingEnd ℂ w * z‖ ^ 2 - ‖z - w‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [diskPhi, blaschkeFactor_def, norm_div, div_pow, diskEnergyKernel_def, div_mul_eq_mul_div,
    sub_eq_iff_eq_add, ← add_div, eq_div_iff hden_sq]
  linarith [hdiff]

public lemma hasDerivAt_blaschkeFactor {w z : ℂ} (hden : 1 - starRingEnd ℂ w * z ≠ 0) :
    HasDerivAt (blaschkeFactor w)
      (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ w * z) ^ 2) z := by
  have hnum : HasDerivAt (fun u : ℂ ↦ u - w) 1 z := (hasDerivAt_id z).sub_const w
  have hd : HasDerivAt (fun u : ℂ ↦ 1 - starRingEnd ℂ w * u) (-starRingEnd ℂ w) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub
      ((hasDerivAt_id z).const_mul (starRingEnd ℂ w))
  have hdiv : HasDerivAt (fun u : ℂ ↦ (u - w) / (1 - starRingEnd ℂ w * u)) _ z :=
    hnum.fun_div hd hden
  refine hdiv.congr_deriv ?_
  have hnorm : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) = 1 - w * starRingEnd ℂ w := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hnorm]
  ring

private lemma blaschkeFactor_holomorphic_radius {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ R₀ : ℝ, 1 < R₀ ∧
      (∀ z ∈ ball (0 : ℂ) R₀, 1 - starRingEnd ℂ w * z ≠ 0) ∧
      DifferentiableOn ℂ (blaschkeFactor w) (ball (0 : ℂ) R₀) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let R₀ : ℝ := if w = 0 then 2 else (1 + ‖w‖⁻¹) / 2
  have hR₀ : 1 < R₀ := by
    dsimp [R₀]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
      have hinv : 1 < ‖w‖⁻¹ := (one_lt_inv₀ hpos).mpr hw1
      linarith
  have hden : ∀ z ∈ ball (0 : ℂ) R₀, 1 - starRingEnd ℂ w * z ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ < R₀ := mem_ball_zero_iff.mp hz
    intro heq
    have h1 : ‖starRingEnd ℂ w * z‖ = 1 := by
      have : starRingEnd ℂ w * z = 1 := (sub_eq_zero.mp heq).symm
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    by_cases h0 : w = 0
    · simp [h0] at h1
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
      have hR_eq : R₀ = (1 + ‖w‖⁻¹) / 2 := by simp [R₀, h0]
      have hinv : 1 < ‖w‖⁻¹ := (one_lt_inv₀ hpos).mpr hw1
      have hlt : ‖z‖ < ‖w‖⁻¹ := by linarith
      have : ‖w‖ * ‖z‖ < 1 := by
        calc ‖w‖ * ‖z‖ < ‖w‖ * ‖w‖⁻¹ := mul_lt_mul_of_pos_left hlt hpos
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      linarith
  refine ⟨R₀, hR₀, hden, ?_⟩
  exact (differentiableOn_id.sub (differentiableOn_const w)).div
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
    hden

private lemma diskPhi_radial_deriv_on_sphere {w ζ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    fderiv ℝ (diskPhi w) ζ ζ = -2 * poissonKernel 0 w ζ := by
  have hζn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden : 1 - starRingEnd ℂ w * ζ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζn.le hw1
  have hdb := hasDerivAt_blaschkeFactor hden
  have hfd_nsq := (hasFDerivAt_re_sq_add_im_sq_of_holomorphic hdb.differentiableAt).fderiv
  have hfd_phi :
      fderiv ℝ (diskPhi w) ζ = -fderiv ℝ (fun u ↦ ‖blaschkeFactor w u‖ ^ 2) ζ := by
    have : diskPhi w = fun u ↦ 1 + (-‖blaschkeFactor w u‖ ^ 2) := by
      ext u; simp [diskPhi, sub_eq_add_neg]
    rw [this, fderiv_const_add, fderiv_fun_neg]
  rw [hfd_phi, neg_apply, hfd_nsq, hdb.deriv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  set b : ℂ := blaschkeFactor w ζ
  set d : ℂ := ζ * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ w * ζ) ^ 2)
  have hre_inner :
      -(2 * b.re * d.re + 2 * b.im * d.im) = -2 * (starRingEnd ℂ b * d).re := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre_inner]
  congr 1
  have hζ_mul : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', hζn]
    simp
  have hnum_id : (starRingEnd ℂ ζ - starRingEnd ℂ w) * ζ = 1 - starRingEnd ℂ w * ζ := by
    rw [sub_mul, hζ_mul]
  have hden_norm : (1 - w * starRingEnd ℂ ζ) * (1 - starRingEnd ℂ w * ζ) =
      ((‖ζ - w‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (1 - w * starRingEnd ℂ ζ) * (1 - starRingEnd ℂ w * ζ) =
        ((‖1 - starRingEnd ℂ w * ζ‖ ^ 2 : ℝ) : ℂ) := by
      have : 1 - w * starRingEnd ℂ ζ = starRingEnd ℂ (1 - starRingEnd ℂ w * ζ) := by
        simp [map_sub, map_mul]
      rw [this, Complex.conj_mul']
      push_cast
      rfl
    rw [h1]
    congr 1
    have h2 : ‖1 - starRingEnd ℂ w * ζ‖ = ‖ζ - w‖ := by
      calc ‖1 - starRingEnd ℂ w * ζ‖
          = ‖(starRingEnd ℂ ζ - starRingEnd ℂ w) * ζ‖ := by rw [hnum_id]
        _ = ‖starRingEnd ℂ (ζ - w)‖ * ‖ζ‖ := by rw [norm_mul, map_sub]
        _ = ‖ζ - w‖ := by rw [Complex.norm_conj, hζn, mul_one]
    rw [h2]
  have hprod : starRingEnd ℂ b * d = ((poissonKernel 0 w ζ : ℝ) : ℂ) := by
    dsimp [b, d]
    rw [blaschkeFactor_def, map_div₀, map_sub, map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hstep :
        (starRingEnd ℂ ζ - starRingEnd ℂ w) / (1 - w * starRingEnd ℂ ζ) *
          (ζ * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ w * ζ) ^ 2)) =
        ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) /
          ((1 - w * starRingEnd ℂ ζ) * (1 - starRingEnd ℂ w * ζ)) := by
      rw [mul_div_assoc', div_mul_div_comm, ← mul_assoc, hnum_id,
        pow_two (1 - starRingEnd ℂ w * ζ),
        mul_left_comm (1 - w * starRingEnd ℂ ζ), mul_div_mul_left _ _ hden]
    rw [hstep, hden_norm, poissonKernel_def, sub_zero, sub_zero, hζn, one_pow]
    push_cast
    rfl
  rw [hprod, Complex.ofReal_re]

/-- Master Möbius-weighted Green–Laplacian identity on the unit disk. -/
public theorem green_disk_poissonEnergy {R : ℝ} (hR : 1 < R) {v : ℂ → ℝ}
    (hv : ContDiffOn ℝ 2 v (ball (0 : ℂ) R)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∫ z in ball (0 : ℂ) 1,
        (diskPhi w z * planarLaplacian v z +
          4 * v z * ‖deriv (blaschkeFactor w) z‖ ^ 2)) =
      4 * Real.pi * ∫ t : UnitAddCircle,
        v (AddCircle.toCircle t : ℂ) * poissonKernel 0 w (AddCircle.toCircle t : ℂ) := by
  obtain ⟨R₀, hR₀, hden, hb_diff⟩ := blaschkeFactor_holomorphic_radius hw
  let R₁ : ℝ := min R R₀
  have hR₁ : 1 < R₁ := lt_min hR hR₀
  have hR₁R : R₁ ≤ R := min_le_left _ _
  have hR₁₀ : R₁ ≤ R₀ := min_le_right _ _
  have hv₁ : ContDiffOn ℝ 2 v (ball (0 : ℂ) R₁) := hv.mono (ball_subset_ball hR₁R)
  have hb₁ : DifferentiableOn ℂ (blaschkeFactor w) (ball (0 : ℂ) R₁) :=
    hb_diff.mono (ball_subset_ball hR₁₀)
  have hφ₁ : ContDiffOn ℝ 2 (diskPhi w) (ball (0 : ℂ) R₁) := by
    have hb_cd : ContDiffOn ℝ 2 (blaschkeFactor w) (ball (0 : ℂ) R₁) :=
      ((hb₁.contDiffOn isOpen_ball).of_le le_top).restrict_scalars ℝ
    have hsq : diskPhi w = fun z ↦ 1 - ((blaschkeFactor w z).re ^ 2 +
        (blaschkeFactor w z).im ^ 2) := by
      ext z; rw [diskPhi, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hsq]
    exact contDiffOn_const.sub
      (((Complex.reCLM.contDiff.comp_contDiffOn hb_cd).pow 2).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hb_cd).pow 2))
  let vx : ℂ → ℝ := fun z ↦ fderiv ℝ v z 1
  let vy : ℂ → ℝ := fun z ↦ fderiv ℝ v z Complex.I
  let φx : ℂ → ℝ := fun z ↦ fderiv ℝ (diskPhi w) z 1
  let φy : ℂ → ℝ := fun z ↦ fderiv ℝ (diskPhi w) z Complex.I
  have hvx_cd : ContDiffOn ℝ 1 vx (ball (0 : ℂ) R₁) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
      (hv₁.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hvy_cd : ContDiffOn ℝ 1 vy (ball (0 : ℂ) R₁) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn
      (hv₁.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hφx_cd : ContDiffOn ℝ 1 φx (ball (0 : ℂ) R₁) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
      (hφ₁.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hφy_cd : ContDiffOn ℝ 1 φy (ball (0 : ℂ) R₁) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn
      (hφ₁.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  let P : ℂ → ℝ := fun z ↦ -diskPhi w z * vy z + v z * φy z
  let Q : ℂ → ℝ := fun z ↦ diskPhi w z * vx z - v z * φx z
  have hP_cd : ContDiffOn ℝ 1 P (ball (0 : ℂ) R₁) :=
    (((hφ₁.of_le (by norm_num)).neg.mul hvy_cd).add
      ((hv₁.of_le (by norm_num)).mul hφy_cd))
  have hQ_cd : ContDiffOn ℝ 1 Q (ball (0 : ℂ) R₁) :=
    (((hφ₁.of_le (by norm_num)).mul hvx_cd).sub
      ((hv₁.of_le (by norm_num)).mul hφx_cd))
  have hcurl : ∀ z ∈ ball (0 : ℂ) 1,
      TauCeti.Green.curl P Q z =
        diskPhi w z * planarLaplacian v z + 4 * v z * ‖deriv (blaschkeFactor w) z‖ ^ 2 := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    have hnhds := isOpen_ball.mem_nhds hz1
    have hvd := (hv₁.contDiffAt hnhds).differentiableAt (by norm_num)
    have hφd := (hφ₁.contDiffAt hnhds).differentiableAt (by norm_num)
    have hvxd := (hvx_cd.contDiffAt hnhds).differentiableAt one_ne_zero
    have hvyd := (hvy_cd.contDiffAt hnhds).differentiableAt one_ne_zero
    have hφxd := (hφx_cd.contDiffAt hnhds).differentiableAt one_ne_zero
    have hφyd := (hφy_cd.contDiffAt hnhds).differentiableAt one_ne_zero
    have hQd := ((hφd.hasFDerivAt.fun_mul hvxd.hasFDerivAt).fun_sub
      (hvd.hasFDerivAt.fun_mul hφxd.hasFDerivAt)).fderiv
    have hPd := ((hφd.hasFDerivAt.fun_neg.fun_mul hvyd.hasFDerivAt).fun_add
      (hvd.hasFDerivAt.fun_mul hφyd.hasFDerivAt)).fderiv
    have hlap_φ : planarLaplacian (diskPhi w) z = -4 * ‖deriv (blaschkeFactor w) z‖ ^ 2 := by
      have hphi_eq : diskPhi w = fun u ↦ 1 - ‖blaschkeFactor w u‖ ^ 2 := rfl
      rw [hphi_eq, planarLaplacian_const_sub, planarLaplacian_norm_sq_eq isOpen_ball hb₁ hz1]
      ring
    simp only [green_curl_eq, Q, P]
    rw [hQd, hPd]
    simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul]
    have hgoal : diskPhi w z * fderiv ℝ vx z 1 + vx z * fderiv ℝ (diskPhi w) z 1 -
        (v z * fderiv ℝ φx z 1 + φx z * fderiv ℝ v z 1) -
        (-diskPhi w z * fderiv ℝ vy z Complex.I + vy z * -fderiv ℝ (diskPhi w) z Complex.I +
          (v z * fderiv ℝ φy z Complex.I + φy z * fderiv ℝ v z Complex.I)) =
        diskPhi w z * planarLaplacian v z - v z * planarLaplacian (diskPhi w) z := by
      dsimp only [planarLaplacian, vx, vy, φx, φy]
      ring
    rw [hgoal, hlap_φ]
    ring
  have hbd : ∀ t : UnitAddCircle,
      -P (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ).im +
        Q (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ).re =
      2 * (v (AddCircle.toCircle t : ℂ) *
        poissonKernel 0 w (AddCircle.toCircle t : ℂ)) := by
    intro t
    set ζ : ℂ := (AddCircle.toCircle t : ℂ)
    have hζ_sph : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
    have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hζ_sph
    have hφ0 : diskPhi w ζ = 0 := by
      rw [diskPhi_eq_diskEnergyKernel_mul hw hζ_cl, Circle.norm_coe]
      ring
    have hζ_decomp : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by
      apply Complex.ext <;> simp
    have hrad : φx ζ * ζ.re + φy ζ * ζ.im = fderiv ℝ (diskPhi w) ζ ζ := by
      conv_rhs => arg 2; rw [hζ_decomp]
      rw [map_add, map_smul, map_smul]
      simp only [φx, φy, smul_eq_mul]
      ring
    have hrad_val := diskPhi_radial_deriv_on_sphere hw hζ_sph
    dsimp only [P, Q]
    rw [hφ0]
    calc -(-0 * vy ζ + v ζ * φy ζ) * ζ.im + (0 * vx ζ - v ζ * φx ζ) * ζ.re
        = -v ζ * (φx ζ * ζ.re + φy ζ * ζ.im) := by ring
      _ = -v ζ * (-2 * poissonKernel 0 w ζ) := by rw [hrad, hrad_val]
      _ = 2 * (v ζ * poissonKernel 0 w ζ) := by ring
  have hgreen := green_unitDisk_of_contDiffOn hR₁ hP_cd hQ_cd
  rw [setIntegral_congr_fun measurableSet_ball hcurl] at hgreen
  simp_rw [hbd] at hgreen
  rw [hgreen, integral_const_mul]
  ring

/-- The Poisson kernel integrates to `1` over `UnitAddCircle`. -/
public lemma integral_poissonKernel_unitAddCircle {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∫ t : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle t : ℂ)) = 1 := by
  have h1 := (diffContOnCl_const (c := (1 : ℂ))).circleAverage_poissonKernel_smul (R := 1)
    (c := 0) hw
  have h2 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (poissonKernel 0 w • fun _ : ℂ ↦ (1 : ℂ)) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h2
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  let f : UnitAddCircle → ℝ := fun t ↦ poissonKernel 0 w (AddCircle.toCircle t : ℂ)
  have hf_cont : Continuous f := by
    have htoC : Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      continuous_subtypeVal.comp AddCircle.continuous_toCircle
    have hfeq : f = fun t ↦
        (‖(AddCircle.toCircle t : ℂ)‖ ^ 2 - ‖w‖ ^ 2) /
          ‖(AddCircle.toCircle t : ℂ) - w‖ ^ 2 := by
      ext t; simp [f, poissonKernel_def]
    rw [hfeq]
    refine ((htoC.norm.pow 2).sub continuous_const).div ((htoC.sub continuous_const).norm.pow 2)
      fun t ↦ ?_
    have hne : (AddCircle.toCircle t : ℂ) - w ≠ 0 := by
      intro h0
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h0, Circle.norm_coe]
      linarith
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hf_int : Integrable f volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC : (∫ t : UnitAddCircle, Complex.ofRealCLM (f t)) = (1 : ℂ) := by
    rw [hvol]
    have hsmul : (fun t : UnitAddCircle ↦
        (poissonKernel 0 w • fun _ : ℂ ↦ (1 : ℂ)) (AddCircle.toCircle t : ℂ)) =
        fun t : UnitAddCircle ↦ Complex.ofRealCLM (f t) := by
      ext t; simp [f, Complex.real_smul]
    rw [← hsmul]
    exact h2.trans h1
  rw [Complex.ofRealCLM.integral_comp_comm hf_int] at hC
  exact Complex.ofReal_injective hC

/-- The Dirichlet integral of a Möbius automorphism equals `π`. -/
public lemma integral_norm_deriv_blaschkeFactor_sq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∫ z in ball (0 : ℂ) 1, ‖deriv (blaschkeFactor w) z‖ ^ 2) = Real.pi := by
  have h := green_disk_poissonEnergy (R := 2) one_lt_two
    (contDiffOn_const (c := (1 : ℝ))) hw
  simp only [planarLaplacian_const, mul_zero, zero_add, mul_one, one_mul,
    integral_poissonKernel_unitAddCircle hw] at h
  rw [integral_const_mul] at h
  linarith

end PlanarLaplacian

/-! ### 3. Parseval Littlewood–Paley, Blaschke Carleson, and Subharmonic Laplacian Carleson -/

section CarlesonEnergyMeasures

/-- Parseval Littlewood–Paley energy bound on the unit disk. -/
public theorem integral_norm_deriv_sq_mul_one_sub_norm_sq_le
    {R : ℝ} (hR : 1 < R) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R)) :
    (∫ z in ball (0 : ℂ) 1, ‖deriv h z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ≤
      Real.pi * ∫ t : UnitAddCircle, ‖h (AddCircle.toCircle t : ℂ)‖ ^ 2 := by
  let v : ℂ → ℝ := fun z ↦ ‖h z‖ ^ 2
  have hv_cd : ContDiffOn ℝ 2 v (ball (0 : ℂ) R) := by
    have hh_cd : ContDiffOn ℝ 2 h (ball (0 : ℂ) R) :=
      ((hh.contDiffOn isOpen_ball).of_le le_top).restrict_scalars ℝ
    have hsq : v = fun z ↦ (h z).re ^ 2 + (h z).im ^ 2 := by
      ext z; dsimp [v]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hsq]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hh_cd).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hh_cd).pow 2)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hgreen := green_disk_poissonEnergy hR hv_cd h0
  have hphi0 : ∀ z : ℂ, diskPhi 0 z = 1 - ‖z‖ ^ 2 := fun z ↦ by
    simp [diskPhi, blaschkeFactor_def]
  have hdb0 : ∀ z : ℂ, deriv (blaschkeFactor 0) z = 1 := fun z ↦ by
    have h := hasDerivAt_blaschkeFactor (w := 0) (z := z) (by simp)
    simpa using h.deriv
  have hpk0 : ∀ t : UnitAddCircle,
      poissonKernel 0 0 (AddCircle.toCircle t : ℂ) = 1 := fun t ↦ by
    simp [poissonKernel_def, Circle.norm_coe]
  have hlap : ∀ z ∈ ball (0 : ℂ) 1,
      planarLaplacian v z = 4 * ‖deriv h z‖ ^ 2 := fun z hz ↦
    planarLaplacian_norm_sq_eq isOpen_ball hh (ball_subset_ball hR.le hz)
  have hlhs_eq :
      (∫ z in ball (0 : ℂ) 1,
          (diskPhi 0 z * planarLaplacian v z + 4 * v z * ‖deriv (blaschkeFactor 0) z‖ ^ 2)) =
      ∫ z in ball (0 : ℂ) 1,
        (4 * (‖deriv h z‖ ^ 2 * (1 - ‖z‖ ^ 2)) + 4 * ‖h z‖ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [hphi0, hlap z hz, hdb0, norm_one, one_pow, mul_one]
    dsimp [v]
    ring
  have hint_a : IntegrableOn (fun z : ℂ ↦ 4 * (‖deriv h z‖ ^ 2 * (1 - ‖z‖ ^ 2)))
      (ball (0 : ℂ) 1) := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1) ?_ |>.mono_set
      ball_subset_closedBall
    have hd_cont : ContinuousOn (deriv h) (closedBall (0 : ℂ) 1) :=
      ((hh.deriv isOpen_ball).continuousOn).mono (closedBall_subset_ball hR)
    exact continuousOn_const.mul
      ((hd_cont.norm.pow 2).mul (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)))
  have hint_b : IntegrableOn (fun z : ℂ ↦ 4 * ‖h z‖ ^ 2) (ball (0 : ℂ) 1) := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1) ?_ |>.mono_set
      ball_subset_closedBall
    exact continuousOn_const.mul
      ((hh.continuousOn.mono (closedBall_subset_ball hR)).norm.pow 2)
  have hnonneg_b : 0 ≤ ∫ z in ball (0 : ℂ) 1, 4 * ‖h z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun z _ ↦ by positivity
  rw [hlhs_eq, integral_add hint_a hint_b, integral_const_mul] at hgreen
  simp_rw [hpk0, mul_one] at hgreen
  linarith

/-- For any function `f` holomorphic on `ball 0 R` (`1 < R`) with `‖f‖ ≤ M` on `sphere 0 1`,
the weighted area measure `‖f'‖² (1 - ‖z‖²) dA` is a disk Carleson measure with constant
`400 * M²`. -/
public theorem isDiskCarlesonWith_holomorphic_deriv_sq {R : ℝ} (hR : 1 < R) {M : ℝ≥0}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hM : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ M) :
    IsDiskCarlesonWith (400 * M ^ 2)
      (volume.withDensity fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) := by
  have hK : 400 * M ^ 2 = 100 * (4 * M ^ 2) := by ring
  rw [hK]
  refine isDiskCarlesonWith_of_poissonEnergy fun w hw ↦ ?_
  let v : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2
  have hv_cd : ContDiffOn ℝ 2 v (ball (0 : ℂ) R) := by
    have hf_cd : ContDiffOn ℝ 2 f (ball (0 : ℂ) R) :=
      ((hf.contDiffOn isOpen_ball).of_le le_top).restrict_scalars ℝ
    have hsq : v = fun z ↦ (f z).re ^ 2 + (f z).im ^ 2 := by
      ext z; dsimp [v]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hsq]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hf_cd).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hf_cd).pow 2)
  have hgreen := green_disk_poissonEnergy hR hv_cd hw
  have hlap : ∀ z ∈ ball (0 : ℂ) 1,
      planarLaplacian v z = 4 * ‖deriv f z‖ ^ 2 := fun z hz ↦
    planarLaplacian_norm_sq_eq isOpen_ball hf (ball_subset_ball hR.le hz)
  have hInt_all : IntegrableOn
      (fun z ↦ diskPhi w z * planarLaplacian v z +
        4 * v z * ‖deriv (blaschkeFactor w) z‖ ^ 2) (ball (0 : ℂ) 1) := by
    obtain ⟨R₀, hR₀, _, hb_diff⟩ := blaschkeFactor_holomorphic_radius hw
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1) ?_).mono_set
      ball_subset_closedBall
    have hb_cl : ContinuousOn (blaschkeFactor w) (closedBall (0 : ℂ) 1) :=
      hb_diff.continuousOn.mono (closedBall_subset_ball hR₀)
    have hdb_cl : ContinuousOn (deriv (blaschkeFactor w)) (closedBall (0 : ℂ) 1) :=
      (hb_diff.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR₀)
    have hphi_cl : ContinuousOn (diskPhi w) (closedBall (0 : ℂ) 1) :=
      continuousOn_const.sub (hb_cl.norm.pow 2)
    have hlap_cl : ContinuousOn (planarLaplacian v) (closedBall (0 : ℂ) 1) := by
      refine ContinuousOn.congr (f := fun z ↦ 4 * ‖deriv f z‖ ^ 2) ?_ fun z hz ↦ ?_
      · exact continuousOn_const.mul
          (((hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR)).norm.pow 2)
      · exact planarLaplacian_norm_sq_eq isOpen_ball hf (closedBall_subset_ball hR hz)
    have hv_cl : ContinuousOn v (closedBall (0 : ℂ) 1) :=
      (hf.continuousOn.mono (closedBall_subset_ball hR)).norm.pow 2
    exact (hphi_cl.mul hlap_cl).add ((continuousOn_const.mul hv_cl).mul (hdb_cl.norm.pow 2))
  have hInt_ker : IntegrableOn
      (fun z ↦ diskEnergyKernel w z * (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2)))
      (ball (0 : ℂ) 1) := by
    obtain ⟨R₀, hR₀, _, hb_diff⟩ := blaschkeFactor_holomorphic_radius hw
    have hphi_cl : ContinuousOn (diskPhi w) (closedBall (0 : ℂ) 1) :=
      continuousOn_const.sub ((hb_diff.continuousOn.mono (closedBall_subset_ball hR₀)).norm.pow 2)
    have hdf_cl : ContinuousOn (deriv f) (closedBall (0 : ℂ) 1) :=
      (hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR)
    refine ((hphi_cl.mul (hdf_cl.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall |>.congr_fun ?_
      measurableSet_ball
    intro z hz
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [diskPhi_eq_diskEnergyKernel_mul hw (ball_subset_closedBall hz)]
    ring
  have hInt_le :
      (∫ z in ball (0 : ℂ) 1,
          4 * (diskEnergyKernel w z * (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2)))) ≤
      ∫ z in ball (0 : ℂ) 1,
        (diskPhi w z * planarLaplacian v z +
          4 * v z * ‖deriv (blaschkeFactor w) z‖ ^ 2) := by
    refine setIntegral_mono_on (hInt_ker.const_mul 4) hInt_all measurableSet_ball fun z hz ↦ ?_
    rw [hlap z hz, diskPhi_eq_diskEnergyKernel_mul hw (ball_subset_closedBall hz)]
    have hnn : 0 ≤ 4 * v z * ‖deriv (blaschkeFactor w) z‖ ^ 2 := by
      dsimp [v]; positivity
    linarith
  have hrhs_le :
      (∫ t : UnitAddCircle,
          v (AddCircle.toCircle t : ℂ) * poissonKernel 0 w (AddCircle.toCircle t : ℂ)) ≤
      (M : ℝ) ^ 2 := by
    have htoC : Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      continuous_subtypeVal.comp AddCircle.continuous_toCircle
    have hpk_cont : Continuous (fun t : UnitAddCircle ↦
        poissonKernel 0 w (AddCircle.toCircle t : ℂ)) := by
      simp_rw [poissonKernel_def, sub_zero]
      refine ((htoC.norm.pow 2).sub continuous_const).div ((htoC.sub continuous_const).norm.pow 2)
        fun t ↦ ?_
      have hne : (AddCircle.toCircle t : ℂ) - w ≠ 0 := by
        intro h0
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h0, Circle.norm_coe]
        linarith
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hv_cont : Continuous (fun t : UnitAddCircle ↦ v (AddCircle.toCircle t : ℂ)) :=
      ((hf.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous htoC
        fun t ↦ by rw [mem_closedBall_zero_iff, Circle.norm_coe]).norm.pow 2
    calc (∫ t : UnitAddCircle,
            v (AddCircle.toCircle t : ℂ) * poissonKernel 0 w (AddCircle.toCircle t : ℂ))
        ≤ ∫ t : UnitAddCircle,
            (M : ℝ) ^ 2 * poissonKernel 0 w (AddCircle.toCircle t : ℂ) := by
          refine integral_mono
            ((hv_cont.mul hpk_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul hpk_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun t ↦ ?_
          have hpk_nn : 0 ≤ poissonKernel 0 w (AddCircle.toCircle t : ℂ) :=
            TauCeti.poissonKernel_nonneg (by
              rw [sub_zero, sub_zero, Circle.norm_coe]
              exact (mem_ball_zero_iff.mp hw).le)
          have hvt : v (AddCircle.toCircle t : ℂ) ≤ (M : ℝ) ^ 2 := by
            dsimp [v]
            have h1 := hM (AddCircle.toCircle t : ℂ)
              (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
            nlinarith [norm_nonneg (f (AddCircle.toCircle t : ℂ)), M.coe_nonneg]
          exact mul_le_mul_of_nonneg_right hvt hpk_nn
      _ = (M : ℝ) ^ 2 := by
          rw [integral_const_mul, integral_poissonKernel_unitAddCircle hw, mul_one]
  have hreal_le :
      (∫ z in ball (0 : ℂ) 1,
          diskEnergyKernel w z * (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) ≤
      4 * (M : ℝ) ^ 2 := by
    rw [integral_const_mul] at hInt_le
    have hpi : Real.pi ≤ 4 := le_trans Real.pi_lt_d2.le (by norm_num)
    nlinarith [sq_nonneg (M : ℝ), Real.pi_pos]
  have hdens_meas : Measurable (fun z : ℂ ↦
      ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_deriv f).norm.pow_const 2).mul
        (measurable_const.sub (measurable_norm.pow_const 2)))
  have hker_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (diskEnergyKernel w z)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [show diskEnergyKernel w = _ from funext (diskEnergyKernel_def w)]
    exact measurable_const.div
      ((measurable_const.sub (measurable_const.mul measurable_id)).norm.pow_const 2)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hker_meas measurableSet_ball]
  simp only [Pi.mul_apply]
  have hprod_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) *
        ENNReal.ofReal (diskEnergyKernel w z) =
      ENNReal.ofReal (diskEnergyKernel w z * (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : 0 ≤ ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) := by
      have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    rw [← ENNReal.ofReal_mul h1, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_ball hprod_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt_ker (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hK_nn : 0 ≤ diskEnergyKernel w z := by
      rw [diskEnergyKernel_def]
      exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
    have h1 : 0 ≤ ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) := by
      have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    exact mul_nonneg hK_nn h1)]
  calc ENNReal.ofReal (∫ z in ball (0 : ℂ) 1,
          diskEnergyKernel w z * (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2)))
      ≤ ENNReal.ofReal (4 * (M : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hreal_le
    _ = ((4 * M ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow M.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
        simp

/-- Universal Carleson bound (`K = 400`) for `|B'|² (1 - |z|²) dA` of any finite Blaschke
product `B`. -/
public theorem isDiskCarlesonWith_blaschke_deriv_sq (u : Circle) (A : Multiset ℂ)
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    IsDiskCarlesonWith 400
      (volume.withDensity fun z ↦
        ENNReal.ofReal (‖deriv (blaschkeProduct u A) z‖ ^ 2 * (1 - ‖z‖ ^ 2))) := by
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  have hR_ex : ∃ R : ℝ, 1 < R ∧
      DifferentiableOn ℂ (blaschkeProduct u A) (ball (0 : ℂ) R) := by
    by_cases hne : A = 0
    · refine ⟨2, one_lt_two, ?_⟩
      have h0 : blaschkeProduct u A = fun _ ↦ (u : ℂ) := by
        ext z; simp [hne, blaschkeProduct_def]
      rw [h0]
      exact differentiableOn_const _
    · have hfin : A.toFinset.Nonempty := by
        rw [Multiset.toFinset_nonempty]
        exact hne
      obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
        A.toFinset.exists_max_image (fun a ↦ ‖a‖) hfin
      have ha₀_lt : ‖a₀‖ < 1 := hA a₀ (Multiset.mem_toFinset.mp ha₀_mem)
      let R : ℝ := if ‖a₀‖ = 0 then 2 else (1 + ‖a₀‖⁻¹) / 2
      have hR : 1 < R := by
        dsimp [R]
        split_ifs with h0
        · norm_num
        · have hpos : 0 < ‖a₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          have hinv : 1 < ‖a₀‖⁻¹ := (one_lt_inv₀ hpos).mpr ha₀_lt
          linarith
      refine ⟨R, hR, ?_⟩
      have hprod_diff : ∀ (M : Multiset ℂ), (∀ a ∈ M, ‖a‖ ≤ ‖a₀‖) →
          DifferentiableOn ℂ (fun z ↦ (M.map (fun a ↦ blaschkeFactor a z)).prod)
            (ball (0 : ℂ) R) := by
        intro M
        induction M using Multiset.induction_on with
        | empty => intro _; simp [differentiableOn_const]
        | cons a s ih =>
          intro hM
          have ha_le : ‖a‖ ≤ ‖a₀‖ := hM a (Multiset.mem_cons_self a s)
          have hs_le : ∀ b ∈ s, ‖b‖ ≤ ‖a₀‖ :=
            fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb)
          have hden : ∀ z ∈ ball (0 : ℂ) R, 1 - starRingEnd ℂ a * z ≠ 0 := by
            intro z hz heq
            have hzn : ‖z‖ < R := mem_ball_zero_iff.mp hz
            have h1 : ‖a‖ * ‖z‖ = 1 := by
              have : starRingEnd ℂ a * z = 1 := (sub_eq_zero.mp heq).symm
              simpa [norm_mul, Complex.norm_conj] using congrArg norm this
            by_cases h0 : ‖a₀‖ = 0
            · have ha0 : ‖a‖ = 0 := le_antisymm (ha_le.trans_eq h0) (norm_nonneg _)
              rw [ha0, zero_mul] at h1
              exact zero_ne_one h1
            · have hpos : 0 < ‖a₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
              have hinv : 1 < ‖a₀‖⁻¹ := (one_lt_inv₀ hpos).mpr ha₀_lt
              have hReq : R = (1 + ‖a₀‖⁻¹) / 2 := by simp [R, h0]
              have hlt : ‖z‖ < ‖a₀‖⁻¹ := by linarith
              have : ‖a‖ * ‖z‖ < 1 := calc
                ‖a‖ * ‖z‖ ≤ ‖a₀‖ * ‖z‖ :=
                  mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
                _ < ‖a₀‖ * ‖a₀‖⁻¹ := mul_lt_mul_of_pos_left hlt hpos
                _ = 1 := mul_inv_cancel₀ hpos.ne'
              linarith
          have hf_diff : DifferentiableOn ℂ (blaschkeFactor a) (ball (0 : ℂ) R) :=
            (differentiableOn_id.sub (differentiableOn_const a)).div
              ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
              hden
          have hcons : (fun z ↦ ((a ::ₘ s).map (fun b ↦ blaschkeFactor b z)).prod) =
              fun z ↦ blaschkeFactor a z * (s.map (fun b ↦ blaschkeFactor b z)).prod := by
            ext z; simp
          rw [hcons]
          exact hf_diff.fun_mul (ih hs_le)
      have hB_eq : blaschkeProduct u A =
          fun z ↦ (u : ℂ) * (A.map (fun a ↦ blaschkeFactor a z)).prod := rfl
      rw [hB_eq]
      exact (differentiableOn_const _).fun_mul
        (hprod_diff A fun a ha ↦ ha₀_max a (Multiset.mem_toFinset.mpr ha))
  obtain ⟨R, hR, hdiff⟩ := hR_ex
  simpa using isDiskCarlesonWith_holomorphic_deriv_sq (M := 1) hR hdiff
    fun z hz ↦ le_of_eq (norm_blaschkeProduct_eq_one u hA' hz)

/-- Carleson bound for `(1 - ‖z‖²) Δu dA` of a smooth subharmonic function `u` vanishing on
the unit circle and bounded below by `-M` on the unit disk. -/
public theorem isDiskCarlesonWith_subharmonic_laplacian {R : ℝ} (hR : 1 < R) {M : ℝ≥0}
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) R))
    (hsub : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ planarLaplacian u z)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, u z = 0)
    (hlow : ∀ z ∈ ball (0 : ℂ) 1, -(M : ℝ) ≤ u z) :
    IsDiskCarlesonWith (1600 * M)
      (volume.withDensity fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * planarLaplacian u z)) := by
  have hK : 1600 * M = 100 * (16 * M) := by ring
  rw [hK]
  refine isDiskCarlesonWith_of_poissonEnergy fun w hw ↦ ?_
  have hgreen := green_disk_poissonEnergy hR hu hw
  have hrhs0 : (∫ t : UnitAddCircle,
      u (AddCircle.toCircle t : ℂ) * poissonKernel 0 w (AddCircle.toCircle t : ℂ)) = 0 := by
    have hzero : ∀ t : UnitAddCircle,
        u (AddCircle.toCircle t : ℂ) * poissonKernel 0 w (AddCircle.toCircle t : ℂ) = 0 := by
      intro t
      rw [hbd (AddCircle.toCircle t : ℂ) (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)),
        zero_mul]
    simp [hzero]
  rw [hrhs0, mul_zero] at hgreen
  obtain ⟨R₀, hR₀, _, hb_diff⟩ := blaschkeFactor_holomorphic_radius hw
  have hlap_cont : ContinuousOn (planarLaplacian u) (closedBall (0 : ℂ) 1) := by
    have hux : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z 1) (ball (0 : ℂ) R) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have huy : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ u z Complex.I) (ball (0 : ℂ) R) :=
      (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen isOpen_ball (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hxx : ContinuousOn (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1)
        (ball (0 : ℂ) R) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
        (hux.fderiv_of_isOpen isOpen_ball
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1))).continuousOn
    have hyy : ContinuousOn
        (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I)
        (ball (0 : ℂ) R) :=
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn
        (huy.fderiv_of_isOpen isOpen_ball
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1))).continuousOn
    exact (hxx.add hyy).mono (closedBall_subset_ball hR)
  have hphi_cont : ContinuousOn (diskPhi w) (closedBall (0 : ℂ) 1) :=
    continuousOn_const.sub ((hb_diff.continuousOn.mono (closedBall_subset_ball hR₀)).norm.pow 2)
  have hdb_cont : ContinuousOn (deriv (blaschkeFactor w)) (closedBall (0 : ℂ) 1) :=
    (hb_diff.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR₀)
  have hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1) :=
    hu.continuousOn.mono (closedBall_subset_ball hR)
  have hInt1 : IntegrableOn (fun z ↦ diskPhi w z * planarLaplacian u z) (ball (0 : ℂ) 1) :=
    ((hphi_cont.mul hlap_cont).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hInt2 : IntegrableOn (fun z ↦ 4 * u z * ‖deriv (blaschkeFactor w) z‖ ^ 2)
      (ball (0 : ℂ) 1) :=
    (((continuousOn_const.mul hu_cont).mul (hdb_cont.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hInt3 : IntegrableOn (fun z ↦ 4 * (M : ℝ) * ‖deriv (blaschkeFactor w) z‖ ^ 2)
      (ball (0 : ℂ) 1) :=
    ((continuousOn_const.mul (hdb_cont.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  rw [integral_add hInt1 hInt2] at hgreen
  have hbound_neg :
      -(∫ z in ball (0 : ℂ) 1, 4 * u z * ‖deriv (blaschkeFactor w) z‖ ^ 2) ≤
      4 * (M : ℝ) * Real.pi := by
    have hle : (∫ z in ball (0 : ℂ) 1, -(4 * u z * ‖deriv (blaschkeFactor w) z‖ ^ 2)) ≤
        ∫ z in ball (0 : ℂ) 1, 4 * (M : ℝ) * ‖deriv (blaschkeFactor w) z‖ ^ 2 := by
      refine setIntegral_mono_on hInt2.neg hInt3 measurableSet_ball fun z hz ↦ ?_
      have h1 := hlow z hz
      nlinarith [sq_nonneg ‖deriv (blaschkeFactor w) z‖]
    rw [integral_neg] at hle
    rw [integral_const_mul, integral_norm_deriv_blaschkeFactor_sq hw] at hle
    exact hle
  have hreal_le :
      (∫ z in ball (0 : ℂ) 1,
          diskEnergyKernel w z * ((1 - ‖z‖ ^ 2) * planarLaplacian u z)) ≤
      16 * (M : ℝ) := by
    have heq : (∫ z in ball (0 : ℂ) 1,
          diskEnergyKernel w z * ((1 - ‖z‖ ^ 2) * planarLaplacian u z)) =
        ∫ z in ball (0 : ℂ) 1, diskPhi w z * planarLaplacian u z := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      rw [diskPhi_eq_diskEnergyKernel_mul hw (ball_subset_closedBall hz), mul_assoc]
    rw [heq]
    have hpi : Real.pi ≤ 4 := le_trans Real.pi_lt_d2.le (by norm_num)
    nlinarith [M.coe_nonneg]
  have hdens_meas : Measurable (fun z : ℂ ↦
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) * planarLaplacian u z)) := by
    have hlap_m : Measurable (planarLaplacian u) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.measurable.comp
          (measurable_fderiv ℝ (fun w ↦ fderiv ℝ u w 1))).add
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.measurable.comp
          (measurable_fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I)))
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_norm.pow_const 2)).mul hlap_m)
  have hker_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (diskEnergyKernel w z)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [show diskEnergyKernel w = _ from funext (diskEnergyKernel_def w)]
    exact measurable_const.div
      ((measurable_const.sub (measurable_const.mul measurable_id)).norm.pow_const 2)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hker_meas measurableSet_ball]
  simp only [Pi.mul_apply]
  have hprod_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) * planarLaplacian u z) *
        ENNReal.ofReal (diskEnergyKernel w z) =
      ENNReal.ofReal (diskEnergyKernel w z * ((1 - ‖z‖ ^ 2) * planarLaplacian u z)) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : 0 ≤ (1 - ‖z‖ ^ 2) * planarLaplacian u z :=
      mul_nonneg (by nlinarith [norm_nonneg z]) (hsub z hz)
    rw [← ENNReal.ofReal_mul h1, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_ball hprod_eq]
  have hInt_ker : IntegrableOn
      (fun z ↦ diskEnergyKernel w z * ((1 - ‖z‖ ^ 2) * planarLaplacian u z))
      (ball (0 : ℂ) 1) :=
    hInt1.congr_fun (fun z hz ↦ by
      dsimp only
      rw [diskPhi_eq_diskEnergyKernel_mul hw (ball_subset_closedBall hz), mul_assoc])
      measurableSet_ball
  rw [← ofReal_integral_eq_lintegral_ofReal hInt_ker (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hK_nn : 0 ≤ diskEnergyKernel w z := by
      rw [diskEnergyKernel_def]
      exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
    exact mul_nonneg hK_nn (mul_nonneg (by nlinarith [norm_nonneg z]) (hsub z hz)))]
  calc ENNReal.ofReal (∫ z in ball (0 : ℂ) 1,
          diskEnergyKernel w z * ((1 - ‖z‖ ^ 2) * planarLaplacian u z))
      ≤ ENNReal.ofReal (16 * (M : ℝ)) := ENNReal.ofReal_le_ofReal hreal_le
    _ = ((16 * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
        simp

/-- Carleson bound for `(1 - ‖z‖) Δu dA`, deduced from `1 - ‖z‖ ≤ 1 - ‖z‖²`. -/
public theorem isDiskCarlesonWith_subharmonic_laplacian_dist {R : ℝ} (hR : 1 < R) {M : ℝ≥0}
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) R))
    (hsub : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ planarLaplacian u z)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, u z = 0)
    (hlow : ∀ z ∈ ball (0 : ℂ) 1, -(M : ℝ) ≤ u z) :
    IsDiskCarlesonWith (1600 * M)
      (volume.withDensity fun z ↦ ENNReal.ofReal ((1 - ‖z‖) * planarLaplacian u z)) := by
  have hmain := isDiskCarlesonWith_subharmonic_laplacian hR hu hsub hbd hlow
  refine fun t h hh ↦ le_trans ?_ (hmain t hh)
  have hmeas_box : MeasurableSet (diskCarlesonBox t h) := by
    rw [← preimage_carlesonTent_diskToUpper t hh]
    exact measurable_diskToUpper (measurableSet_carlesonTent t h)
  rw [withDensity_apply _ hmeas_box, withDensity_apply _ hmeas_box]
  refine setLIntegral_mono' hmeas_box fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) (hsub z hz.1)

end CarlesonEnergyMeasures

end Complex

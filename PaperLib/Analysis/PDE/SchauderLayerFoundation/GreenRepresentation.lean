/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.BoundaryTrace
public import PaperLib.Analysis.Holder.HarmonicC1Holder
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import PaperLib.Analysis.Calculus.FullSpaceDivergence
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import PaperLib.Analysis.PDE.SchauderLayerFoundation.EpigraphDivergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Green Representation Formula on `C^{1,α}` Domains

This module proves the Green representation formula for `C^{1,α}` harmonic functions on bounded
`C^{1,α}` domains in `ℝⁿ` (`n ≥ 3`, `0 < α < 1`) under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.green_representation_ckHolder`:
  interior, boundary half-jump,
  and exterior vanishing identities for the double- minus single-layer potential representation of
  `u ∈ C^{1,α}_{harm}(\overline{Ω})`.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapters 2–3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

section SharedHelpers

private lemma ae_surf {n : ℕ} {Ω : Set (Rn n)} {P : Rn n → Prop} (hP : ∀ y ∈ frontier Ω, P y) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), P y := by
  rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall hP

private lemma rpow_add_eq {a b c x : ℝ} (hx : 0 < x) (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← Real.rpow_add hx, h]

private lemma rpow_mul_nat_sub_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x ^ a * x ^ (n - 1 : ℕ) = x ^ (a + n - 1) := by
  rw [← Real.rpow_natCast, Nat.cast_sub hn, ← Real.rpow_add hx]; congr 1; ring

private lemma volume_real_ball_eq {m : ℕ} (hm : 0 < m) (c : Rn m) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = r ^ m * volume.real (ball (0 : Rn m) 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [Measure.real_def, Measure.real_def, EuclideanSpace.volume_ball (Fin m),
    EuclideanSpace.volume_ball (Fin m) 0 1, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

private lemma surfaceMeasure_ball_real {n : ℕ} (c : Rn n) {R : ℝ} (hR : 0 < R) :
    (euclideanSurfaceMeasure (ball c R)).real univ =
      (n : ℝ) * volume.real (ball (0 : Rn n) 1) * R ^ (n - 1) := by
  have hs := TauCeti.euclideanHausdorffMeasure_sphere c hR
  rw [show Module.finrank ℝ (Rn n) = n by simp] at hs
  rw [Measure.real_def, euclideanSurfaceMeasure_def, Measure.restrict_apply_univ,
    frontier_ball _ hR.ne', hs, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ← Measure.real_def]

private lemma surfaceMeasure_integrable_of_continuousOn {n : ℕ} {Ω : Set (Rn n)}
    (_hFin : IsFiniteMeasure (euclideanSurfaceMeasure Ω)) (hK : IsCompact (frontier Ω))
    {f : Rn n → ℝ} (hf : ContinuousOn f (frontier Ω)) :
    Integrable f (euclideanSurfaceMeasure Ω) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  refine Integrable.of_bound ?_ M (ae_surf fun y hy ↦ hM y hy)
  rw [euclideanSurfaceMeasure_def]; exact hf.aestronglyMeasurable isClosed_frontier.measurableSet

end SharedHelpers

section FundamentalCutoff

private def gradFund (n : ℕ) (x y : Rn n) : Rn n :=
  toDualSymmL (fderiv ℝ (laplaceFundamentalSolution n) (y - x))

private lemma gradFund_inner {n : ℕ} (hn2 : n ≠ 2) (x y v : Rn n) :
    ⟪gradFund n x y, v⟫_ℝ = -fderiv ℝ (laplaceFundamentalSolution n) (x - y) v := by
  rw [gradFund, toDualSymmL_apply, ← toDual_symm_apply, show y - x = -(x - y) by abel,
    fderiv_laplaceFundamentalSolution_neg hn2 (x - y), map_neg, inner_neg_left, toDual_symm_apply]

private lemma gradFund_hasFDerivAt {n : ℕ} (x : Rn n) {y : Rn n} (hyx : y ≠ x) :
    HasFDerivAt (fun z ↦ laplaceFundamentalSolution n (x - z))
      (fderiv ℝ (laplaceFundamentalSolution n) (y - x)) y := by
  have hc := ((analyticOnNhd_laplaceFundamentalSolution n (y - x)
    (sub_ne_zero.mpr hyx)).differentiableAt.hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const x)
  rw [ContinuousLinearMap.comp_id] at hc
  rwa [show (fun z ↦ laplaceFundamentalSolution n (x - z)) = fun z ↦
    laplaceFundamentalSolution n (z - x) from funext fun _ ↦ laplaceFundamentalSolution_sub_comm ..]

private lemma gradFund_eq_gradient {n : ℕ} (x : Rn n) {y : Rn n} (hyx : y ≠ x) :
    gradFund n x y = gradient (fun z ↦ laplaceFundamentalSolution n (x - z)) y := by
  rw [gradFund, gradient, (gradFund_hasFDerivAt x hyx).fderiv, toDualSymmL_apply]

private lemma gradFund_contDiffOn {n : ℕ} (x : Rn n) : ContDiffOn ℝ 1 (gradFund n x) ({x}ᶜ) :=
  fun y hy ↦ ((toDualSymmL.contDiff.contDiffAt.comp (y - x)
    (((analyticOnNhd_fderiv_laplaceFundamentalSolution n (y - x)
      (sub_ne_zero.mpr hy)).contDiffAt).of_le (by norm_num : (1 : ℕ∞ω) ≤ ⊤))).comp y
    (contDiff_id.sub contDiff_const).contDiffAt).contDiffWithinAt

private lemma laplaceFund_sub_contDiffAt {n : ℕ} (x : Rn n) {y : Rn n} (hyx : y ≠ x) :
    ContDiffAt ℝ 1 (fun z ↦ laplaceFundamentalSolution n (x - z)) y :=
  (((analyticOnNhd_laplaceFundamentalSolution n _
    (sub_ne_zero.mpr hyx.symm)).contDiffAt).of_le (by norm_num : (1 : ℕ∞ω) ≤ ⊤)).comp y
    (contDiff_const.sub contDiff_id).contDiffAt

private lemma fderivDivergence_gradFund {n : ℕ} (x : Rn n) {y : Rn n} (hyx : y ≠ x) :
    MeasureTheory.fderivDivergence (gradFund n x) y = 0 := by
  have hev : gradFund n x =ᶠ[𝓝 y] gradient (fun z ↦ laplaceFundamentalSolution n (x - z)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hyx] with z hz; exact gradFund_eq_gradient x hz
  have hharm : HarmonicAt (fun z ↦ laplaceFundamentalSolution n (x - z)) y := by
    rw [show (fun z ↦ laplaceFundamentalSolution n (x - z)) = fun z ↦
      laplaceFundamentalSolution n (z - x) from
        funext fun _ ↦ laplaceFundamentalSolution_sub_comm ..]
    exact harmonicAt_laplaceFundamentalSolution_sub n hyx
  have hcongr : MeasureTheory.fderivDivergence (gradFund n x) y =
    MeasureTheory.fderivDivergence (gradient (fun z ↦ laplaceFundamentalSolution n (x - z))) y := by
    simp only [MeasureTheory.fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (fun z ↦ (gradFund n x z).ofLp j) =ᶠ[𝓝 y]
        fun z ↦ (gradient (fun z ↦ laplaceFundamentalSolution n (x - z)) z).ofLp j :=
      hev.mono fun z hz ↦ congrArg (fun v : Rn n ↦ v.ofLp j) hz
    rw [hj.fderiv_eq]
  rw [hcongr, ← MeasureTheory.laplacian_eq_fderivDivergence_gradient hharm.1,
    hharm.2.eq_of_nhds, Pi.zero_apply]

private lemma norm_gradFund_le {n : ℕ} (hn : 3 ≤ n) (x : Rn n) {y : Rn n} {ε : ℝ} (hε : 0 < ε)
    (hge : ε ≤ ‖y - x‖) :
    ‖gradFund n x y‖ ≤ |((n : ℝ) * volume.real (ball (0 : Rn n) 1))⁻¹| * ε ^ (1 - (n : ℝ)) := by
  have h3n : (3 : ℝ) ≤ n := (by exact_mod_cast hn)
  have hyx : y ≠ x := fun h ↦ by linarith [show ‖y - x‖ = 0 by simp [h]]
  rw [gradFund, toDualSymmL_apply, LinearIsometryEquiv.norm_map,
    norm_fderiv_laplaceFundamentalSolution (by omega) (sub_ne_zero.mpr hyx)]
  exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_nonpos hε hge (by linarith))
    (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)

private lemma abs_laplaceFund_le {n : ℕ} (hn : 3 ≤ n) (x : Rn n) {y : Rn n} {ε : ℝ} (hε : 0 < ε)
    (hge : ε ≤ ‖y - x‖) : |laplaceFundamentalSolution n (x - y)| ≤
      |((2 - (n : ℝ)) * unitSphereArea n)⁻¹| * ε ^ (2 - (n : ℝ)) := by
  have h3n : (3 : ℝ) ≤ n := (by exact_mod_cast hn)
  rw [laplaceFundamentalSolution_eq_rpow_div, div_eq_mul_inv, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε hge (by linarith)) (abs_nonneg _)

private lemma gradFund_fromCoord {n : ℕ} (hn2 : n ≠ 2) (C : BoundaryGraphChart n) (z : Rn n) :
    gradFund n C.center (C.fromCoord z) = C.rotation.symm (gradFund n 0 z) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [gradFund_inner hn2, BoundaryGraphChart.fromCoord_apply, sub_add_cancel_left,
    fderiv_laplaceFundamentalSolution_neg hn2, neg_apply, neg_neg,
    fderiv_laplaceFundamentalSolution_apply hn2, C.rotation.symm.norm_map,
    ← C.rotation.inner_map_map, C.rotation.apply_symm_apply]
  symm; rw [← C.rotation.inner_map_map, C.rotation.apply_symm_apply, gradFund_inner hn2 0 z,
    zero_sub, fderiv_laplaceFundamentalSolution_neg hn2, neg_apply, neg_neg,
    fderiv_laplaceFundamentalSolution_apply hn2]

private def rCut {n : ℕ} (x : Rn n) (ε : ℝ) (y : Rn n) : ℝ :=
  Real.smoothTransition ((‖y - x‖ - ε) / ε)

private lemma rCut_zero {n : ℕ} {x y : Rn n} {ε : ℝ} (hε : 0 < ε) (hy : ‖y - x‖ ≤ ε) :
    rCut x ε y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hε.le)

private lemma rCut_one {n : ℕ} {x y : Rn n} {ε : ℝ} (hε : 0 < ε) (hy : 2 * ε ≤ ‖y - x‖) :
    rCut x ε y = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

private lemma rCut_cd {n : ℕ} (x : Rn n) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (rCut x ε) := by
  rw [contDiff_iff_contDiffAt]; intro y; by_cases hy : y = x
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds y hε] with z hz
    exact rCut_zero hε (by rw [← hy]; exact (mem_ball.mp hz).le)
  · exact (Real.smoothTransition.contDiff.contDiffAt).comp y ((((contDiffAt_norm ℝ
      (sub_ne_zero.mpr hy)).comp y (contDiff_id.sub contDiff_const).contDiffAt).sub
      contDiffAt_const).div_const ε)

private lemma rCut_smul_zero {n : ℕ} {F : Type*} [SMul ℝ F] [Zero F]
    (hsmul : ∀ f : F, (0 : ℝ) • f = 0) (x : Rn n) {ε : ℝ} (hε : 0 < ε) {y : Rn n}
    (hy : y ∈ ball x ε) (G : Rn n → F) : (fun z ↦ rCut x ε z • G z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz; rw [rCut_zero hε (mem_ball.mp hz).le, hsmul]

private lemma rCut_smul_cwa {n : ℕ} {F : Rn n → Rn n} {s : Set (Rn n)} {x y : Rn n} {ε : ℝ}
    (hε : 0 < ε) (hF : y ∉ ball x ε → ContinuousWithinAt F s y) :
    ContinuousWithinAt (fun z ↦ rCut x ε z • F z) s y := by
  by_cases hy : y ∈ ball x ε
  · exact (continuousAt_const.congr
      (rCut_smul_zero (zero_smul ℝ) x hε hy F).symm).continuousWithinAt
  · exact ((rCut_cd x hε).continuous.continuousAt.continuousWithinAt).smul (hF hy)

private lemma rCut_smul_cdwa {n : ℕ} {F : Rn n → Rn n} {s : Set (Rn n)} {x y : Rn n} {ε : ℝ}
    (hε : 0 < ε) (hF : y ∉ ball x ε → ContDiffAt ℝ 1 F y) :
    ContDiffWithinAt ℝ 1 (fun z ↦ rCut x ε z • F z) s y := by
  by_cases hy : y ∈ ball x ε
  · exact ((contDiffAt_const (c := (0 : Rn n))).congr_of_eventuallyEq
      (rCut_smul_zero (zero_smul ℝ) x hε hy F)).contDiffWithinAt
  · exact (((rCut_cd x hε).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.smul
      (hF hy)).contDiffWithinAt

private lemma grad_rCut_lt {n : ℕ} {x y : Rn n} {ε : ℝ} (hε : 0 < ε) (hy : ‖y - x‖ < ε) :
    gradient (rCut x ε) y = 0 := by
  have hev : rCut x ε =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hy)] with z hz
    exact rCut_zero hε (mem_ball.mp hz).le
  rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]

private lemma grad_rCut_gt {n : ℕ} {x y : Rn n} {ε : ℝ} (hε : 0 < ε) (hy : 2 * ε < ‖y - x‖) :
    gradient (rCut x ε) y = 0 := by
  have hev : rCut x ε =ᶠ[𝓝 y] fun _ ↦ 1 := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_id.sub continuous_const).norm).mem_nhds hy] with z hz; exact rCut_one hε hz.le
  rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]

private lemma cont_grad_rCut {n : ℕ} (x : Rn n) {ε : ℝ} (hε : 0 < ε) :
    Continuous (gradient (rCut x ε)) :=
  TauCeti.gradient_eq_toDual_symm_comp_fderiv (rCut x ε) ▸
    (toDual ℝ _).symm.continuous.comp ((rCut_cd x hε).continuous_fderiv (by simp))

private lemma exists_bd_grad_rCut {n : ℕ} :
    ∃ L : ℝ, 0 < L ∧ ∀ {x y : Rn n} {ε : ℝ}, 0 < ε → ‖gradient (rCut x ε) y‖ ≤ L / ε := by
  obtain ⟨L₀, hL₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL₀_nn : 0 ≤ L₀ := (norm_nonneg _).trans (hL₀ 0)
  refine ⟨L₀ + 1, by linarith, fun {x y ε} hε ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx; rw [grad_rCut_lt hε (by simpa using hε), norm_zero]; positivity
  · have hc := (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hyx)).comp y
      ((hasFDerivAt_id y).sub_const x); rw [ContinuousLinearMap.comp_id] at hc
    have harg : HasFDerivAt (fun z : Rn n ↦ (‖z - x‖ - ε) / ε)
        ((ε⁻¹ * ‖y - x‖⁻¹) • innerSL ℝ (y - x)) y := by
      rw [show (fun z : Rn n ↦ (‖z - x‖ - ε) / ε) = fun z ↦ ε⁻¹ * (‖z - x‖ - ε) from
        funext fun _ ↦ by ring]
      exact ((hc.sub_const ε).const_mul ε⁻¹).congr_fderiv (smul_smul ε⁻¹ ‖y - x‖⁻¹ _)
    have hfd : HasFDerivAt (rCut x ε) _ y := harg.smoothTransition
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd.fderiv, smul_smul, norm_smul, Real.norm_eq_abs,
      innerSL_apply_norm]
    have hypos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    calc _ = |deriv Real.smoothTransition ((‖y - x‖ - ε) / ε)| * ε⁻¹ * (‖y - x‖⁻¹ * ‖y - x‖) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε), abs_of_pos (inv_pos.mpr hypos)]; ring
      _ = ‖deriv Real.smoothTransition ((‖y - x‖ - ε) / ε)‖ / ε := by
          rw [inv_mul_cancel₀ hypos.ne', mul_one, Real.norm_eq_abs, ← div_eq_mul_inv]
      _ ≤ (L₀ + 1) / ε := div_le_div_of_nonneg_right ((hL₀ _).trans (by linarith)) hε.le

private lemma inner_rCut_gf_fromCoord {n : ℕ} (hn2 : n ≠ 2) (C : BoundaryGraphChart n)
    {ε : ℝ} (hε : 0 < ε) (z : Rn n) :
    ⟪gradient (rCut C.center ε) (C.fromCoord z), gradFund n C.center (C.fromCoord z)⟫_ℝ =
      ⟪gradient (rCut 0 ε) z, gradFund n 0 z⟫_ℝ := by
  have hfrom_fd : HasFDerivAt C.fromCoord C.rotation.symm.toContinuousLinearMap z := by
    rw [show C.fromCoord = fun w ↦ C.center + C.rotation.symm.toContinuousLinearMap w from
      funext (BoundaryGraphChart.fromCoord_apply C)]
    exact (C.rotation.symm.toContinuousLinearMap.hasFDerivAt).const_add C.center
  have hcomp : rCut C.center ε ∘ C.fromCoord = rCut 0 ε := by
    ext w; simp [rCut, BoundaryGraphChart.fromCoord_apply, C.rotation.symm.norm_map]
  have hfd_comp := ((rCut_cd C.center hε).differentiable
    (by simp) _).hasFDerivAt.comp z hfrom_fd
  rw [hcomp] at hfd_comp; rw [gradFund_fromCoord hn2 C z, inner_gradient_left]
  change (fderiv ℝ (rCut C.center ε) (C.fromCoord z) ∘L
    C.rotation.symm.toContinuousLinearMap) (gradFund n 0 z) = _
  rw [← hfd_comp.fderiv, inner_gradient_left]

private lemma fderivDivergence_rCut_gf {n : ℕ} (x y : Rn n) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.fderivDivergence (fun z ↦ rCut x ε z • gradFund n x z) y =
      ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ := by
  by_cases hy : y ∈ ball x ε
  · have hcongr : MeasureTheory.fderivDivergence (fun z ↦ rCut x ε z • gradFund n x z) y =
    MeasureTheory.fderivDivergence (fun _ ↦ (0 : Rn n)) y := by
      simp only [MeasureTheory.fderivDivergence_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (fun z ↦ (rCut x ε z • gradFund n x z).ofLp j) =ᶠ[𝓝 y]
          fun _ ↦ (0 : Rn n).ofLp j :=
        (rCut_smul_zero (zero_smul ℝ) x hε hy _).mono fun z hz ↦
          congrArg (fun v : Rn n ↦ v.ofLp j) hz
      rw [hj.fderiv_eq]
    rw [hcongr, MeasureTheory.fderivDivergence_const, grad_rCut_lt hε (mem_ball.mp hy),
      inner_zero_left]
  · have hyx : y ≠ x := fun h ↦ hy (h ▸ mem_ball_self hε)
    rw [MeasureTheory.fderivDivergence_smul ((rCut_cd x hε).differentiable (by simp) y)
        (((gradFund_contDiffOn x).differentiableOn one_ne_zero).differentiableAt
          (isOpen_compl_singleton.mem_nhds hyx)), fderivDivergence_gradFund x hyx, mul_zero,
            add_zero]

private lemma cont_rCut_gf {n : ℕ} (x : Rn n) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun y ↦ ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ) := by
  rw [continuous_iff_continuousAt]; intro y; by_cases hy : y ∈ ball x ε
  · have hev : (fun z ↦ ⟪gradient (rCut x ε) z, gradFund n x z⟫_ℝ) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [grad_rCut_lt hε (mem_ball.mp hz), inner_zero_left]
    exact continuousAt_const.congr hev.symm
  · exact (cont_grad_rCut x hε).continuousAt.inner
      ((gradFund_contDiffOn x).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds fun h ↦ hy (h ▸ mem_ball_self hε)))

private lemma int_rCut_gf {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : Rn n ↦ ⟪gradient (rCut 0 ε) y, gradFund n 0 y⟫_ℝ) := by
  refine (cont_rCut_gf 0 hε).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ε)) fun y hy ↦ ?_)
  rw [mem_closedBall_zero_iff]; by_contra! hgt
  exact hy (by dsimp only; rw [grad_rCut_gt hε (by simpa), inner_zero_left])

private lemma int_ball_rCut_gf {n : ℕ} (hn : 3 ≤ n) (x : Rn n) {ε R₀ : ℝ} (hε : 0 < ε)
    (hR₀ : 2 * ε < R₀) : ∫ y in ball x R₀, ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ = 1 := by
  have hn0 : 0 < n := (by omega); have hn2 : n ≠ 2 := (by omega)
  have hR₀_pos : 0 < R₀ := by linarith
  have hB : IsBoundedCkHolderDomain 1 ((1 / 2 : ℝ≥0) : ℝ) (ball x R₀) :=
    isBoundedCkHolderDomain_ball (by omega) le_rfl (by norm_num) (by norm_num) hR₀_pos x
  let F := fun y ↦ rCut x ε y • gradFund n x y
  obtain ⟨B, hB_bd⟩ := (isCompact_closedBall x R₀).exists_bound_of_continuousOn
    (cont_rCut_gf x hε).continuousOn
  have hF_cont : Continuous F := continuousOn_univ.mp fun y _ ↦ rCut_smul_cwa hε fun hy ↦
    ((gradFund_contDiffOn x).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds fun h ↦ hy (h ▸ mem_ball_self hε))).continuousWithinAt
  have hF_cd : ContDiffOn ℝ 1 F (ball x R₀) := fun y _ ↦ rCut_smul_cdwa hε fun hy ↦
    (gradFund_contDiffOn x).contDiffAt
      (isOpen_compl_singleton.mem_nhds fun h ↦ hy (h ▸ mem_ball_self hε))
  obtain ⟨_, _, hgg⟩ := gaussGreen_ckHolder hB hF_cont.continuousOn hF_cd fun y hy ↦ by
    rw [fderivDivergence_rCut_gf x y hε]; exact hB_bd y (ball_subset_closedBall hy)
  let c₀ : ℝ := ((n : ℝ) * volume.real (ball (0 : Rn n) 1) * R₀ ^ (n - 1))⁻¹
  have h_ae : (fun y ↦ ⟪F y, c1OutwardNormal hn0 (ball x R₀) y⟫_ℝ) =ᵐ[
      euclideanSurfaceMeasure (ball x R₀)] fun _ ↦ c₀ := ae_surf fun y hy ↦ by
    have hy_s : ‖y - x‖ = R₀ := by
      rw [frontier_ball _ hR₀_pos.ne', mem_sphere, dist_eq_norm] at hy; exact hy
    dsimp only; rw [show F y = gradFund n x y by simp [F, rCut_one hε (by linarith)],
      c1OutwardNormal_ball hn0 x hR₀_pos hy, gradFund_inner hn2, show x - y = -(y - x) by abel,
      fderiv_laplaceFundamentalSolution_neg hn2, neg_apply, neg_neg,
      fderiv_laplaceFundamentalSolution_apply hn2, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hy_s]
    have hpow : R₀ ^ (-(n : ℝ)) * (R₀⁻¹ * R₀ ^ 2) = (R₀ ^ (n - 1))⁻¹ := by
      rw [← Real.rpow_neg_one, show (R₀ ^ 2 : ℝ) = R₀ ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add hR₀_pos, ← Real.rpow_add hR₀_pos, ← Real.rpow_natCast R₀ (n - 1),
        Nat.cast_sub (by omega : 1 ≤ n), ← Real.rpow_neg hR₀_pos.le]; congr 1; ring
    rw [mul_assoc, hpow]; dsimp only [c₀]; ring
  rw [setIntegral_congr_fun measurableSet_ball fun y _ ↦ (fderivDivergence_rCut_gf x y hε).symm,
    hgg,
    integral_congr_ae h_ae, integral_const, smul_eq_mul, surfaceMeasure_ball_real x hR₀_pos]
  dsimp only [c₀]; field_simp [(by positivity : (n : ℝ) ≠ 0),
    (TauCeti.volume_real_unitBall_pos n).ne', (pow_pos hR₀_pos _).ne']

private lemma int_full_rCut_gf {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∫ y, ⟪gradient (rCut 0 ε) y, gradFund n 0 y⟫_ℝ = 1 := by
  have hcompl : ∀ y ∉ ball (0 : Rn n) (3 * ε), ⟪gradient (rCut 0 ε) y, gradFund n 0 y⟫_ℝ = 0 :=
    fun y hy ↦ by
      rw [mem_ball_zero_iff, not_lt] at hy
      rw [grad_rCut_gt hε (by simpa using (by linarith : 2 * ε < ‖y‖)), inner_zero_left]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact int_ball_rCut_gf hn 0 hε (by linarith)

private lemma int_half_rCut_gf {n : ℕ} (hn : 3 ≤ n) {w : Rn n} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in {z | 0 < ⟪w, z⟫_ℝ}, ⟪gradient (rCut 0 ε) y, gradFund n 0 y⟫_ℝ = (2 : ℝ)⁻¹ := by
  have hn2 : n ≠ 2 := (by omega)
  let φ : Rn n → ℝ := fun y ↦ ⟪gradient (rCut 0 ε) y, gradFund n 0 y⟫_ℝ
  have hφ_int : Integrable φ := int_rCut_gf hε
  let Hp : Set (Rn n) := {z | 0 < ⟪w, z⟫_ℝ}; let Hm : Set (Rn n) := {z | ⟪w, z⟫_ℝ < 0}
  let H0 : Submodule ℝ (Rn n) := LinearMap.ker ((innerSL ℝ w).toLinearMap)
  have hH0_null : volume (H0 : Set (Rn n)) = 0 := Measure.addHaar_submodule volume H0 fun h ↦ by
    have hw_in : w ∈ H0 := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] at hw_in; exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_in))
  have hunion : Hp ∪ Hm = (H0 : Set (Rn n))ᶜ := by
    ext z; simp only [Hp, Hm, H0, mem_union, mem_compl_iff, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, mem_ofPred_eq]
    exact or_comm.trans ne_iff_lt_or_gt.symm
  have hH0_closed : IsClosed (H0 : Set (Rn n)) :=
    isClosed_eq (innerSL ℝ w).continuous continuous_const
  have hdisj : Disjoint Hp Hm :=
    disjoint_left.mpr fun _ (h1 : 0 < ⟪w, _⟫_ℝ) (h2 : ⟪w, _⟫_ℝ < 0) ↦ lt_asymm h1 h2
  have hsplit : (∫ y in Hp, φ y) + (∫ y in Hm, φ y) = 1 := by
    rw [← setIntegral_union hdisj
        (isOpen_lt (innerSL ℝ w).continuous continuous_const).measurableSet
        hφ_int.integrableOn hφ_int.integrableOn, hunion,
      setIntegral_compl hH0_closed.measurableSet hφ_int, Measure.restrict_eq_zero.mpr hH0_null,
      integral_zero_measure, sub_zero]
    exact int_full_rCut_gf hn hε
  have hsymm : ∫ y in Hm, φ y = ∫ y in Hp, φ y := by
    let e : Rn n ≃ₗᵢ[ℝ] Rn n := LinearIsometryEquiv.neg ℝ
    have hcomp : rCut (0 : Rn n) ε ∘ e = rCut 0 ε := by ext v; simp [rCut, e, norm_neg]
    have hpre : Neg.neg ⁻¹' Hm = Hp := by
      ext z; simp only [Hp, Hm, mem_preimage, mem_ofPred_eq, inner_neg_right, neg_lt_zero]
    rw [← (Measure.measurePreserving_neg _).setIntegral_preimage_emb
      (Homeomorph.neg _).measurableEmbedding φ Hm, hpre]
    refine setIntegral_congr_fun (isOpen_lt continuous_const (innerSL ℝ w).continuous).measurableSet
      fun z _ ↦ ?_
    have hg := TauCeti.gradient_comp_linearIsometryEquiv_right e (rCut 0 ε) z; rw [hcomp] at hg
    change gradient (rCut 0 ε) z = -gradient (rCut 0 ε) (-z) at hg
    have hgn : gradFund n 0 (-z) = -gradFund n 0 z := by
      rw [gradFund, gradFund, sub_zero, sub_zero, fderiv_laplaceFundamentalSolution_neg hn2 z,
        map_neg]
    simp only [φ]; rw [← neg_neg (gradient (rCut 0 ε) (-z)), ← hg, hgn, inner_neg_neg]
  linarith

end FundamentalCutoff

section GreenRepresentationTheorem

private lemma uExt_of_mem {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) {y : Rn n} (hy : y ∈ closure Ω) :
    u.toClosureC1Holder.extZero y = u ⟨y, hy⟩ := by
  rw [u.toClosureC1Holder.extZero_of_mem hy, HarmonicClosureC1Holder.toClosureC1Holder_apply]

private def uGrad {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (u : HarmonicClosureC1Holder α Ω)
    (y : Rn n) : Rn n :=
  by classical exact if hy : y ∈ closure Ω then toDualSymmL (u.gradHolder ⟨y, hy⟩) else 0

private lemma uGrad_mem {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) {y : Rn n} (hy : y ∈ closure Ω) :
    uGrad u y = toDualSymmL (u.gradHolder ⟨y, hy⟩) := by
  dsimp only [uGrad]; classical exact dite_eq_left hy

private lemma norm_uGrad_le {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) {y : Rn n} (hy : y ∈ closure Ω) :
    ‖uGrad u y‖ ≤ ‖u.gradHolder‖ := by
  rw [uGrad_mem u hy, toDualSymmL_apply, LinearIsometryEquiv.norm_map]
  exact u.gradHolder.norm_apply_le ⟨y, hy⟩

private lemma uGrad_cont {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) : ContinuousOn (uGrad u) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (toDualSymmL.continuous.comp u.gradHolder.continuous).congr fun z ↦ by
    rw [Function.comp_apply, Set.domRestrict_apply, uGrad_mem u z.property]

private lemma uExt_cont {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (u : HarmonicClosureC1Holder α Ω) : ContinuousOn u.toClosureC1Holder.extZero (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]; exact u.toClosureC1Holder.valHolder.continuous.congr
    fun z ↦ by rw [Set.domRestrict_apply, ClosureC1Holder.valHolder_apply,
      u.toClosureC1Holder.extZero_of_mem z.property]

private lemma uExt_harm {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) :
    HarmonicOnNhd u.toClosureC1Holder.extZero Ω := by
  have h := u.harmonicOnNhd_extZero; rwa [hΩ.isOpen.interior_eq] at h

private lemma uGrad_eq_grad {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) {y : Rn n}
    (hy : y ∈ Ω) : uGrad u =ᶠ[𝓝 y] gradient u.toClosureC1Holder.extZero := by
  filter_upwards [hΩ.isOpen.mem_nhds hy] with z hz
  have hfd : HasFDerivAt u.toClosureC1Holder.extZero (u.gradHolder ⟨z, subset_closure hz⟩) z :=
    u.gradHolder_eq ▸ u.toClosureC1Holder.hasFDerivAt_extZero (hΩ.isOpen.interior_eq.symm ▸ hz)
  rw [uGrad_mem u (subset_closure hz), gradient, hfd.fderiv, toDualSymmL_apply]

private lemma uGrad_cd {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) :
    ContDiffOn ℝ 1 (uGrad u) Ω := fun x hx ↦ by
  have hfd_at := ((uExt_harm hΩ u).contDiffOn.contDiffAt
    (hΩ.isOpen.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
  exact ((toDualSymmL.contDiff.contDiffAt.comp x hfd_at).congr_of_eventuallyEq (Eventually.of_forall
    fun _ ↦ by simp [gradient, toDualSymmL_apply])).congr_of_eventuallyEq
      (uGrad_eq_grad hΩ u hx) |>.contDiffWithinAt

private lemma fderivDivergence_uGrad {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) {y : Rn n}
    (hy : y ∈ Ω) : MeasureTheory.fderivDivergence (uGrad u) y = 0 := by
  have hcongr : MeasureTheory.fderivDivergence (uGrad u) y =
      MeasureTheory.fderivDivergence (gradient u.toClosureC1Holder.extZero) y := by
    simp only [MeasureTheory.fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (fun z ↦ (uGrad u z).ofLp j) =ᶠ[𝓝 y]
        fun z ↦ (gradient u.toClosureC1Holder.extZero z).ofLp j :=
      (uGrad_eq_grad hΩ u hy).mono fun z hz ↦ congrArg (fun v : Rn n ↦ v.ofLp j) hz
    rw [hj.fderiv_eq]
  rw [hcongr, ← MeasureTheory.laplacian_eq_fderivDivergence_gradient
    ((uExt_harm hΩ u).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hy))]
  exact u.laplacian_eq_zero (fun z hz ↦ uExt_of_mem u (subset_closure (interior_subset hz)))
    (hΩ.isOpen.interior_eq.symm ▸ hy)

private def gField {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (x : Rn n)
    (u : HarmonicClosureC1Holder α Ω) (y : Rn n) : Rn n :=
  u.toClosureC1Holder.extZero y • gradFund n x y -
    laplaceFundamentalSolution n (x - y) • uGrad u y

private lemma gField_cdAt {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) (x : Rn n)
    {y : Rn n} (hy : y ∈ Ω) (hyx : y ≠ x) : ContDiffAt ℝ 1 (gField x u) y :=
  (((uExt_harm hΩ u).contDiffOn.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt
    (hΩ.isOpen.mem_nhds hy) |>.smul
      ((gradFund_contDiffOn x).contDiffAt (isOpen_compl_singleton.mem_nhds hyx))).sub
    ((laplaceFund_sub_contDiffAt x hyx).smul
      ((uGrad_cd hΩ u).contDiffAt (hΩ.isOpen.mem_nhds hy)))

private lemma fderivDivergence_gField {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) (x : Rn n)
    {y : Rn n} (hy : y ∈ Ω) (hyx : y ≠ x) : MeasureTheory.fderivDivergence (gField x u) y = 0 := by
  have hu_diff := (((uExt_harm hΩ u).contDiffOn.of_le
    (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero).differentiableAt
    (hΩ.isOpen.mem_nhds hy)
  have hg_diff := ((gradFund_contDiffOn x).differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hyx)
  have hS_diff := (gradFund_hasFDerivAt x hyx).differentiableAt
  have hgu_diff := ((uGrad_cd hΩ u).differentiableOn one_ne_zero).differentiableAt
    (hΩ.isOpen.mem_nhds hy)
  have hsub : gField x u = fun z ↦ (u.toClosureC1Holder.extZero z • gradFund n x z) +
      (-(laplaceFundamentalSolution n (x - z) • uGrad u z)) :=
    funext fun z ↦ by simp [gField, sub_eq_add_neg]
  have hneg : MeasureTheory.fderivDivergence (fun z ↦ -(laplaceFundamentalSolution n (x -
    z) • uGrad u z)) y =
      -MeasureTheory.fderivDivergence (fun z ↦ laplaceFundamentalSolution n (x -
        z) • uGrad u z) y :=
    MeasureTheory.fderivDivergence_neg
  rw [hsub, MeasureTheory.fderivDivergence_add (F :=
    fun z ↦ u.toClosureC1Holder.extZero z • gradFund n x z)
      (G := fun z ↦ -(laplaceFundamentalSolution n (x - z) • uGrad u z))
      (hu_diff.smul hg_diff) (hS_diff.smul hgu_diff).neg,
        MeasureTheory.fderivDivergence_smul hu_diff hg_diff,
    fderivDivergence_gradFund x hyx, mul_zero, add_zero, hneg,
      MeasureTheory.fderivDivergence_smul hS_diff hgu_diff,
    fderivDivergence_uGrad hΩ u hy, mul_zero, add_zero, ← gradFund_eq_gradient x hyx,
    (uGrad_eq_grad hΩ u hy).eq_of_nhds, real_inner_comm, add_neg_cancel]

private lemma int_dbl {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (_hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) (x : Rn n) :
    Integrable (fun y ↦ -(fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        (c1OutwardNormal (by omega : 0 < n) Ω y) *
        extFrontierFun Ω (fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) y))
      (euclideanSurfaceMeasure Ω) := by
  have hn0 : 0 < n := by omega
  have hn2 : n ≠ 2 := by omega
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let σ := euclideanSurfaceMeasure Ω; let cₙ : ℝ := ((n : ℝ) * volume.real (ball (0 : Rn n) 1))⁻¹
  let g : Rn n → ℝ := fun y ↦ -(cₙ * ‖x - y‖ ^ (-(n : ℝ)) *
    ⟪x - y, c1OutwardNormal hn0 Ω y⟫_ℝ * u.toClosureC1Holder.extZero y)
  have heq : (fun y ↦ -(fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal hn0 Ω y) * extFrontierFun Ω (fun z ↦
        HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) y)) =ᵐ[σ] g := ae_surf fun y hy ↦ by
    dsimp only [g]; rw [fderiv_laplaceFundamentalSolution_apply hn2, extFrontierFun_of_mem _ hy,
      HarmonicClosureC1Holder.boundaryTraceCLM_apply, uExt_of_mem u (frontier_subset_closure hy)]
  suffices hg : Integrable g σ from hg.congr heq.symm
  have hsub_c : Continuous (fun y : Rn n ↦ x - y) := continuous_const.sub continuous_id
  have hmeas_g : AEStronglyMeasurable g σ := by
    have h1 : AEStronglyMeasurable (fun y ↦ cₙ * ‖x - y‖ ^ (-(n : ℝ))) σ :=
      ((hsub_c.norm.measurable.pow_const (-(n : ℝ))).const_mul cₙ).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y ↦ ⟪x - y, c1OutwardNormal hn0 Ω y⟫_ℝ) σ := by
      dsimp only [σ]; rw [euclideanSurfaceMeasure_def]
      exact (hsub_c.continuousOn.inner (continuousOn_c1OutwardNormal hC1)).aestronglyMeasurable
        isClosed_frontier.measurableSet
    have h3 : AEStronglyMeasurable u.toClosureC1Holder.extZero σ := by
      dsimp only [σ]; rw [euclideanSurfaceMeasure_def]
      exact ((uExt_cont u).mono frontier_subset_closure).aestronglyMeasurable
        isClosed_frontier.measurableSet
    exact ((h1.mul h2).mul h3).neg
  by_cases hxfr : x ∈ frontier Ω
  · obtain ⟨C_ch, _, hch⟩ := abs_inner_sub_c1OutwardNormal_le hΩ
    have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨_, _, hsing⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
      hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ))
      (by linarith : (n : ℝ) - 1 - (α : ℝ) < (n : ℝ) - 1)
    let K : ℝ := |cₙ| * C_ch * ‖u.toClosureC1Holder‖
    refine ((hsing x).1.const_mul K).mono hmeas_g (ae_surf fun y hy ↦ ?_)
    dsimp only [g]; rw [norm_neg, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hxy : y = x
    · subst hxy; simp only [sub_self, norm_zero, inner_zero_left, mul_zero, abs_zero, zero_mul]
      exact norm_nonneg _
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
      have hu_bd : |u.toClosureC1Holder.extZero y| ≤ ‖u.toClosureC1Holder‖ := by
        rw [u.toClosureC1Holder.extZero_of_mem (frontier_subset_closure hy)]
        exact u.toClosureC1Holder.norm_apply_le ⟨y, frontier_subset_closure hy⟩
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))]
      calc _ ≤ |cₙ| * ‖x - y‖ ^ (-(n : ℝ)) * (C_ch * ‖x - y‖ ^ (1 + (α : ℝ))) *
              ‖u.toClosureC1Holder‖ := by gcongr; exact hch x hxfr y hy
        _ = K * (‖x - y‖ ^ (-(n : ℝ)) * ‖x - y‖ ^ (1 + (α : ℝ))) := by dsimp [K]; ring
        _ = K * ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
            rw [rpow_add_eq hpos (c := -((n : ℝ) - 1 - (α : ℝ))) (by ring)]
  · refine surfaceMeasure_integrable_of_continuousOn
      (isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ)
      (hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
      (((continuousOn_const.mul (hsub_c.norm.continuousOn.rpow_const fun y hy ↦ Or.inl
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hxfr (h ▸ hy))))).mul
          (hsub_c.continuousOn.inner (continuousOn_c1OutwardNormal hC1))).mul
            ((uExt_cont u).mono frontier_subset_closure)).neg

private lemma int_sgl {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) (x : Rn n) :
    Integrable (fun y ↦ laplaceFundamentalSolution n (x - y) *
        extFrontierFun Ω (fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) y)
      (euclideanSurfaceMeasure Ω) := by
  have hn0 : 0 < n := by omega
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let σ := euclideanSurfaceMeasure Ω; have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_, _, hsing⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 2)
    (by linarith : (n : ℝ) - 2 < (n : ℝ) - 1)
  let d₀ : ℝ := ((2 - (n : ℝ)) * unitSphereArea n)⁻¹
  let g : Rn n → ℝ := fun y ↦
    d₀ * ‖x - y‖ ^ (-((n : ℝ) - 2)) * ⟪uGrad u y, c1OutwardNormal hn0 Ω y⟫_ℝ
  have heq : (fun y ↦ laplaceFundamentalSolution n (x - y) * extFrontierFun Ω (fun z ↦
      HarmonicClosureC1Holder.normalDerivCLM hΩ u z) y) =ᵐ[σ] g := ae_surf fun y hy ↦ by
    dsimp only [g]; rw [laplaceFundamentalSolution_eq_rpow_div,
      show (2 : ℝ) - n = -((n : ℝ) - 2) by ring, div_eq_mul_inv, mul_comm,
      extFrontierFun_of_mem _ hy, HarmonicClosureC1Holder.normalDerivCLM_apply,
      uGrad_mem u (frontier_subset_closure hy), toDualSymmL_apply, toDual_symm_apply]
    dsimp only [d₀]; ring
  suffices hg : Integrable g σ from hg.congr heq.symm
  have hmeas_g : AEStronglyMeasurable g σ := by
    have h1 : AEStronglyMeasurable (fun y : Rn n ↦ d₀ * ‖x - y‖ ^ (-((n : ℝ) - 2))) σ :=
      ((((continuous_const (y := x)).sub continuous_id).norm.measurable.pow_const
        (-((n : ℝ) - 2))).const_mul d₀).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y ↦ ⟪uGrad u y, c1OutwardNormal hn0 Ω y⟫_ℝ) σ := by
      dsimp only [σ]; rw [euclideanSurfaceMeasure_def]
      exact (((uGrad_cont u).mono frontier_subset_closure).inner
        (continuousOn_c1OutwardNormal hC1)).aestronglyMeasurable isClosed_frontier.measurableSet
    exact h1.mul h2
  let K : ℝ := |d₀| * ‖u.gradHolder‖
  refine ((hsing x).1.const_mul K).mono hmeas_g (ae_surf fun y hy ↦ ?_)
  dsimp only [g]; rw [norm_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))]
  have hinn : |⟪uGrad u y, c1OutwardNormal hn0 Ω y⟫_ℝ| ≤ ‖u.gradHolder‖ :=
    (abs_real_inner_le_norm _ _).trans (by
      rw [norm_c1OutwardNormal hC1 hy, mul_one]
      exact norm_uGrad_le u (frontier_subset_closure hy))
  calc _ ≤ |d₀| * ‖x - y‖ ^ (-((n : ℝ) - 2)) * ‖u.gradHolder‖ := by gcongr
    _ = K * ‖x - y‖ ^ (-((n : ℝ) - 2)) := by dsimp [K]; ring

private lemma gField_inner_ae {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) (x : Rn n) :
    (fun y ↦ ⟪gField x u y, c1OutwardNormal (by omega : 0 < n) Ω y⟫_ℝ) =ᵐ[
        euclideanSurfaceMeasure Ω]
      fun y ↦ -(fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (c1OutwardNormal (by omega : 0 < n) Ω y) *
          extFrontierFun Ω (fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) y) -
        laplaceFundamentalSolution n (x - y) *
          extFrontierFun Ω (fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) y :=
  ae_surf fun y hy ↦ by
    have hcl := frontier_subset_closure hy
    dsimp only; rw [gField, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      gradFund_inner (by omega), uGrad_mem u hcl, toDualSymmL_apply, toDual_symm_apply,
      uExt_of_mem u hcl, extFrontierFun_of_mem _ hy, extFrontierFun_of_mem _ hy,
      HarmonicClosureC1Holder.boundaryTraceCLM_apply, HarmonicClosureC1Holder.normalDerivCLM_apply]
    ring

private def glCombo {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω)
    (x : Rn n) : ℝ :=
  doubleLayerPotential (by omega : 0 < n) Ω
      (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) x -
    singleLayerPotential Ω
      (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) x

private lemma int_gField_eq {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) (x : Rn n) :
    (∫ y, ⟪gField x u y, c1OutwardNormal (by omega : 0 < n) Ω y⟫_ℝ
      ∂(euclideanSurfaceMeasure Ω)) = glCombo hn hΩ u x := by
  rw [integral_congr_ae (gField_inner_ae hn hΩ u x),
    integral_sub (int_dbl hn hα₀ hα₁ hΩ u x)
      (int_sgl hn hΩ u x),
    integral_neg, glCombo, doubleLayerPotential_def, singleLayerPotential_def]

private lemma green_ext {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) {x : Rn n} (hx : x ∈ (closure Ω)ᶜ) :
    glCombo hn hΩ u x = 0 := by
  have hS : ContinuousOn (fun y ↦ laplaceFundamentalSolution n (x - y)) (closure Ω) :=
    (analyticOnNhd_laplaceFundamentalSolution n).continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn
      fun _ hy ↦ sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
  have hF_cont : ContinuousOn (gField x u) (closure Ω) :=
    ((uExt_cont u).smul ((gradFund_contDiffOn x).continuousOn.mono fun y hy hmem ↦
      hx (by rwa [mem_singleton_iff.mp hmem] at hy))).sub (hS.smul (uGrad_cont u))
  obtain ⟨_, _, hgg⟩ := gaussGreen_ckHolder hΩ hF_cont (fun _ hy ↦ (gField_cdAt hΩ u x hy
      fun h ↦ hx (subset_closure (h ▸ hy))).contDiffWithinAt)
    fun _ hy ↦ by rw [fderivDivergence_gField hΩ u x hy fun h ↦ hx (subset_closure (h ▸ hy)),
      abs_zero]
  have hvol0 : ∫ y in Ω, MeasureTheory.fderivDivergence (gField x u) y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero
    fun _ hy ↦ fderivDivergence_gField hΩ u x hy fun h ↦ hx (subset_closure (h ▸ hy))
  rw [hvol0, int_gField_eq hn hα₀ hα₁ hΩ u x] at hgg; exact hgg.symm

private def errFun {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (u : HarmonicClosureC1Holder α Ω)
    {x : Rn n} (hxcl : x ∈ closure Ω) (ε : ℝ) (y : Rn n) : ℝ :=
  (u.toClosureC1Holder.extZero y - u ⟨x, hxcl⟩) *
      ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ -
    laplaceFundamentalSolution n (x - y) * ⟪gradient (rCut x ε) y, uGrad u y⟫_ℝ

private lemma gg_rCut_gf {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) {x : Rn n}
    (hxcl : x ∈ closure Ω) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in Ω, (u ⟨x, hxcl⟩ * ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ +
        errFun u hxcl ε y)) =
      ∫ y, rCut x ε y * ⟪gField x u y, c1OutwardNormal (by omega : 0 < n) Ω y⟫_ℝ
        ∂(euclideanSurfaceMeasure Ω) := by
  obtain ⟨L, _, hLbd⟩ := exists_bd_grad_rCut (n := n)
  let cₙ : ℝ := ((n : ℝ) * volume.real (ball (0 : Rn n) 1))⁻¹
  let d₀ : ℝ := ((2 - (n : ℝ)) * unitSphereArea n)⁻¹
  let B : ℝ := (L / ε) * (‖u.toClosureC1Holder‖ * (|cₙ| * ε ^ (1 - (n : ℝ))) +
    (|d₀| * ε ^ (2 - (n : ℝ))) * ‖u.gradHolder‖)
  have hcont : ContinuousOn (fun y ↦ rCut x ε y • gField x u y) (closure Ω) :=
    fun y hy ↦ rCut_smul_cwa hε fun hyb ↦ by
      have hyx : y ≠ x := fun h ↦ hyb (h ▸ mem_ball_self hε)
      exact ((uExt_cont u y hy).smul ((gradFund_contDiffOn x).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hyx)).continuousWithinAt).sub
        ((laplaceFund_sub_contDiffAt x hyx).continuousAt.continuousWithinAt.smul
          (uGrad_cont u y hy))
  have hcd : ContDiffOn ℝ 1 (fun y ↦ rCut x ε y • gField x u y) Ω := fun y hy ↦
    rCut_smul_cdwa hε fun hyb ↦
      gField_cdAt hΩ u x hy fun h ↦ hyb (h ▸ mem_ball_self hε)
  have hvec : ∀ y ∈ Ω, MeasureTheory.fderivDivergence (fun z ↦ rCut x ε z • gField x u z) y =
      ⟪gradient (rCut x ε) y, gField x u y⟫_ℝ := fun y hy ↦ by
    by_cases hyb : y ∈ ball x ε
    · have hcongr : MeasureTheory.fderivDivergence (fun z ↦ rCut x ε z • gField x u z) y =
          MeasureTheory.fderivDivergence (fun _ ↦ (0 : Rn n)) y := by
        simp only [MeasureTheory.fderivDivergence_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (fun z ↦ (rCut x ε z • gField x u z).ofLp j) =ᶠ[𝓝 y]
            fun _ ↦ (0 : Rn n).ofLp j :=
          (rCut_smul_zero (zero_smul ℝ) x hε hyb _).mono fun z hz ↦
            congrArg (fun v : Rn n ↦ v.ofLp j) hz
        rw [hj.fderiv_eq]
      rw [hcongr, MeasureTheory.fderivDivergence_const, grad_rCut_lt hε (mem_ball.mp hyb),
        inner_zero_left]
    · have hyx : y ≠ x := fun h ↦ hyb (h ▸ mem_ball_self hε)
      rw [MeasureTheory.fderivDivergence_smul ((rCut_cd x hε).differentiable (by simp) y)
          ((gField_cdAt hΩ u x hy hyx).differentiableAt one_ne_zero),
        fderivDivergence_gField hΩ u x hy hyx, mul_zero, add_zero]
  have hdiv_bd : ∀ y ∈ Ω, |MeasureTheory.fderivDivergence (fun z ↦ rCut x ε z • gField x u z) y| ≤
    B :=
    fun y hy ↦ by
      rw [hvec y hy]; by_cases hyb : y ∈ ball x ε
      · rw [grad_rCut_lt hε (mem_ball.mp hyb), inner_zero_left, abs_zero]
        dsimp only [B]; positivity
      · have hge : ε ≤ ‖y - x‖ := not_lt.mp (mem_ball.not.mp hyb)
        have hu_bd : |u.toClosureC1Holder.extZero y| ≤ ‖u.toClosureC1Holder‖ := by
          rw [u.toClosureC1Holder.extZero_of_mem (subset_closure hy)]
          exact u.toClosureC1Holder.norm_apply_le ⟨y, subset_closure hy⟩
        have hgf_bd : ‖gField x u y‖ ≤ ‖u.toClosureC1Holder‖ * (|cₙ| * ε ^ (1 - (n : ℝ))) +
            (|d₀| * ε ^ (2 - (n : ℝ))) * ‖u.gradHolder‖ := by
          rw [gField]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hu_bd (norm_gradFund_le hn x hε hge) (norm_nonneg _) (norm_nonneg _)
          · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (abs_laplaceFund_le hn x hε hge)
              (norm_uGrad_le u (subset_closure hy)) (norm_nonneg _) (by positivity)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hLbd hε) hgf_bd (norm_nonneg _) (by positivity))
  obtain ⟨_, _, hgg⟩ := gaussGreen_ckHolder hΩ hcont hcd hdiv_bd
  have hvol_eq : (∫ y in Ω, (u ⟨x, hxcl⟩ * ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ +
      errFun u hxcl ε y)) =
      ∫ y in Ω, MeasureTheory.fderivDivergence (fun z ↦ rCut x ε z • gField x u z) y :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦ by
      rw [hvec y hy, gField, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        errFun]; ring
  rw [hvol_eq, hgg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_smul_left])

private lemma rCut_gf_intOn {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : Rn n) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ) Ω volume := by
  obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (cont_rCut_gf x hε).continuousOn
  refine IntegrableOn.of_bound hΩ.volume_lt_top
    ((cont_rCut_gf x hε).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) B ?_
  rw [ae_restrict_iff' hΩ.isOpen.measurableSet]; exact Eventually.of_forall fun _ hy ↦
    hB _ (subset_closure hy)

private lemma err_intOn {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) {x : Rn n}
    (hxcl : x ∈ closure Ω) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (errFun u hxcl ε) Ω volume := by
  have hcont : ContinuousOn (errFun u hxcl ε) (closure Ω) := fun y hy ↦ by
    by_cases hyb : y ∈ ball x ε
    · have hev : errFun u hxcl ε =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [isOpen_ball.mem_nhds hyb] with z hz
        simp [errFun, grad_rCut_lt hε (mem_ball.mp hz)]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hyx : y ≠ x := fun h ↦ hyb (h ▸ mem_ball_self hε)
      exact (((uExt_cont u y hy).sub continuousWithinAt_const).mul
        (cont_rCut_gf x hε).continuousAt.continuousWithinAt).sub
        ((laplaceFund_sub_contDiffAt x hyx).continuousAt.continuousWithinAt.mul
          ((cont_grad_rCut x hε).continuousAt.continuousWithinAt.inner
            (uGrad_cont u y hy)))
  obtain ⟨M_e, hMe⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hcont
  refine IntegrableOn.of_bound hΩ.volume_lt_top
    (hcont.aestronglyMeasurable isClosed_closure.measurableSet |>.mono_set subset_closure) M_e ?_
  rw [ae_restrict_iff' hΩ.isOpen.measurableSet]; exact Eventually.of_forall fun _ hy ↦
    hMe _ (subset_closure hy)

private lemma tend_err_split {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) {x : Rn n}
    (hxcl : x ∈ closure Ω) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ω, errFun u hxcl ε y) (𝓝[>] 0) (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨L, _, hLbd⟩ := exists_bd_grad_rCut (n := n)
  let V₁ : ℝ := volume.real (ball (0 : Rn n) 1)
  have hV₁ : 0 < V₁ := TauCeti.volume_real_unitBall_pos n
  let cₙ : ℝ := ((n : ℝ) * V₁)⁻¹; let d₀ : ℝ := ((2 - (n : ℝ)) * unitSphereArea n)⁻¹
  let C_e : ℝ := L * |cₙ| * (3 : ℝ) ^ n * V₁ + |d₀| * L * ‖u.gradHolder‖ * (3 : ℝ) ^ n * V₁ + 1
  have hC_e : 0 < C_e := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  obtain ⟨δu, _, hδu⟩ := Metric.continuousAt_iff.mp
    (u.toClosureC1Holder.valHolder.continuous.continuousAt (x := ⟨x, hxcl⟩)) (η / (2 * C_e))
    (by positivity)
  refine ⟨min (δu / 3) (η / (2 * C_e)), by positivity, fun ε hε_pos hε_lt ↦ ?_⟩
  rw [mem_Ioi] at hε_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
  rw [Real.dist_eq, sub_zero]
  have hε_u : 3 * ε < δu := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hε_η : ε < η / (2 * C_e) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  let f := errFun u hxcl ε
  have hsplit_int : ∫ y in Ω, f y = ∫ y in Ω ∩ ball x (3 * ε), f y := by
    rw [← integral_indicator hΩ.isOpen.measurableSet,
      ← integral_indicator (hΩ.isOpen.inter isOpen_ball).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball x (3 * ε)
    · by_cases hyΩ : y ∈ Ω <;> simp [hy, hyΩ]
    · have hgt : 2 * ε < ‖y - x‖ := by rw [mem_ball, dist_eq_norm, not_lt] at hy; linarith
      by_cases hyΩ : y ∈ Ω <;> simp [f, errFun, hyΩ, hy,
        grad_rCut_gt hε_pos hgt]
  have hf_bd : ∀ y ∈ Ω ∩ ball x (3 * ε), ‖f y‖ ≤ (η / (2 * C_e)) * (L * |cₙ| * ε ^ (-(n : ℝ))) +
      (|d₀| * L * ‖u.gradHolder‖) * ε ^ (1 - (n : ℝ)) := fun y ⟨hyΩ, hyb⟩ ↦ by
    by_cases hy_lt : ‖y - x‖ < ε
    · simp only [f, errFun, grad_rCut_lt hε_pos hy_lt,
        inner_zero_left, mul_zero, sub_zero, norm_zero]; positivity
    · have hge : ε ≤ ‖y - x‖ := not_lt.mp hy_lt
      have hu_diff : |u.toClosureC1Holder.extZero y - u ⟨x, hxcl⟩| ≤ η / (2 * C_e) := by
        rw [uExt_of_mem u (subset_closure hyΩ)]
        exact (hδu (by change dist y x < δu; exact (mem_ball.mp hyb).trans hε_u)).le
      have h1 : ‖(u.toClosureC1Holder.extZero y - u ⟨x, hxcl⟩) *
            ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ‖ ≤
          (η / (2 * C_e)) * (L * |cₙ| * ε ^ (-(n : ℝ))) := by
        rw [norm_mul, Real.norm_eq_abs]
        have hinn := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hLbd (x := x) (y := y) hε_pos)
          (norm_gradFund_le hn x hε_pos hge) (norm_nonneg _) (by positivity))
        exact mul_le_mul hu_diff (hinn.trans_eq (by rw [div_eq_mul_inv,
          ← show ε⁻¹ * ε ^ (1 - (n : ℝ)) = ε ^ (-(n : ℝ)) by
            rw [← Real.rpow_neg_one, rpow_add_eq hε_pos (c := -(n : ℝ)) (by ring)]]; ring))
          (norm_nonneg _) (by positivity)
      have h2 : ‖laplaceFundamentalSolution n (x - y) *
            ⟪gradient (rCut x ε) y, uGrad u y⟫_ℝ‖ ≤
          (|d₀| * L * ‖u.gradHolder‖) * ε ^ (1 - (n : ℝ)) := by
        rw [norm_mul, Real.norm_eq_abs]
        have hinn := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hLbd (x := x) (y := y) hε_pos)
          (norm_uGrad_le u (subset_closure hyΩ)) (norm_nonneg _) (by positivity))
        refine (mul_le_mul (abs_laplaceFund_le hn x hε_pos hge) hinn (abs_nonneg _)
          (by positivity)).trans_eq ?_
        rw [div_eq_mul_inv, ← show ε ^ (2 - (n : ℝ)) * ε⁻¹ = ε ^ (1 - (n : ℝ)) by
          rw [← Real.rpow_neg_one, rpow_add_eq hε_pos (c := 1 - (n : ℝ)) (by ring)]]; ring
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hvol_le : volume.real (Ω ∩ ball x (3 * ε)) ≤ (3 : ℝ) ^ n * V₁ * ε ^ (n : ℝ) := by
    refine (ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono inter_subset_right)).trans_eq ?_
    rw [← Measure.real_def, volume_real_ball_eq (by omega) x (by positivity : 0 ≤ 3 * ε), mul_pow,
      ← Real.rpow_natCast ε n]; dsimp only [V₁]; ring
  have hnorm_le := norm_setIntegral_le_of_norm_le_const
    ((measure_mono inter_subset_right).trans_lt (measure_ball_lt_top (μ := volume))) hf_bd
  rw [← hsplit_int] at hnorm_le
  have hp1 : ε ^ (-(n : ℝ)) * ε ^ (n : ℝ) = 1 :=
    (rpow_add_eq hε_pos (neg_add_cancel _)).trans (Real.rpow_zero _)
  have hp2 : ε ^ (1 - (n : ℝ)) * ε ^ (n : ℝ) = ε :=
    (rpow_add_eq hε_pos (by ring)).trans (Real.rpow_one _)
  have hnn1 : 0 ≤ L * |cₙ| * (3 : ℝ) ^ n * V₁ := by positivity
  have hnn2 : 0 ≤ |d₀| * L * ‖u.gradHolder‖ * (3 : ℝ) ^ n * V₁ := by positivity
  calc |∫ y in Ω, f y| = ‖∫ y in Ω, f y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ((η / (2 * C_e)) * (L * |cₙ| * ε ^ (-(n : ℝ))) +
          (|d₀| * L * ‖u.gradHolder‖) * ε ^ (1 - (n : ℝ))) * ((3 : ℝ) ^ n * V₁ * ε ^ (n : ℝ)) :=
        hnorm_le.trans (mul_le_mul_of_nonneg_left hvol_le (by positivity))
    _ = (η / (2 * C_e)) * (L * |cₙ| * (3 : ℝ) ^ n * V₁) +
          (|d₀| * L * ‖u.gradHolder‖ * (3 : ℝ) ^ n * V₁) * ε := by
        calc _ = (η / (2 * C_e)) * (L * |cₙ| * (3 : ℝ) ^ n * V₁) * (ε ^ (-(n : ℝ)) * ε ^ (n : ℝ))
              + (|d₀| * L * ‖u.gradHolder‖ * (3 : ℝ) ^ n * V₁) *
                (ε ^ (1 - (n : ℝ)) * ε ^ (n : ℝ)) := by ring
          _ = _ := by rw [hp1, hp2, mul_one]
    _ < (η / (2 * C_e)) * C_e + C_e * (η / (2 * C_e)) := add_lt_add
        (mul_lt_mul_of_pos_left (by dsimp only [C_e]; linarith) (by positivity))
        ((mul_le_mul_of_nonneg_right (by dsimp only [C_e]; linarith) hε_pos.le).trans_lt
          (mul_lt_mul_of_pos_left hε_η hC_e))
    _ = η := by field_simp; ring

private lemma green_int {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) {x : Rn n} (hx : x ∈ Ω) :
    glCombo hn hΩ u x = u ⟨x, subset_closure hx⟩ := by
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
  have hId : ∀ ε ∈ Ioo (0 : ℝ) (R₀ / 2), u ⟨x, subset_closure hx⟩ +
      ∫ y in Ω, errFun u (subset_closure hx) ε y = glCombo hn hΩ u x :=
    fun ε ⟨hε_pos, hε_lt⟩ ↦ by
      have hgg := gg_rCut_gf hn hΩ u (subset_closure hx) hε_pos
      have hbdry_eq : (∫ y, rCut x ε y * ⟪gField x u y, c1OutwardNormal
          (by omega : 0 < n) Ω y⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) = glCombo hn hΩ u x := by
        rw [← int_gField_eq hn hα₀ hα₁ hΩ u x]
        refine integral_congr_ae (ae_surf fun y hy ↦ ?_)
        have hyn : y ∉ ball x R₀ := fun hm ↦ (hΩ.isOpen.frontier_eq.symm ▸ hy).2 (hR₀_sub hm)
        rw [mem_ball, dist_eq_norm, not_lt] at hyn
        dsimp only; rw [rCut_one hε_pos (by linarith), one_mul]
      have hmain_eq : (∫ y in Ω, ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ) = 1 := by
        rw [show (∫ y in Ω, ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ) =
            ∫ y in ball x R₀, ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ by
          rw [← integral_indicator hΩ.isOpen.measurableSet, ← integral_indicator measurableSet_ball]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          by_cases hyb : y ∈ ball x R₀
          · simp [hyb, hR₀_sub hyb]
          · have hgt : 2 * ε < ‖y - x‖ := by rw [mem_ball, dist_eq_norm, not_lt] at hyb; linarith
            by_cases hyΩ : y ∈ Ω
            · rw [indicator_of_mem hyΩ, indicator_of_notMem hyb,
                grad_rCut_gt hε_pos hgt, inner_zero_left]
            · simp [hyb, hyΩ]]
        exact int_ball_rCut_gf hn x hε_pos (by linarith)
      rw [integral_add ((rCut_gf_intOn hΩ x hε_pos).const_mul _)
        (err_intOn hΩ u (subset_closure hx) hε_pos), integral_const_mul, hmain_eq,
        mul_one, hbdry_eq] at hgg; exact hgg
  have htend := (tendsto_const_nhds (x := u ⟨x, subset_closure hx⟩)).add
    (tend_err_split hn hΩ u (subset_closure hx))
  rw [add_zero] at htend
  exact (tendsto_nhds_unique (htend.congr' (by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hR₀_pos)), self_mem_nhdsWithin]
      with ε h1 h0; exact hId ε ⟨h0, h1⟩)) tendsto_const_nhds).symm

private lemma abs_prof_sub {n : ℕ} {α : ℝ≥0} (hα₀ : 0 < (α : ℝ)) {M : ℝ}
    (hM : 0 ≤ M) {g : Rn (n - 1) → ℝ} (h0 : g 0 = 0) (hcd : ContDiff ℝ 1 g)
    (hhol : ∀ a b : Rn (n - 1),
      ‖iteratedFDeriv ℝ 1 g a - iteratedFDeriv ℝ 1 g b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (y' : Rn (n - 1)) : |g y' - fderiv ℝ g 0 y'| ≤ M * ‖y'‖ ^ (1 + (α : ℝ)) := by
  let ψ : Rn (n - 1) → ℝ := fun z ↦ g z - g 0 - fderiv ℝ g 0 z
  have hψ_bd : ∀ z ∈ closedBall (0 : Rn (n - 1)) ‖y'‖, ‖fderiv ℝ ψ z‖ ≤ M * ‖y'‖ ^ (α : ℝ) :=
    fun z hz ↦ by
      have hfd : HasFDerivAt ψ (fderiv ℝ g z - fderiv ℝ g 0) z :=
        ((hcd.differentiable one_ne_zero z).hasFDerivAt.sub_const (g 0)).sub
          (fderiv ℝ g 0).hasFDerivAt
      rw [hfd.fderiv]
      have hit : ‖fderiv ℝ g z - fderiv ℝ g 0‖ ≤ M * ‖z - 0‖ ^ (α : ℝ) :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          rw [show ‖(fderiv ℝ g z - fderiv ℝ g 0) v‖ =
              ‖(iteratedFDeriv ℝ 1 g z - iteratedFDeriv ℝ 1 g 0) (fun _ : Fin 1 ↦ v)‖ by
            simp [iteratedFDeriv_one_apply]]
          exact (ContinuousMultilinearMap.le_opNorm _ _).trans
            (by simpa using mul_le_mul_of_nonneg_right (hhol z 0) (norm_nonneg v))
      exact hit.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (by simpa [mem_closedBall, dist_zero_right] using hz) α.coe_nonneg) hM)
  have hmvt := (convex_closedBall (0 : Rn (n - 1)) ‖y'‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((hcd.differentiable one_ne_zero z).sub_const (g 0)).sub
      (fderiv ℝ g 0).differentiableAt) hψ_bd (mem_closedBall_self (norm_nonneg y'))
    (mem_closedBall_zero_iff.mpr le_rfl)
  change ‖ψ y' - ψ 0‖ ≤ M * ‖y'‖ ^ (α : ℝ) * ‖y' - 0‖ at hmvt
  rw [show ψ 0 = 0 by simp [ψ], sub_zero, Real.norm_eq_abs, sub_zero,
    show ψ y' = g y' - fderiv ℝ g 0 y' by simp [ψ, h0]] at hmvt
  refine hmvt.trans_eq ?_; by_cases hy0 : ‖y'‖ = 0
  · simp [hy0, Real.zero_rpow hα₀.ne', Real.zero_rpow (by positivity : 1 + (α : ℝ) ≠ 0)]
  · rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)), Real.rpow_one]; ring

private lemma mp_shear {n : ℕ} (hn : 0 < n) (L : Rn (n - 1) →L[ℝ] ℝ) :
    MeasurePreserving (fun p : ℝ × Rn (n - 1) ↦
      (euclideanSplitEquiv hn).symm (WithLp.toLp 2 (p.1 + L p.2, p.2)))
      ((volume : Measure ℝ).prod (volume : Measure (Rn (n - 1)))) (volume : Measure (Rn n)) :=
  (euclideanSplitEquiv hn).symm.measurePreserving.comp ((WithLp.volume_preserving_toLp ℝ
    (Rn (n - 1))).comp (((Measure.measurePreserving_swap).comp
      (MeasurePreserving.skew_product (MeasurePreserving.id _) (measurable_snd.add
        (L.continuous.measurable.comp measurable_fst)) (Eventually.of_forall fun y ↦
          (measurePreserving_add_right volume (L y)).map_eq))).comp Measure.measurePreserving_swap))

private lemma wedge_bd {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {C : BoundaryGraphChart n}
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hhol : ∀ a b : Rn (n - 1),
      ‖iteratedFDeriv ℝ 1 C.profile a - iteratedFDeriv ℝ 1 C.profile b‖ ≤ M * ‖a - b‖ ^ (α : ℝ))
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → 3 * ε < r₀ →
      |(∫ y in Ω, ⟪gradient (rCut C.center ε) y, gradFund n C.center y⟫_ℝ) -
        (2 : ℝ)⁻¹| ≤ K * ε ^ (α : ℝ) := by
  have hn0 : 0 < n := by omega
  have hn2 : n ≠ 2 := by omega
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨L, _, hLbd⟩ := exists_bd_grad_rCut (n := n)
  let cₙ : ℝ := ((n : ℝ) * volume.real (ball (0 : Rn n) 1))⁻¹
  let V₁' : ℝ := volume.real (ball (0 : Rn (n - 1)) 1)
  have hV₁'_pos : 0 < V₁' := TauCeti.volume_real_unitBall_pos (n - 1)
  let K : ℝ := (L * |cₙ|) * (2 * M * (3 : ℝ) ^ ((n : ℝ) + (α : ℝ)) * V₁')
  refine ⟨K, by positivity, fun {ε} hε h3ε ↦ ?_⟩
  let eFrom : Rn n ≃ᵃⁱ[ℝ] Rn n :=
    C.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ C.center)
  have heFrom_eq : (eFrom : Rn n → Rn n) = C.fromCoord := funext fun z ↦ by
    simp [eFrom, BoundaryGraphChart.fromCoord_apply, vadd_eq_add, add_comm]
  have heFrom_pre : eFrom ⁻¹' Ω = C.toCoord '' Ω := by
    ext z; simp only [mem_preimage, C.mem_image_toCoord]; rw [← heFrom_eq]
  let A : Set (Rn n) := C.toCoord '' Ω
  have hA_open : IsOpen A := by
    dsimp only [A]; rw [← heFrom_pre]; exact hΩ.isOpen.preimage eFrom.continuous
  let φ : Rn n → ℝ := fun z ↦ ⟪gradient (rCut 0 ε) z, gradFund n 0 z⟫_ℝ
  have hpull : (∫ y in Ω, ⟪gradient (rCut C.center ε) y, gradFund n C.center y⟫_ℝ) =
      ∫ z in A, φ z := by
    dsimp only [A]; rw [← eFrom.measurePreserving.setIntegral_preimage_emb
      eFrom.toHomeomorph.measurableEmbedding _ Ω, heFrom_pre]
    refine setIntegral_congr_fun hA_open.measurableSet fun z _ ↦ ?_
    change ⟪gradient (rCut C.center ε) (eFrom z), gradFund n C.center (eFrom z)⟫_ℝ = _
    rw [heFrom_eq]; exact inner_rCut_gf_fromCoord hn2 C hε z
  let w : Rn n := @euclideanSplitJoin n (-gradient C.profile 0) 1
  have hw : w ≠ 0 := fun h ↦ by
    have hv := congrArg verticalCoord h
    have hv0 : verticalCoord (0 : Rn n) = 0 := by rw [verticalCoord_apply_of_pos hn0]; simp
    dsimp only [w] at hv; rw [verticalCoord_euclideanSplitJoin hn0, hv0] at hv; norm_num at hv
  let Hp : Set (Rn n) := {z | 0 < ⟪w, z⟫_ℝ}
  have hφ_int : Integrable φ := int_rCut_gf hε
  have hHp_open : IsOpen Hp := isOpen_lt continuous_const (innerSL ℝ w).continuous
  rw [hpull, ← int_half_rCut_gf hn hw hε,
    ← integral_indicator hA_open.measurableSet, ← integral_indicator hHp_open.measurableSet,
    ← integral_sub (hφ_int.integrableOn.integrable_indicator hA_open.measurableSet)
      (hφ_int.integrableOn.integrable_indicator hHp_open.measurableSet)]
  let δ : ℝ := M * (3 * ε) ^ (1 + (α : ℝ)); let L₀ : Rn (n - 1) →L[ℝ] ℝ := fderiv ℝ C.profile 0
  let W : Set (Rn n) :=
    {z | ‖tangentialCoord z‖ < 3 * ε ∧ |verticalCoord z - L₀ (tangentialCoord z)| ≤ δ}
  have htan_cont : Continuous (tangentialCoord : Rn n → Rn (n - 1)) :=
    ((WithLp.continuous_snd 2 ℝ _).comp (euclideanSplitEquiv hn0).continuous).congr
      (snd_euclideanSplitEquiv hn0)
  have hW_meas : MeasurableSet W := (isOpen_lt htan_cont.norm continuous_const).measurableSet.inter
    (isClosed_le ((continuous_verticalCoord n).sub
      (L₀.continuous.comp htan_cont)).abs continuous_const).measurableSet
  have hmatch_eq := (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1
  have hz_inn : ∀ z : Rn n, ⟪w, z⟫_ℝ = verticalCoord z - L₀ (tangentialCoord z) := fun z ↦ by
    have hw_sp : euclideanSplitEquiv hn0 w = WithLp.toLp 2 ((1 : ℝ), -gradient C.profile 0) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [w, fst_euclideanSplitEquiv,
        verticalCoord_euclideanSplitJoin hn0]) (by simp [w, snd_euclideanSplitEquiv,
          tangentialCoord_euclideanSplitJoin]))
    have hz_sp : euclideanSplitEquiv hn0 z = WithLp.toLp 2 (verticalCoord z, tangentialCoord z) :=
      WithLp.ofLp_injective 2
        (Prod.ext (by simp [fst_euclideanSplitEquiv]) (by simp [snd_euclideanSplitEquiv]))
    rw [← (euclideanSplitEquiv hn0).inner_map_map w z, hw_sp, hz_sp, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, inner_neg_left, inner_gradient_left]
    dsimp only [L₀]; ring
  have hsupp : ∀ z ∉ W, A.indicator φ z - Hp.indicator φ z = 0 := fun z hzW ↦ by
    by_cases hzb : z ∈ ball (0 : Rn n) (3 * ε)
    · have htan_lt : ‖tangentialCoord z‖ < 3 * ε :=
        (norm_tangentialCoord_le z).trans_lt (mem_ball_zero_iff.mp hzb)
      have hδ_lt : δ < |verticalCoord z - L₀ (tangentialCoord z)| :=
        not_le.mp fun hle ↦ hzW ⟨htan_lt, hle⟩
      have hprof_bd : |C.profile (tangentialCoord z) - L₀ (tangentialCoord z)| ≤ δ :=
        (abs_prof_sub hα₀ hM h0 hcd hhol _).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) htan_lt.le (by positivity)) hM)
      have hcyl : z ∈ boundaryCylinder n r₀ M := by
        rw [← C.toCoord_fromCoord z]; exact C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM (by
          rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
            C.rotation.symm.norm_map]; exact (mem_ball_zero_iff.mp hzb).trans h3ε)
      have hA_iff : z ∈ A ↔ C.profile (tangentialCoord z) < verticalCoord z := by
        have hm : z ∈ A ∩ boundaryCylinder n r₀ M ↔ z ∈ {y | y ∈ boundaryCylinder n r₀ M ∧
            C.profile (tangentialCoord y) < verticalCoord y} := by dsimp only [A]; rw [hmatch_eq]
        simp only [mem_inter_iff, mem_ofPred_eq, hcyl, true_and, and_true] at hm; exact hm
      have hHp_iff : z ∈ Hp ↔ L₀ (tangentialCoord z) < verticalCoord z := by
        change 0 < ⟪w, z⟫_ℝ ↔ _; rw [hz_inn, sub_pos]
      rcases lt_abs.mp hδ_lt with hpos | hneg
      · rw [indicator_of_mem (hA_iff.mpr (by linarith [(abs_le.mp hprof_bd).2])),
          indicator_of_mem (hHp_iff.mpr (by linarith [show 0 ≤ δ by dsimp only [δ]; positivity])),
          sub_self]
      · have h1 : z ∉ A := fun hm ↦ by linarith [hA_iff.mp hm, (abs_le.mp hprof_bd).1]
        have h2 : z ∉ Hp := fun hm ↦ by
          have := hHp_iff.mp hm; linarith [show 0 ≤ δ by dsimp only [δ]; positivity]
        simp [h1, h2]
    · rw [mem_ball_zero_iff, not_lt] at hzb
      simp [indicator_apply, show φ z = 0 by
        dsimp only [φ]; rw [grad_rCut_gt hε (by rw [sub_zero]; linarith),
          inner_zero_left]]
  have hW_bd : ∀ z ∈ W, ‖A.indicator φ z - Hp.indicator φ z‖ ≤ L * |cₙ| * ε ^ (-(n : ℝ)) :=
    fun z _ ↦ by
      refine (by by_cases hA : z ∈ A <;> by_cases hH : z ∈ Hp <;> simp [hA, hH] :
        ‖A.indicator φ z - Hp.indicator φ z‖ ≤ |φ z|).trans ?_
      by_cases hlt : ‖z - 0‖ < ε
      · dsimp only [φ]; rw [grad_rCut_lt hε hlt, inner_zero_left, abs_zero]
        positivity
      · have hinn := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hLbd (x := 0) (y := z) hε)
          (norm_gradFund_le hn 0 hε (not_lt.mp hlt)) (norm_nonneg _) (by positivity))
        exact hinn.trans_eq (by rw [div_eq_mul_inv, ← show ε⁻¹ * ε ^ (1 - (n : ℝ)) = ε ^ (-(n : ℝ))
          by rw [← Real.rpow_neg_one, rpow_add_eq hε (c := -(n : ℝ)) (by ring)]]; ring)
  let T : ℝ × Rn (n - 1) → Rn n := fun p ↦
    (euclideanSplitEquiv hn0).symm (WithLp.toLp 2 (p.1 + L₀ p.2, p.2))
  have hT_pre : T ⁻¹' W = Icc (-δ) δ ×ˢ ball (0 : Rn (n - 1)) (3 * ε) := by
    ext ⟨t, y'⟩
    have hsp := (euclideanSplitEquiv hn0).apply_symm_apply (WithLp.toLp 2 (t + L₀ y', y'))
    have hv : verticalCoord (T (t, y')) = t + L₀ y' := by
      rw [← fst_euclideanSplitEquiv hn0, hsp]; rfl
    have ht : tangentialCoord (T (t, y')) = y' := by rw [← snd_euclideanSplitEquiv hn0, hsp]; rfl
    simp only [mem_preimage, W, mem_ofPred_eq, hv, ht, add_sub_cancel_right, mem_prod, mem_Icc,
      mem_ball_zero_iff, abs_le]; tauto
  have hW_vol : volume W = ENNReal.ofReal (2 * δ) * volume (ball (0 : Rn (n - 1)) (3 * ε)) := by
    rw [← (mp_shear hn0 L₀).measure_preimage hW_meas.nullMeasurableSet,
      hT_pre, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, two_mul]
  have hW_real : volume.real W = 2 * δ * ((3 * ε) ^ (n - 1) * V₁') := by
    rw [Measure.real_def, hW_vol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by dsimp only [δ]; positivity), ← Measure.real_def,
      volume_real_ball_eq (by omega) (0 : Rn (n - 1)) (by positivity : 0 ≤ 3 * ε)]
  have hW_lt : volume W < ⊤ := by
    rw [hW_vol]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hnorm_le := norm_setIntegral_le_of_norm_le_const (μ := volume) hW_lt hW_bd
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp] at hnorm_le
  have hpow_tot : ε ^ (-(n : ℝ)) * ((3 * ε) ^ (1 + (α : ℝ)) * (3 * ε) ^ (n - 1)) =
      (3 : ℝ) ^ ((n : ℝ) + (α : ℝ)) * ε ^ (α : ℝ) := by
    rw [rpow_mul_nat_sub_one (by omega : 1 ≤ n) (by positivity),
      show 1 + (α : ℝ) + (n : ℝ) - 1 = (n : ℝ) + (α : ℝ) by ring,
      Real.mul_rpow (by positivity) hε.le, mul_left_comm, ← Real.rpow_add hε]
    congr 2; ring
  calc |∫ z, (A.indicator φ z - Hp.indicator φ z)| = ‖∫ z, (A.indicator φ z - Hp.indicator φ z)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ (L * |cₙ| * ε ^ (-(n : ℝ))) * volume.real W := hnorm_le
    _ = L * |cₙ| * (2 * M * (ε ^ (-(n : ℝ)) * ((3 * ε) ^ (1 + (α : ℝ)) *
          (3 * ε) ^ (n - 1))) * V₁') := by rw [hW_real]; dsimp only [δ]; ring
    _ = K * ε ^ (α : ℝ) := by rw [hpow_tot]; dsimp only [K]; ring

private lemma surf_pt_zero {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : Rn n) :
    euclideanSurfaceMeasure Ω {x} = 0 := by
  obtain ⟨C, _, hC⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hΩ
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  suffices h0 : (euclideanSurfaceMeasure Ω {x}).toReal = 0 from
    ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
  have htend : Tendsto (fun k : ℕ ↦ C * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (n - 1)) atTop (𝓝 0) := by
    have hpow := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (n - 1)
    rw [zero_pow (by omega : n - 1 ≠ 0)] at hpow; simpa only [mul_zero] using hpow.const_mul C
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun k ↦
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (singleton_subset_iff.mpr
      (mem_ball_self (one_div_pos.mpr (Nat.cast_add_one_pos k)))))).trans
        (hC x (one_div_nonneg.mpr (Nat.cast_add_one_pos k).le)))) ENNReal.toReal_nonneg

private lemma green_fr {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) {x : Rn n} (hx : x ∈ frontier Ω) :
    glCombo hn hΩ u x = (2 : ℝ)⁻¹ * u ⟨x, frontier_subset_closure hx⟩ := by
  obtain ⟨_, _, _, r₀, M, hck⟩ := isBoundedCkHolderDomain_iff.mp hΩ
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, _, hhol, hmatch⟩ := hcharts x hx
  obtain ⟨K, _, hK⟩ := wedge_bd hn hα₀ hΩ hr₀ hM.le h0 hcd
    (fun a b ↦ hhol hα₀ a b) hmatch
  let σ := euclideanSurfaceMeasure Ω
  have hmain_tend :
      Tendsto (fun ε : ℝ ↦ ∫ y in Ω, ⟪gradient (rCut x ε) y, gradFund n x y⟫_ℝ)
        (𝓝[>] 0) (𝓝 ((2 : ℝ)⁻¹)) := by
    have hK_tend : Tendsto (fun ε : ℝ ↦ K * ε ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun t : ℝ ↦ t ^ (α : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (α : ℝ))) :=
        ((continuousAt_id.rpow_const (Or.inr hα₀.le)).tendsto).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow hα₀.ne'] at hp; simpa only [mul_zero] using hp.const_mul K
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK_tend)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < r₀ / 3)),
      self_mem_nhdsWithin] with ε h1 h0
    rw [mem_Iio] at h1; rw [mem_Ioi] at h0; rw [Real.norm_eq_abs, ← hcent]
    exact hK h0 (by linarith)
  let g : Rn n → ℝ := fun y ↦
    ⟪gField x u y, c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω y⟫_ℝ
  have hg_int : Integrable g σ := ((int_dbl hn hα₀ hα₁ hΩ u x).sub
    (int_sgl hn hΩ u x)).congr (gField_inner_ae hn hΩ u x).symm
  have hbdry_tend : Tendsto (fun ε : ℝ ↦ ∫ y, rCut x ε y * g y ∂σ) (𝓝[>] 0)
      (𝓝 (glCombo hn hΩ u x)) := by
    rw [← int_gField_eq hn hα₀ hα₁ hΩ u x]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖) ?_ ?_ hg_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (rCut_cd x hε).continuous.aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable
    · filter_upwards with ε; filter_upwards with y; rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.abs_le_one _)
    · have hσx : ∀ᵐ y ∂σ, y ≠ x := by
        rw [ae_iff]; dsimp only [σ]; simpa using surf_pt_zero hn hΩ x
      filter_upwards [hσx] with y hyx
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < ‖y - x‖ / 2)),
        self_mem_nhdsWithin] with ε h1 h0
      rw [mem_Iio] at h1; rw [mem_Ioi] at h0; rw [rCut_one h0 (by linarith), one_mul]
  have hlhs_tend := ((tendsto_const_nhds (x := u ⟨x, frontier_subset_closure hx⟩)).mul hmain_tend
    ).add (tend_err_split hn hΩ u (frontier_subset_closure hx))
  rw [add_zero, mul_comm] at hlhs_tend
  exact tendsto_nhds_unique hbdry_tend (hlhs_tend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← gg_rCut_gf hn hΩ u (frontier_subset_closure hx) hε,
      integral_add ((rCut_gf_intOn hΩ x hε).const_mul _)
        (err_intOn hΩ u (frontier_subset_closure hx) hε), integral_const_mul]))

/-- **Green Representation Formula on `C^{1,α}` Domains** (Folland, *Introduction to Partial
Differential Equations*, 2nd ed., Princeton Univ. Press, 1995, Ch. 2–3; Gilbarg and Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Springer, 1983, Ch. 2): every
`u ∈ C^{1,α}_{harm}(\overline{Ω})` equals `w_Ω[u|_{∂Ω}] - v_Ω[ν_Ω · ∇u]` in `Ω`, `1/2 u` on `∂Ω`,
and `0` in `(closure Ω)ᶜ`. -/
theorem green_representation_ckHolder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HolderPotential.HarmonicClosureC1Holder α Ω) (x : EuclideanSpace ℝ (Fin n)) :
    let wv := HolderPotential.doubleLayerPotential
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (HolderPotential.extFrontierFun Ω fun z ↦
          HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) x -
      HolderPotential.singleLayerPotential Ω
        (HolderPotential.extFrontierFun Ω fun z ↦
          HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ u z) x
    (∀ hx : x ∈ Ω, wv = u ⟨x, subset_closure hx⟩) ∧
    (∀ hx : x ∈ frontier Ω, wv = (2 : ℝ)⁻¹ * u ⟨x, frontier_subset_closure hx⟩) ∧
    (x ∈ (closure Ω)ᶜ → wv = 0) :=
  ⟨fun hx ↦ green_int hn hα₀ hα₁ hΩ u hx,
   fun hx ↦ green_fr hn hα₀ hα₁ hΩ u hx,
   fun hx ↦ green_ext hn hα₀ hα₁ hΩ u hx⟩

end GreenRepresentationTheorem

section Witness

/- Non-degenerate witness on `B(0, 1) ⊆ ℝ³`: `uIn(x) = x₀` is nonzero and satisfies
`green_representation_ckHolder` on `B(0, 1)`. -/
example {α : ℝ≥0} (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    ∃ (hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B)
      (uIn : HolderPotential.HarmonicClosureC1Holder α B),
      uIn ≠ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        let wv := HolderPotential.doubleLayerPotential (by omega : 0 < 3) B
            (HolderPotential.extFrontierFun B fun z ↦
              HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hB uIn z) x -
          HolderPotential.singleLayerPotential B
            (HolderPotential.extFrontierFun B fun z ↦
              HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hB uIn z) x
        (∀ hx : x ∈ B, wv = uIn ⟨x, subset_closure hx⟩) ∧
        (∀ hx : x ∈ frontier B, wv = (2 : ℝ)⁻¹ * uIn ⟨x, frontier_subset_closure hx⟩) ∧
        (x ∈ (closure B)ᶜ → wv = 0) := by
  intro B
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁.le one_pos 0
  let L : Rn 3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  obtain ⟨uIn, huIn⟩ :=
    HarmonicClosureC1Holder.exists_nontrivial_harmonicClosureC1Holder_ball hα₁.le L
  have huIn_ne : uIn ≠ 0 := fun h0 ↦ by
    let p : Rn 3 := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hp : p ∈ closure B :=
      subset_closure (by rw [mem_ball_zero_iff, PiLp.norm_single]; norm_num)
    have hv := huIn ⟨p, hp⟩
    rw [h0, HarmonicClosureC1Holder.zero_apply] at hv
    linarith [hv, show L p = 1 / 2 by simp [L, p]]
  exact ⟨hB, uIn, huIn_ne, fun x ↦ green_representation_ckHolder (by omega) hα₀ hα₁ hB uIn x⟩

end Witness

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end

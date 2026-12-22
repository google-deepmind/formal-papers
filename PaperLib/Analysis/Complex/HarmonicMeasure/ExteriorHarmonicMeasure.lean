/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HarmonicMeasure.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.PDE.Perron.Barrier

import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.PlanarHarmonic
import PaperLib.Analysis.Harmonic.KelvinTransform
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.Harnack.Convergence
import TauCeti.Analysis.PDE.Perron.Regular
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Exterior Dirichlet Problem and Harmonic Measure at Infinity in the Plane

For a compact set $K \subseteq \mathbb{C}$, this module develops barrier-based boundary regularity
for the exterior Dirichlet problem on $K^c$, existence and uniqueness of bounded exterior harmonic
extensions via monotone Perron exhaustion and Kelvin inversion at infinity, harmonic measure
$\omega_K^\infty$ at infinity via the Riesz--Markov--Kakutani theorem, a Wiener-type criterion
showing every $s$-Ahlfors regular compact set ($s > 0$) is Dirichlet-regular, and the equilibrium
measure identification theorem. All results are proved under standard Lean axioms.

## References

* Yingying Cai, Cole Jeznach, Xavier Tolsa, *Failure of dimension drop for harmonic measure on
  Ahlfors regular flat boundaries*, arXiv:2610.15805 (2026) (source licensed under CC BY 4.0).
-/

public section

open EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal Laplacian NNReal RealInnerProductSpace Topology

namespace Complex

/-! ### 1. Regular Boundary Points and Dirichlet-Regular Compacts -/

/-- A point `ξ : ℂ` is a *regular boundary point* of `K ⊆ ℂ` (for the exterior Dirichlet problem
on `Kᶜ`) if `Kᶜ` admits a Perron barrier at `ξ`. -/
def IsRegularBoundaryPoint (K : Set ℂ) (ξ : ℂ) : Prop := ∃ w : ℂ → ℝ, TauCeti.IsBarrier Kᶜ ξ w

/-- Definitional unfolding of `Complex.IsRegularBoundaryPoint`. -/
theorem isRegularBoundaryPoint_def (K : Set ℂ) (ξ : ℂ) :
    IsRegularBoundaryPoint K ξ = (∃ w : ℂ → ℝ, TauCeti.IsBarrier Kᶜ ξ w) := by rfl

/-- Characterization of `Complex.IsRegularBoundaryPoint` by existence of a barrier on `Kᶜ`. -/
@[simp, grind =] theorem isRegularBoundaryPoint_iff {K : Set ℂ} {ξ : ℂ} :
    IsRegularBoundaryPoint K ξ ↔ ∃ w : ℂ → ℝ, TauCeti.IsBarrier Kᶜ ξ w := Iff.rfl

/-- A set `K ⊆ ℂ` is a *Dirichlet-regular compact* if `K` is compact and every boundary point
`ξ ∈ frontier Kᶜ` is a regular boundary point of `K`. -/
def IsDirichletRegularCompact (K : Set ℂ) : Prop :=
  IsCompact K ∧ ∀ ξ ∈ frontier Kᶜ, IsRegularBoundaryPoint K ξ

/-- Definitional unfolding of `Complex.IsDirichletRegularCompact`. -/
theorem isDirichletRegularCompact_def (K : Set ℂ) :
    IsDirichletRegularCompact K =
      (IsCompact K ∧ ∀ ξ ∈ frontier Kᶜ, IsRegularBoundaryPoint K ξ) := by rfl

/-- Characterization of `Complex.IsDirichletRegularCompact`. -/
@[grind =] theorem isDirichletRegularCompact_iff {K : Set ℂ} :
    IsDirichletRegularCompact K ↔
      IsCompact K ∧ ∀ ξ ∈ frontier Kᶜ, IsRegularBoundaryPoint K ξ := Iff.rfl

/-- A Dirichlet-regular compact set is compact. -/
theorem IsDirichletRegularCompact.isCompact {K : Set ℂ} (h : IsDirichletRegularCompact K) :
    IsCompact K := h.1

/-- Every point of `frontier Kᶜ` for a Dirichlet-regular compact `K` is regular. -/
theorem IsDirichletRegularCompact.isRegularBoundaryPoint {K : Set ℂ}
    (h : IsDirichletRegularCompact K) {ξ : ℂ} (hξ : ξ ∈ frontier Kᶜ) :
    IsRegularBoundaryPoint K ξ := h.2 ξ hξ

/-! ### 2. Exterior Sphere Barriers, Kelvin Extension at Infinity, and Uniqueness -/

private lemma harmonicAt_congr {u v : ℂ → ℝ} {z : ℂ} (hv : HarmonicAt v z) (h : u =ᶠ[𝓝 z] v) :
    HarmonicAt u z := ⟨hv.1.congr_of_eventuallyEq h, (laplacian_congr_nhds h).trans hv.2⟩

private lemma norm_inv01 (w : ℂ) : ‖inversion (0 : ℂ) 1 w‖ = ‖w‖⁻¹ := by
  rw [← dist_zero_right (inversion (0 : ℂ) 1 w), dist_inversion_center, dist_zero_right]; simp

private lemma mem_closure_inter_ball {Ω : Set ℂ} {c x : ℂ} {r : ℝ} (h1 : x ∈ closure Ω)
    (h2 : x ∈ ball c r) : x ∈ closure (Ω ∩ ball c r) := by
  simpa only [inter_comm] using isOpen_ball.inter_closure ⟨h2, h1⟩

private lemma exterior_subset_compl {K : Set ℂ} {R : ℝ} (h : K ⊆ ball (0 : ℂ) R) :
    {z : ℂ | R < ‖z‖} ⊆ Kᶜ := fun _ hz hK ↦ not_lt.mpr (mem_ball_zero_iff.mp (h hK)).le hz

private lemma frontier_compl_subset {K : Set ℂ} (hK : IsCompact K) : frontier Kᶜ ⊆ K :=
  fun _ h ↦ hK.isClosed.frontier_subset (frontier_compl K ▸ h)

private lemma eventually_norm_ge_of_cocompact {p : ℂ → Prop} (h : ∀ᶠ z in cocompact ℂ, p z) :
    ∃ R : ℝ, ∀ ⦃z : ℂ⦄, R ≤ ‖z‖ → p z :=
  let ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp (cobounded_eq_cocompact (α := ℂ) ▸ h)
  ⟨R, fun _ hz ↦ hR hz⟩

private lemma isBounded_image_frontier {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω) {g : ℂ → ℝ}
    (hg : Continuous g) : Bornology.IsBounded (g '' frontier Ω) :=
  ((hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).image_of_continuousOn hg.continuousOn).isBounded

private lemma le_of_harmonicOnNhd_compl_inter_ball {K : Set ℂ} (hK : IsCompact K) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u Kᶜ) (huc : ContinuousOn u (closure Kᶜ)) (a R : ℝ) (hR : 0 < R)
    (hfr : ∀ y ∈ frontier Kᶜ, a ≤ u y) (hsph : ∀ y : ℂ, ‖y‖ = R → a ≤ u y)
    {z : ℂ} (hz : z ∈ Kᶜ) (hzR : ‖z‖ < R) : a ≤ u z := by
  simpa using (hu.neg.mono inter_subset_left).subharmonicOn.le_of_le_frontier
    (hK.isClosed.isOpen_compl.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)
    (huc.neg.mono (closure_mono inter_subset_left)) (harmonicOnNhd_const (-a)) continuousOn_const
    (fun y hy ↦ (frontier_inter_subset _ _ hy).elim (fun ⟨hyK, _⟩ ↦ by simpa using hfr y hyK)
      fun ⟨_, hyB⟩ ↦ by
        simpa using hsph y (mem_sphere_zero_iff_norm.mp ((frontier_ball (0 : ℂ) hR.ne') ▸ hyB)))
    z (subset_closure ⟨hz, mem_ball_zero_iff.mpr hzR⟩)

private lemma ite_max_subharmonic_continuous {Ω : Set ℂ} {c : ℂ} {r₁ r₂ : ℝ} {f₁ f₂ : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hr : r₁ < r₂) (h1s : TauCeti.SubharmonicOn f₁ Ω)
    (h1c : ContinuousOn f₁ (closure Ω)) (h2s : TauCeti.SubharmonicOn f₂ (Ω ∩ ball c r₂))
    (h2c : ContinuousOn f₂ (closure (Ω ∩ ball c r₂)))
    (hdom : ∀ x ∈ closure Ω, x ∈ ball c r₂ → x ∉ closedBall c r₁ → f₂ x ≤ f₁ x) :
    let F : ℂ → ℝ := fun x ↦
      let _ := Classical.propDecidable (x ∈ ball c r₂)
      if x ∈ ball c r₂ then max (f₁ x) (f₂ x) else f₁ x
    TauCeti.SubharmonicOn F Ω ∧ ContinuousOn F (closure Ω) := by
  classical
  intro F; have hnear : EqOn F (fun x ↦ max (f₁ x) (f₂ x)) (ball c r₂) :=
    fun _ h ↦ ite_eq_left_iff.mpr (absurd h)
  have hfar : EqOn F f₁ (closure Ω ∩ (closedBall c r₁)ᶜ) := fun x hx ↦
    (em (x ∈ ball c r₂)).elim (fun h ↦ (hnear h).trans (max_eq_left (hdom x hx.1 h hx.2)))
      fun h ↦ ite_eq_right_iff.mpr (absurd · h)
  have hcov : ∀ x : ℂ, x ∈ ball c r₂ ∨ x ∈ (closedBall c r₁)ᶜ := fun x ↦
    (em _).imp_right fun hx h ↦ hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt hr))
  refine ⟨TauCeti.subharmonicOn_of_locally_subharmonicOn fun x _ ↦ (hcov x).elim
    (fun hx ↦ ⟨ball c r₂, isOpen_ball, hx, (((h1s.mono inter_subset_left).sup h2s
      (hΩ.inter isOpen_ball)).congr (hΩ.inter isOpen_ball)) fun _ hy ↦ hnear hy.2⟩)
    (fun hx ↦ ⟨_, isClosed_closedBall.isOpen_compl, hx, (h1s.mono inter_subset_left).congr
      (hΩ.inter isClosed_closedBall.isOpen_compl) fun _ hy ↦ hfar ⟨subset_closure hy.1, hy.2⟩⟩),
    continuousOn_of_locally_continuousOn fun x _ ↦ (hcov x).elim
      (fun hx ↦ ⟨ball c r₂, isOpen_ball, hx, ((h1c.mono inter_subset_left).sup
        (h2c.mono fun _ hy ↦ mem_closure_inter_ball hy.1 hy.2)).congr fun _ hy ↦ hnear hy.2⟩)
      (fun hx ↦ ⟨_, isClosed_closedBall.isOpen_compl, hx,
        (h1c.mono inter_subset_left).congr hfar⟩)⟩

private lemma exists_isBarrier_of_subset_closedBall {Ω : Set ℂ} {c ξ : ℂ} {R : ℝ} (hR : 0 < R)
    (hΩ : closure Ω ⊆ closedBall c R) (hξ : ξ ∈ sphere c R) :
    ∃ w : ℂ → ℝ, TauCeti.IsBarrier Ω ξ w := by
  let y : ℂ := 2 * ξ - c; have hξc : ‖ξ - c‖ = R := by simpa [dist_eq_norm] using mem_sphere.mp hξ
  refine ⟨_, TauCeti.isBarrier_log_norm_sub (y := y) finrank_real_complex (fun h ↦ by
      have : ξ - c = 0 := by change ξ = 2 * ξ - c at h; linear_combination -h
      rw [this, norm_zero] at hξc; linarith) fun x hx hxξ ↦ ?_⟩
  set a : ℂ := x - c; set b : ℂ := ξ - c; rw [dist_eq_norm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [show ξ - y = -b by dsimp [y, b]; ring, show x - y = a - (2 : ℝ) • b by dsimp [y, a, b]; ring,
    norm_neg, norm_sub_sq_real a ((2 : ℝ) • b), norm_smul, Real.norm_ofNat, inner_smul_right]
  have := norm_sub_sq_real a b; have : 0 < ‖a - b‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxξ (sub_left_inj.mp h)))
  have : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := hξc.symm ▸ sq_le_sq' (by linarith [norm_nonneg a])
    (by simpa [a, dist_eq_norm] using mem_closedBall.mp (hΩ hx))
  nlinarith

private lemma exists_isBarrier_eq_const_outside_ball {Ω : Set ℂ} {ξ : ℂ} (hΩ : IsOpen Ω)
    (hw : ∃ w : ℂ → ℝ, TauCeti.IsBarrier Ω ξ w) :
    ∃ W : ℂ → ℝ, ∃ m > 0, TauCeti.IsBarrier Ω ξ W ∧ ∀ z : ℂ, 1 ≤ dist z ξ → W z = m := by
  classical
  obtain ⟨w, hw⟩ := hw; have hw' := hw.mono (Ω' := Ω ∩ ball ξ 1) inter_subset_left
  obtain ⟨m, hm, hmw⟩ := ((isCompact_closedBall ξ 1).of_isClosed_subset
    (isClosed_closure.sdiff (isOpen_ball (x := ξ) (ε := (1 / 2 : ℝ))))
    (sdiff_subset.trans (closure_minimal
      (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall))).exists_forall_le'
    (hw'.continuousOn.mono sdiff_subset) fun x hx ↦
      hw'.pos x hx.1 fun h ↦ hx.2 (h ▸ mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have ⟨hFs, hFc⟩ := ite_max_subharmonic_continuous hΩ (by norm_num : (1 / 2 : ℝ) < 1)
    (harmonicOnNhd_const (-m)).subharmonicOn continuousOn_const hw'.subharmonicOn_neg
    hw'.continuousOn.neg fun x hx hx1 hx2 ↦ neg_le_neg
      (hmw x ⟨mem_closure_inter_ball hx hx1, fun h ↦ hx2 (ball_subset_closedBall h)⟩)
  let F : ℂ → ℝ := fun x ↦ if x ∈ ball ξ 1 then max (-m) (-w x) else -m
  refine ⟨-F, m, hm, ⟨by simpa [F] using hFs, hFc.neg, by simp [F, hw'.apply_self, hm.le],
    fun x hx hxξ ↦ by
      simp only [Pi.neg_apply, F]; split_ifs with hx1
      · exact neg_pos.mpr (max_lt_iff.mpr ⟨neg_lt_zero.mpr hm,
          neg_lt_zero.mpr (hw'.pos x (mem_closure_inter_ball hx hx1) hxξ)⟩)
      · simpa using hm⟩, fun z hz ↦ by simp [F, show ¬dist z ξ < 1 from not_lt.mpr hz]⟩

private lemma kelvinTransform_complex_of_ne_zero (u : ℂ → ℝ) {w : ℂ} (hw : w ≠ 0) :
    kelvinTransform u w = u (inversion (0 : ℂ) 1 w) := by
  rw [kelvinTransform_of_ne_zero u hw, finrank_real_complex]; norm_num

private lemma kelvinTransform_harmonic_extension {u : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u {z : ℂ | R < ‖z‖}) (hb : ∃ B : ℝ, ∀ z : ℂ, R < ‖z‖ → |u z| ≤ B) :
    ∃ v : ℂ → ℝ, HarmonicOnNhd v (ball (0 : ℂ) R⁻¹) ∧
      EqOn v (kelvinTransform u) (ball (0 : ℂ) R⁻¹ \ {0}) ∧
      (∀ z : ℂ, R < ‖z‖ → u z = v (inversion (0 : ℂ) 1 z)) ∧
      Tendsto u (cocompact ℂ) (𝓝 (v 0)) ∧ ∃ C > 0, ∃ R₁ ≥ R, ∀ z : ℂ, R₁ ≤ ‖z‖ →
        |u z - v 0| ≤ C / ‖z‖ ∧ ‖fderiv ℝ u z‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨v, hv_harm, hv_eq⟩ := Uniformization.harmonicOnNhd_removable_singularity
    (inv_pos.mpr hR) ((harmonicOnNhd_exterior_iff_kelvinTransform_punctured_ball hR).mp hu)
    ⟨B, fun w hw ↦ kelvinTransform_complex_of_ne_zero u hw.2 ▸ hB _ (by
      rw [norm_inv01]; simpa using inv_strictAnti₀ (norm_pos_iff.mpr hw.2)
        (mem_ball_zero_iff.mp hw.1))⟩
  have hu_eq_v : ∀ z : ℂ, R < ‖z‖ → u z = v (inversion (0 : ℂ) 1 z) := fun z h ↦ by
    have hw0 := norm_pos_iff.mp (norm_inv01 z ▸ inv_pos.mpr (hR.trans h))
    rw [hv_eq ⟨by rw [mem_ball_zero_iff, norm_inv01]; exact inv_strictAnti₀ hR h, hw0⟩,
      kelvinTransform_complex_of_ne_zero u hw0, inversion_inversion (0 : ℂ) one_ne_zero z]
  have hv0 := hv_harm 0 (mem_ball_self (inv_pos.mpr hR))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR)))
    ((hv0.1.fderiv_right (m := 1) (by norm_num)).continuousAt.eventually
      (Metric.ball_mem_nhds _ one_pos)))
  let r₀ : ℝ := r / 2; let M : ℝ := ‖fderiv ℝ v 0‖ + 1
  have hr₀_sub := closedBall_subset_ball (x := (0 : ℂ)) (half_lt_self hr_pos)
  have hM_bd : ∀ w ∈ closedBall (0 : ℂ) r₀, ‖fderiv ℝ v w‖ ≤ M := fun w hw ↦ by
    have : ‖fderiv ℝ v w - fderiv ℝ v 0‖ < 1 := by
      simpa only [mem_ofPred_eq, dist_eq_norm] using (hr_sub (hr₀_sub hw)).2
    linarith [norm_sub_norm_le (fderiv ℝ v w) (fderiv ℝ v 0)]
  have hv_diff : ∀ w ∈ closedBall (0 : ℂ) r₀, DifferentiableAt ℝ v w := fun w hw ↦
    (hv_harm w (hr_sub (hr₀_sub hw)).1).1.differentiableAt (by norm_num)
  refine ⟨v, hv_harm, hv_eq, hu_eq_v,
    (hv0.1.continuousAt.tendsto.comp (tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_def, norm_inv01] using
        tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop))).congr'
      ((tendsto_norm_cocompact_atTop.eventually_gt_atTop R).mono fun z hz ↦ (hu_eq_v z hz).symm),
    M + 1, by dsimp [M]; positivity,
    max (2 * R) r₀⁻¹, (by linarith : R ≤ 2 * R).trans (le_max_left _ _), fun z hz ↦ ?_⟩
  have hz_gt : R < ‖z‖ := by linarith [(le_max_left (2 * R) r₀⁻¹).trans hz]
  have hz_pos : 0 < ‖z‖ := hR.trans hz_gt
  have hw_mem : inversion (0 : ℂ) 1 z ∈ closedBall (0 : ℂ) r₀ := by
    rw [mem_closedBall_zero_iff, norm_inv01]
    exact (inv_le_comm₀ (half_pos hr_pos) hz_pos).mp ((le_max_right _ _).trans hz)
  have hev : u =ᶠ[𝓝 z] v ∘ inversion (0 : ℂ) 1 :=
    Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt) hu_eq_v
  have hι := hasFDerivAt_inversion (c := (0 : ℂ)) (R := 1) (norm_pos_iff.mp hz_pos)
  refine ⟨by
    rw [hu_eq_v z hz_gt, ← Real.norm_eq_abs, div_eq_mul_inv]
    have hmv := (convex_closedBall (0 : ℂ) r₀).norm_image_sub_le_of_norm_fderiv_le
      hv_diff hM_bd (mem_closedBall_self (half_pos hr_pos).le) hw_mem
    rw [sub_zero, norm_inv01] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hz_pos.le)), by
    rw [hev.fderiv_eq, fderiv_comp z (hv_diff _ hw_mem) hι.differentiableAt, hι.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hM_bd _ hw_mem) (d := (1 / ‖z‖) ^ 2) (by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity)
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp))
        (norm_nonneg _) (by dsimp [M]; positivity)).trans (by
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))⟩

private lemma nonneg_of_harmonicOnNhd_compl_of_nonneg_frontier {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) {u : ℂ → ℝ} (hu : HarmonicOnNhd u Kᶜ)
    (huc : ContinuousOn u (closure Kᶜ)) (hb : Bornology.IsBounded (u '' Kᶜ))
    (hfr : ∀ z ∈ frontier Kᶜ, 0 ≤ u z) :
    ∃ c : ℝ, Tendsto u (cocompact ℂ) (𝓝 c) ∧ (∀ z ∈ closure Kᶜ, 0 ≤ u z) ∧ 0 ≤ c := by
  obtain ⟨R, hR_pos, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  have hsub_ext := exterior_subset_compl hKR; obtain ⟨B, hB⟩ := hb.exists_norm_le
  obtain ⟨v_inf, hv_harm, hv_eq, hu_eq_v, hu_lim, -⟩ := kelvinTransform_harmonic_extension hR_pos
    (hu.mono hsub_ext) ⟨B, fun z hz ↦ by
      simpa [Real.norm_eq_abs] using hB (u z) (mem_image_of_mem u (hsub_ext hz))⟩
  set c : ℝ := v_inf 0; have hge_min : ∀ z ∈ Kᶜ, min 0 c ≤ u z := fun z₀ hz₀ ↦ by
    by_contra hlt; push Not at hlt; let ε : ℝ := (min 0 c - u z₀) / 2
    obtain ⟨R', hR'⟩ := eventually_norm_ge_of_cocompact
      (Metric.tendsto_nhds.mp hu_lim ε (half_pos (sub_pos.mpr hlt)))
    have := le_of_harmonicOnNhd_compl_inter_ball hK hu huc (min 0 c - ε)
      (max (max R (‖z₀‖ + 1)) R')
      ((by positivity : 0 < ‖z₀‖ + 1).trans_le ((le_max_right _ _).trans (le_max_left _ _)))
      (fun y hy ↦ by dsimp [ε]; linarith [hfr y hy, min_le_left 0 c])
      (fun y hyR₂ ↦ by
        have h : |u y - c| < ε := by simpa [Real.dist_eq] using hR' (hyR₂.symm ▸ le_max_right _ _)
        linarith [(abs_lt.mp h).1, min_le_right 0 c])
      hz₀ (by linarith [(le_max_right R (‖z₀‖ + 1)).trans (le_max_left _ R')])
    dsimp [ε] at this; linarith
  have hc_nonneg : 0 ≤ c := by
    by_contra hcn; push Not at hcn
    have hge_c : ∀ z ∈ Kᶜ, c ≤ u z := fun z hz ↦ min_eq_right hcn.le ▸ hge_min z hz
    have hv_const := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn_of_isOpen isOpen_ball
      (mem_ball_self (inv_pos.mpr hR_pos)) (convex_ball (0 : ℂ) R⁻¹).isPreconnected hv_harm
      fun w hw ↦ (eq_or_ne w 0).elim (fun h ↦ h ▸ le_rfl) fun hw0 ↦ by
        change c ≤ v_inf w; rw [hv_eq ⟨hw, hw0⟩, kelvinTransform_complex_of_ne_zero u hw0]
        exact hge_c _ (hsub_ext (by
          change R < ‖inversion (0 : ℂ) 1 w‖; rw [norm_inv01]
          simpa using inv_strictAnti₀ (norm_pos_iff.mpr hw0) (mem_ball_zero_iff.mp hw)))
    let z₁ : ℂ := ((R + 1 : ℝ) : ℂ); have hz₁_norm : R < ‖z₁‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have huz₁ : u z₁ = c := (hu_eq_v z₁ hz₁_norm).trans (hv_const (by
      rw [mem_ball_zero_iff, norm_inv01]; exact inv_strictAnti₀ hR_pos hz₁_norm))
    let Uinf := connectedComponentIn Kᶜ z₁; have hU_sub := connectedComponentIn_subset Kᶜ z₁
    have hU_open := hK.isClosed.isOpen_compl.connectedComponentIn (x := z₁)
    have hU_const : EqOn u (Function.const ℂ c) Uinf := by
      simpa [huz₁] using TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn_of_isOpen hU_open
        (mem_connectedComponentIn (hsub_ext hz₁_norm)) isPreconnected_connectedComponentIn
        (hu.mono hU_sub) (fun z hz ↦ by change u z₁ ≤ u z; rw [huz₁]; exact hge_c z (hU_sub hz))
    obtain ⟨ξ, hξ⟩ : (frontier Uinf).Nonempty := by
      by_contra hfr_empty; rw [not_nonempty_iff_eq_empty] at hfr_empty
      rcases isClopen_iff.mp ⟨frontier_subset_iff_isClosed.mp (hfr_empty ▸ empty_subset _),
          hU_open⟩ with hemp | huniv
      · exact notMem_empty z₁ (hemp ▸ mem_connectedComponentIn (hsub_ext hz₁_norm))
      · obtain ⟨x₀, hx₀⟩ := hKne; exact (hU_sub (huniv.symm ▸ mem_univ x₀)) hx₀
    have hξ_not_Kc : ξ ∉ Kᶜ := fun hξKc ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl ξ hξKc
      obtain ⟨w, hwU, hdw⟩ := Metric.mem_closure_iff.mp hξ.1 δ hδ
      have hξ_in := (convex_ball ξ δ).isPreconnected.subset_connectedComponentIn
        (by rwa [mem_ball, dist_comm]) hball (mem_ball_self hδ)
      exact (hU_open.frontier_eq ▸ hξ).2 (connectedComponentIn_eq hwU ▸ hξ_in)
    have : (𝓝[Uinf] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hξ.1
    have : u ξ = c := tendsto_nhds_unique ((huc ξ (closure_mono hU_sub hξ.1)).tendsto.mono_left
      (nhdsWithin_mono ξ (hU_sub.trans subset_closure)))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h ↦ (hU_const h).symm))
    linarith [hfr ξ (hK.isClosed.isOpen_compl.frontier_eq.symm ▸
      ⟨closure_mono hU_sub hξ.1, hξ_not_Kc⟩)]
  exact ⟨c, hu_lim, fun z hz ↦ (em (z ∈ Kᶜ)).elim (fun h ↦ min_eq_left hc_nonneg ▸ hge_min z h)
    fun h ↦ hfr z (hK.isClosed.isOpen_compl.frontier_eq.symm ▸ ⟨hz, h⟩), hc_nonneg⟩

private lemma isBounded_linear_image {K : Set ℂ} {v₁ v₂ : ℂ → ℝ} (a b : ℝ)
    (hb₁ : Bornology.IsBounded (v₁ '' K)) (hb₂ : Bornology.IsBounded (v₂ '' K)) :
    Bornology.IsBounded ((fun z ↦ a * v₁ z + b * v₂ z) '' K) := by
  obtain ⟨M₁, hM₁⟩ := hb₁.exists_norm_le; obtain ⟨M₂, hM₂⟩ := hb₂.exists_norm_le
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨|a| * M₁ + |b| * M₂, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; rw [mem_closedBall_zero_iff]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, Real.norm_eq_abs]
  · exact mul_le_mul_of_nonneg_left (hM₁ _ (mem_image_of_mem _ hz)) (abs_nonneg a)
  · exact mul_le_mul_of_nonneg_left (hM₂ _ (mem_image_of_mem _ hz)) (abs_nonneg b)

/-- **Uniqueness for the bounded exterior Dirichlet problem**: two bounded functions harmonic on
`Kᶜ` and continuous on `closure Kᶜ` (with `K ⊆ ℂ` compact and nonempty) that agree on
`frontier Kᶜ` coincide on all of `closure Kᶜ`. -/
theorem unique_bounded_exteriorDirichlet {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {u₁ u₂ : ℂ → ℝ} (hu₁ : HarmonicOnNhd u₁ Kᶜ) (hu₂ : HarmonicOnNhd u₂ Kᶜ)
    (hc₁ : ContinuousOn u₁ (closure Kᶜ)) (hc₂ : ContinuousOn u₂ (closure Kᶜ))
    (hb₁ : Bornology.IsBounded (u₁ '' Kᶜ)) (hb₂ : Bornology.IsBounded (u₂ '' Kᶜ))
    (heq : EqOn u₁ u₂ (frontier Kᶜ)) : EqOn u₁ u₂ (closure Kᶜ) := fun z hz ↦ by
  have hsub : ∀ {v₁ v₂ : ℂ → ℝ}, Bornology.IsBounded (v₁ '' Kᶜ) → Bornology.IsBounded (v₂ '' Kᶜ) →
      Bornology.IsBounded ((v₁ - v₂) '' Kᶜ) := fun h1 h2 ↦ by
    simpa [sub_eq_add_neg, Pi.sub_def] using isBounded_linear_image 1 (-1) h1 h2
  have h1 := (nonneg_of_harmonicOnNhd_compl_of_nonneg_frontier hK hKne (hu₁.sub hu₂) (hc₁.sub hc₂)
    (hsub hb₁ hb₂) fun _ h ↦ by simp [heq h]).choose_spec.2.1 z hz
  have h2 := (nonneg_of_harmonicOnNhd_compl_of_nonneg_frontier hK hKne (hu₂.sub hu₁) (hc₂.sub hc₁)
    (hsub hb₂ hb₁) fun _ h ↦ by simp [heq h]).choose_spec.2.1 z hz
  linarith [show 0 ≤ u₁ z - u₂ z from h1, show 0 ≤ u₂ z - u₁ z from h2]

/-! ### 3. Existence of Bounded Exterior Dirichlet Solutions -/

private lemma exists_bounded_exteriorDirichlet_nonneg {K : Set ℂ}
    (hreg : IsDirichletRegularCompact K) {f : ℂ → ℝ} (hf : ContinuousOn f K)
    {M : ℝ} (hM_nn : 0 ≤ M) (hf_mem : ∀ z ∈ K, f z ∈ Icc (0 : ℝ) M) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u Kᶜ ∧ ContinuousOn u (closure Kᶜ) ∧
      EqOn u f (frontier Kᶜ) ∧ (∀ z : ℂ, u z ∈ Icc (0 : ℝ) M) ∧
      ∃ c : ℝ, Tendsto u (cocompact ℂ) (𝓝 c) := by
  classical
  have hK := hreg.isCompact; have hfr_sub := frontier_compl_subset hK
  obtain ⟨g, hg_mem, hg_res⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    ⟨f ∘ Subtype.val, hf.comp_continuous continuous_subtypeVal Subtype.coe_prop⟩
    (t := Icc (0 : ℝ) M) (fun x ↦ hf_mem x.val x.property) ⟨0, left_mem_Icc.mpr hM_nn⟩ hK.isClosed
  obtain ⟨R₀, hR₀_pos, hKR₀⟩ := hK.isBounded.subset_ball_lt 0 0
  let bump : ContDiffBump (0 : ℂ) := ⟨R₀, R₀ + 1, hR₀_pos, by linarith⟩
  let G : ℂ → ℝ := fun z ↦ bump z * g z
  have hG_cont : Continuous G := bump.continuous.mul g.continuous
  have hG_eq : EqOn G f K := fun z hz ↦ by
    simpa [G, bump.one_of_mem_closedBall (ball_subset_closedBall (hKR₀ hz))] using
      congrFun (congrArg DFunLike.coe hg_res) ⟨z, hz⟩
  have hG_mem : ∀ z : ℂ, G z ∈ Icc (0 : ℝ) M := fun z ↦ ⟨mul_nonneg bump.nonneg (hg_mem z).1,
    (mul_le_of_le_one_left (hg_mem z).1 bump.le_one).trans (hg_mem z).2⟩
  let R : ℕ → ℝ := fun n ↦ R₀ + 2 + (n : ℝ); let Ω : ℕ → Set ℂ := fun n ↦ Kᶜ ∩ ball (0 : ℂ) (R n)
  have hR_pos : ∀ n, 0 < R n := fun n ↦ by dsimp [R]; positivity
  have hΩ_open : ∀ n, IsOpen (Ω n) := fun n ↦ hK.isClosed.isOpen_compl.inter isOpen_ball
  have hΩ_bdd : ∀ n, Bornology.IsBounded (Ω n) := fun n ↦ isBounded_ball.subset inter_subset_right
  have hΩ_mono : ∀ {m n : ℕ}, m ≤ n → Ω m ⊆ Ω n := fun hmn ↦
    inter_subset_inter_right Kᶜ (ball_subset_ball (by dsimp [R]; gcongr))
  have hfr_sub_ball : ∀ n, ∀ ξ ∈ frontier Kᶜ, ξ ∈ ball (0 : ℂ) (R n) := fun n ξ hξ ↦
    ball_subset_ball (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]) (hKR₀ (hfr_sub hξ))
  have hΩ_reg : ∀ n, ∀ ξ ∈ frontier (Ω n), ∃ w : ℂ → ℝ, TauCeti.IsBarrier (Ω n) ξ w :=
    fun n ξ hξ ↦ (frontier_inter_subset _ _ hξ).elim
      (fun ⟨hξK, _⟩ ↦ (TauCeti.exists_isBarrier_iff_of_inter_eq (hΩ_open n)
        hK.isClosed.isOpen_compl (isOpen_ball.mem_nhds (hfr_sub_ball n ξ hξK))
        (by rw [inter_assoc, inter_self])).mpr (hreg.isRegularBoundaryPoint hξK))
      (fun ⟨_, hξB⟩ ↦ exists_isBarrier_of_subset_closedBall (hR_pos n)
        (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
        ((frontier_ball (0 : ℂ) (hR_pos n).ne') ▸ hξB))
  let uSeq : ℕ → ℂ → ℝ := fun n ↦ TauCeti.perronSolution (Ω n) G
  have hGbdd := fun n ↦ isBounded_image_frontier (hΩ_bdd n) hG_cont
  have hpf_ne := fun n ↦ TauCeti.perronFamily_nonempty (hGbdd n).bddBelow
  have huSeq_harm : ∀ n, HarmonicOnNhd (uSeq n) (Ω n) := fun n ↦
    TauCeti.harmonicOnNhd_perronSolution (hΩ_open n) (hΩ_bdd n) (hGbdd n).bddAbove (hpf_ne n)
  have huSeq_cont : ∀ n, ContinuousOn (uSeq n) (closure (Ω n)) := fun n ↦
    TauCeti.continuousOn_perronSolution (hΩ_open n) (hΩ_bdd n) (hΩ_reg n) hG_cont.continuousOn
  have huSeq_eq : ∀ n, EqOn (uSeq n) G (frontier (Ω n)) := fun n ξ hξ ↦
    let ⟨_, hw⟩ := hΩ_reg n ξ hξ
    TauCeti.perronSolution_eq_of_isBarrier (hΩ_open n) (hΩ_bdd n) (hGbdd n) hw
      (hG_cont.continuousOn ξ hξ) (frontier_subset_closure hξ)
  have huSeq_mem : ∀ n, ∀ z ∈ closure (Ω n), uSeq n z ∈ Icc (0 : ℝ) M := fun n z hz ↦
    ⟨TauCeti.le_perronSolution (hΩ_open n) (hΩ_bdd n) (hGbdd n).bddAbove
      (TauCeti.mem_perronFamily.mpr ⟨(harmonicOnNhd_const 0).subharmonicOn, continuousOn_const,
        fun y _ ↦ (hG_mem y).1⟩) hz,
      TauCeti.perronSolution_le (hΩ_open n) (hΩ_bdd n) (hpf_ne n) (fun y _ ↦ (hG_mem y).2) hz⟩
  have hfr_Kc_sub : ∀ n, frontier Kᶜ ⊆ frontier (Ω n) := fun n ξ hξ ↦
    (hΩ_open n).frontier_eq.symm ▸ ⟨mem_closure_inter_ball (frontier_subset_closure hξ)
      (hfr_sub_ball n ξ hξ), fun h ↦ (hK.isClosed.isOpen_compl.frontier_eq ▸ hξ).2 h.1⟩
  have huSeq_mono : ∀ {m n : ℕ}, m ≤ n → ∀ z ∈ closure (Ω m), uSeq m z ≤ uSeq n z :=
    fun {m n} hmn z hz ↦ (huSeq_harm m).subharmonicOn.le_of_le_frontier (hΩ_open m) (hΩ_bdd m)
      (huSeq_cont m) ((huSeq_harm n).mono (hΩ_mono hmn))
      ((huSeq_cont n).mono (closure_mono (hΩ_mono hmn))) (fun y hy ↦
        (frontier_inter_subset _ _ hy).elim
          (fun ⟨hyK, _⟩ ↦ by rw [huSeq_eq m hy, huSeq_eq n (hfr_Kc_sub n hyK)]) fun ⟨_, hyB⟩ ↦ by
            have hyR := mem_sphere_zero_iff_norm.mp ((frontier_ball (0 : ℂ) (hR_pos m).ne') ▸ hyB)
            rw [huSeq_eq m hy, show G y = 0 by simp [G, bump.zero_of_le_dist (by
              dsimp [R] at hyR; rw [dist_zero_right]; linarith [Nat.cast_nonneg (α := ℝ) m])]]
            exact (huSeq_mem n y
              (closure_mono (hΩ_mono hmn) (frontier_subset_closure hy))).1) z hz
  let uExt : ℕ → ℂ → ℝ := fun n z ↦ if z ∈ closure (Ω n) then uSeq n z else 0
  let u : ℂ → ℝ := fun z ↦ if z ∈ Kᶜ then ⨆ n : ℕ, uExt n z else G z
  have huExt_mem : ∀ n z, uExt n z ∈ Icc (0 : ℝ) M := fun n z ↦ by
    dsimp [uExt]; split_ifs with hz; exacts [huSeq_mem n z hz, ⟨le_rfl, hM_nn⟩]
  have huExt_mono : ∀ z, Monotone fun n ↦ uExt n z := fun z m n hmn ↦ by
    dsimp [uExt]; split_ifs with h1 h2 h3
    exacts [huSeq_mono hmn z h1, absurd (closure_mono (hΩ_mono hmn) h1) h2,
      (huSeq_mem n z h3).1, le_rfl]
  have huExt_bdd : ∀ z, BddAbove (range fun n ↦ uExt n z) :=
    fun z ↦ ⟨M, by rintro _ ⟨n, rfl⟩; exact (huExt_mem n z).2⟩
  have hu_mem : ∀ z : ℂ, u z ∈ Icc (0 : ℝ) M := fun z ↦ by
    dsimp [u]; split_ifs with hz
    exacts [⟨(huExt_mem 0 z).1.trans (le_ciSup (huExt_bdd z) 0),
      ciSup_le fun n ↦ (huExt_mem n z).2⟩, hG_mem z]
  have hu_harm : HarmonicOnNhd u Kᶜ := fun z hz ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z hz
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (‖z‖ + r)
    have hball_sub : ∀ k : ℕ, ball z r ⊆ Ω (n₀ + k) := fun k w hw ↦ ⟨hr_sub hw,
      mem_ball_zero_iff.mpr (by
        have : ‖w - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
        have := norm_add_le (w - z) z; rw [sub_add_cancel] at this
        dsimp [R]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    refine harmonicAt_congr (TauCeti.harmonicOnNhd_iSup_of_monotone isOpen_ball
      (convex_ball z r).isPreconnected
      (fun k w hw ↦ harmonicAt_congr (huSeq_harm (n₀ + k) w (hball_sub k hw))
        (Eventually.mono (isOpen_ball.mem_nhds hw) fun _ hy ↦
          ite_eq_left_iff.mpr (absurd (subset_closure (hball_sub k hy)))))
      (fun w _ i j hij ↦ huExt_mono w (Nat.add_le_add_left hij n₀)) (mem_ball_self hr_pos)
      ⟨M, by rintro _ ⟨k, rfl⟩; exact (huExt_mem (n₀ + k) z).2⟩ z (mem_ball_self hr_pos))
      (Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hr_pos)) fun w hw ↦ ?_)
    rw [show u w = ⨆ n : ℕ, uExt n w from ite_eq_left_iff.mpr (absurd (hr_sub hw))]
    exact le_antisymm (ciSup_le fun n ↦ (huExt_mono w (Nat.le_add_left n n₀)).trans
        (le_ciSup ((huExt_bdd w).mono (by rintro _ ⟨k, rfl⟩; exact ⟨n₀ + k, rfl⟩)) n))
      (ciSup_le fun k ↦ le_ciSup (huExt_bdd w) (n₀ + k))
  have hu_cont : ContinuousOn u (closure Kᶜ) := fun ξ hξ ↦ (em (ξ ∈ Kᶜ)).elim
    (fun h ↦ (hu_harm ξ h).1.continuousAt.continuousWithinAt) fun hξKc ↦ by
      have hξ_fr : ξ ∈ frontier Kᶜ := hK.isClosed.isOpen_compl.frontier_eq.symm ▸ ⟨hξ, hξKc⟩
      rw [ContinuousWithinAt, show u ξ = G ξ from ite_eq_right_iff.mpr (absurd · hξKc),
        Metric.tendsto_nhds]; intro ε hε
      have hcont0 : Tendsto (uSeq 0) (𝓝[closure Kᶜ] ξ) (𝓝 (G ξ)) := by
        have h1 := huSeq_cont 0 ξ (frontier_subset_closure (hfr_Kc_sub 0 hξ_fr))
        rw [ContinuousWithinAt, huSeq_eq 0 (hfr_Kc_sub 0 hξ_fr)] at h1
        have h2 := h1.mono_left (nhdsWithin_mono ξ (s := closure Kᶜ ∩ ball (0 : ℂ) (R 0))
          fun _ hz ↦ mem_closure_inter_ball hz.1 hz.2)
        rwa [inter_comm, nhdsWithin_inter_of_mem
          (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hfr_sub_ball 0 ξ hξ_fr)))] at h2
      obtain ⟨W, mW, hmW_pos, hW, hW_far⟩ := exists_isBarrier_eq_const_outside_ball
        hK.isClosed.isOpen_compl (hreg.isRegularBoundaryPoint hξ_fr)
      obtain ⟨δ, hδ_pos, hδG⟩ :=
        Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := ξ)) (ε / 2) (half_pos hε)
      let δ₁ : ℝ := min δ (1 / 2)
      obtain ⟨m₁, hm₁_pos, hm₁W⟩ := ((isCompact_closedBall ξ 1).of_isClosed_subset
        ((isClosed_closure.inter isClosed_closedBall).sdiff (isOpen_ball (x := ξ) (ε := δ₁)))
        (sdiff_subset.trans inter_subset_right)).exists_forall_le'
        (hW.continuousOn.mono (sdiff_subset.trans inter_subset_left)) fun x hx ↦
          hW.pos x hx.1.1 fun h ↦ hx.2 (h ▸ mem_ball_self (lt_min hδ_pos (by norm_num)))
      let m_low : ℝ := min m₁ mW; let k : ℝ := M / m_low
      have hm_low_pos : 0 < m_low := lt_min hm₁_pos hmW_pos
      have hk_nn := div_nonneg hM_nn hm_low_pos.le
      have hW_nn : ∀ z ∈ closure Kᶜ, 0 ≤ W z := fun z hz ↦
        (eq_or_ne z ξ).elim (fun h ↦ h ▸ hW.apply_self.ge) fun h ↦ (hW.pos z hz h).le
      have hG_dom : ∀ z ∈ closure Kᶜ, G z ≤ G ξ + ε / 2 + k * W z := fun z hz ↦ by
        by_cases hzδ : z ∈ ball ξ δ₁
        · have h1 := hδG (lt_of_lt_of_le (mem_ball.mp hzδ) (min_le_left _ _))
          rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2, mul_nonneg hk_nn (hW_nn z hz)]
        · have hWm : m_low ≤ W z := (em (z ∈ closedBall ξ 1)).elim
            (fun hz1 ↦ (min_le_left _ _).trans (hm₁W z ⟨⟨hz, hz1⟩, hzδ⟩)) fun hz1 ↦ by
              rw [hW_far z (not_le.mp (mem_closedBall.not.mp hz1)).le]; exact min_le_right _ _
          have : M ≤ k * W z := by
            rw [show k = M / m_low from rfl, div_mul_eq_mul_div, le_div_iff₀ hm_low_pos]
            exact mul_le_mul_of_nonneg_left hWm hM_nn
          linarith [(hG_mem z).2, (hG_mem ξ).1]
      have hsub_neg : TauCeti.SubharmonicOn (-fun z ↦ G ξ + ε / 2 + k * W z) Kᶜ := by
        convert (hW.subharmonicOn_neg.const_smul hk_nn).sub_harmonicOnNhd
          (harmonicOnNhd_const (G ξ + ε / 2)) hK.isClosed.isOpen_compl using 1
        ext w; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      have hu_le : ∀ z ∈ closure Kᶜ, u z ≤ G ξ + ε / 2 + k * W z := fun z hz ↦
        (em (z ∈ Kᶜ)).elim (fun hzKc ↦ by
          rw [show u z = ⨆ n : ℕ, uExt n z from ite_eq_left_iff.mpr (absurd hzKc)]
          refine ciSup_le fun n ↦ ?_; dsimp [uExt]; split_ifs with hzΩ
          · exact (huSeq_harm n).subharmonicOn.le_of_le_frontier_of_subharmonicOn_neg
              (hΩ_open n) (hΩ_bdd n) (huSeq_cont n) (hsub_neg.mono inter_subset_left)
              ((continuousOn_const.add (hW.continuousOn.const_smul k)).mono
                (closure_mono inter_subset_left)) (fun y hy ↦ huSeq_eq n hy ▸
                  hG_dom y (closure_mono inter_subset_left (frontier_subset_closure hy))) z hzΩ
          · linarith [(hG_mem ξ).1, mul_nonneg hk_nn (hW_nn z hz)]) fun hzKc ↦ by
            rw [show u z = G z from ite_eq_right_iff.mpr (absurd · hzKc)]; exact hG_dom z hz
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hfr_sub_ball 0 ξ hξ_fr)),
        hcont0.eventually (lt_mem_nhds (by linarith : G ξ - ε < G ξ)),
        (by simpa [hW.apply_self] using (hW.continuousOn ξ hξ).tendsto.const_mul k :
          Tendsto (fun z ↦ k * W z) (𝓝[closure Kᶜ] ξ) (𝓝 0)).eventually
          (gt_mem_nhds (half_pos hε))] with z hz_cl hzB hlo hhi
      have hle : uSeq 0 z ≤ u z := (em (z ∈ Kᶜ)).elim (fun hzKc ↦ by
        rw [show u z = ⨆ n : ℕ, uExt n z from ite_eq_left_iff.mpr (absurd hzKc),
          ← show uExt 0 z = uSeq 0 z from
            ite_eq_left_iff.mpr (absurd (mem_closure_inter_ball hz_cl hzB))]
        exact le_ciSup (huExt_bdd z) 0) fun hzKc ↦ by
          have hz_fr : z ∈ frontier Kᶜ := hK.isClosed.isOpen_compl.frontier_eq.symm ▸ ⟨hz_cl, hzKc⟩
          rw [huSeq_eq 0 (hfr_Kc_sub 0 hz_fr),
            show u z = G z from ite_eq_right_iff.mpr (absurd · hzKc)]
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hu_le z hz_cl]⟩
  obtain ⟨v_inf, -, -, -, hu_lim, -⟩ := kelvinTransform_harmonic_extension hR₀_pos
    (hu_harm.mono (exterior_subset_compl hKR₀))
    ⟨M, fun z _ ↦ by rw [abs_of_nonneg (hu_mem z).1]; exact (hu_mem z).2⟩
  exact ⟨u, hu_harm, hu_cont, fun ξ hξ ↦ by
    rw [show u ξ = G ξ from ite_eq_right_iff.mpr (absurd · (hK.isClosed.isOpen_compl.frontier_eq
      ▸ hξ).2), hG_eq (hfr_sub hξ)], hu_mem, v_inf 0, hu_lim⟩

/-- **Existence for the bounded exterior Dirichlet problem**: for every nonempty Dirichlet-regular
compact set `K ⊆ ℂ` and continuous datum `f` on `K`, there exists a bounded function `u : ℂ → ℝ`
harmonic on `Kᶜ`, continuous on `closure Kᶜ`, agreeing with `f` on `frontier Kᶜ`, and tending to a
finite limit at infinity. -/
theorem exists_bounded_exteriorDirichlet {K : Set ℂ} (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) {f : ℂ → ℝ} (hf : ContinuousOn f K) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u Kᶜ ∧ ContinuousOn u (closure Kᶜ) ∧
      EqOn u f (frontier Kᶜ) ∧ Bornology.IsBounded (range u) ∧
      ∃ c : ℝ, Tendsto u (cocompact ℂ) (𝓝 c) := by
  obtain ⟨x_min, -, hmin⟩ := hreg.isCompact.exists_isMinOn hKne hf
  obtain ⟨x_max, hx_max, hmax⟩ := hreg.isCompact.exists_isMaxOn hKne hf
  let m : ℝ := f x_min; obtain ⟨u₀, hu₀_harm, hu₀_cont, hu₀_eq, hu₀_mem, c₀, hc₀⟩ :=
    exists_bounded_exteriorDirichlet_nonneg hreg (hf.sub continuousOn_const)
      (sub_nonneg.mpr (hmin hx_max))
      (fun z hz ↦ ⟨sub_nonneg.mpr (hmin hz), sub_le_sub_right (hmax hz) m⟩)
  refine ⟨fun z ↦ u₀ z + m, hu₀_harm.add (harmonicOnNhd_const m), hu₀_cont.add continuousOn_const,
    fun z hz ↦ by have := hu₀_eq hz; simp only [Pi.sub_apply] at this; dsimp [m]; linarith,
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨f x_max - m + |m|, by
      rintro _ ⟨z, rfl⟩; rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact (abs_add_le (u₀ z) m).trans
        (by rw [abs_of_nonneg (hu₀_mem z).1]; linarith [(hu₀_mem z).2])⟩, c₀ + m, hc₀.add_const m⟩

/-! ### 4. Canonical Exterior Dirichlet Solution and Harmonic Measure at Infinity -/

private noncomputable def extendByZero (K : Set ℂ) (f : C(K, ℝ)) (z : ℂ) : ℝ :=
  let _ := Classical.propDecidable (z ∈ K); if hz : z ∈ K then f ⟨z, hz⟩ else 0

private abbrev extEx (K : Set ℂ) (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty)
    (f : C(K, ℝ)) := exists_bounded_exteriorDirichlet hreg hKne (by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (by ext x; simp [domRestrict, extendByZero] : K.domRestrict (extendByZero K f) = f) ▸
    f.continuous)

/-- The canonical bounded exterior harmonic extension of `f : C(K, ℝ)` on `Kᶜ` for a nonempty
Dirichlet-regular compact set `K ⊆ ℂ`. -/
noncomputable def exteriorDirichletSolution (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) : ℂ → ℝ := Classical.choose (extEx K hreg hKne f)

/-- `exteriorDirichletSolution` is harmonic on `Kᶜ`. -/
theorem exteriorDirichletSolution_harmonicOnNhd (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) :
    HarmonicOnNhd (exteriorDirichletSolution K hreg hKne f) Kᶜ :=
  (Classical.choose_spec (extEx K hreg hKne f)).1

/-- `exteriorDirichletSolution` is continuous on `closure Kᶜ`. -/
theorem exteriorDirichletSolution_continuousOn (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) :
    ContinuousOn (exteriorDirichletSolution K hreg hKne f) (closure Kᶜ) :=
  (Classical.choose_spec (extEx K hreg hKne f)).2.1

/-- `exteriorDirichletSolution` attains the boundary value `f` at every point of `frontier Kᶜ`. -/
theorem exteriorDirichletSolution_eqOn (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) :
    ∀ z (hz : z ∈ frontier Kᶜ), exteriorDirichletSolution K hreg hKne f z =
      f ⟨z, hreg.isCompact.isClosed.frontier_subset (frontier_compl K ▸ hz)⟩ := fun z hz ↦ by
  simpa [exteriorDirichletSolution, extendByZero, frontier_compl_subset hreg.isCompact hz] using
    (Classical.choose_spec (extEx K hreg hKne f)).2.2.1 hz

/-- `exteriorDirichletSolution` has bounded range on `ℂ`. -/
theorem exteriorDirichletSolution_isBounded (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) :
    Bornology.IsBounded (range (exteriorDirichletSolution K hreg hKne f)) :=
  (Classical.choose_spec (extEx K hreg hKne f)).2.2.2.1

/-- `exteriorDirichletSolution` tends to a finite real limit at infinity along `cocompact ℂ`. -/
theorem exteriorDirichletSolution_tendsto (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) :
    ∃ c : ℝ, Tendsto (exteriorDirichletSolution K hreg hKne f) (cocompact ℂ) (𝓝 c) :=
  (Classical.choose_spec (extEx K hreg hKne f)).2.2.2.2

private noncomputable def exteriorDirichletLim (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) : ℝ :=
  Classical.choose (exteriorDirichletSolution_tendsto K hreg hKne f)

private lemma exteriorDirichletLim_eq_of_solution {K : Set ℂ} (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) (f : C(K, ℝ)) {u : ℂ → ℝ} (hu : HarmonicOnNhd u Kᶜ)
    (huc : ContinuousOn u (closure Kᶜ)) (hub : Bornology.IsBounded (u '' Kᶜ))
    (heq : ∀ z (hz : z ∈ frontier Kᶜ),
      u z = f ⟨z, hreg.isCompact.isClosed.frontier_subset (frontier_compl K ▸ hz)⟩)
    {c : ℝ} (hc : Tendsto u (cocompact ℂ) (𝓝 c)) : c = exteriorDirichletLim K hreg hKne f :=
  tendsto_nhds_unique (hc.congr' (Eventually.mono hreg.isCompact.compl_mem_cocompact fun _ hz ↦
    unique_bounded_exteriorDirichlet hreg.isCompact hKne hu
      (exteriorDirichletSolution_harmonicOnNhd K hreg hKne f) huc
      (exteriorDirichletSolution_continuousOn K hreg hKne f) hub
      ((exteriorDirichletSolution_isBounded K hreg hKne f).subset (image_subset_range _ _))
      (fun z hz ↦ by rw [heq z hz, exteriorDirichletSolution_eqOn K hreg hKne f z hz])
      (subset_closure hz)))
    (Classical.choose_spec (exteriorDirichletSolution_tendsto K hreg hKne f))

private lemma exists_exteriorHarmonicMeasureOnSubtype (K : Set ℂ)
    (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧
      ∀ h : C(K, ℝ), ∫ x, h x ∂ν = exteriorDirichletLim K hreg hKne h := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hreg.isCompact
  have hh := exteriorDirichletSolution_harmonicOnNhd K hreg hKne
  have hc := exteriorDirichletSolution_continuousOn K hreg hKne
  have he := exteriorDirichletSolution_eqOn K hreg hKne
  have hb := fun f ↦ (exteriorDirichletSolution_isBounded K hreg hKne f).subset
    (image_subset_range _ Kᶜ)
  have ht := fun f ↦ Classical.choose_spec (exteriorDirichletSolution_tendsto K hreg hKne f)
  let L : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := exteriorDirichletLim K hreg hKne
      map_add' := fun f g ↦ (exteriorDirichletLim_eq_of_solution hreg hKne (f + g)
        ((hh f).add (hh g)) ((hc f).add (hc g))
        (by simpa [Pi.add_def] using isBounded_linear_image 1 1 (hb f) (hb g))
        (fun z hz ↦ by simp [he _ z hz]) ((ht f).add (ht g))).symm
      map_smul' := fun r f ↦ (exteriorDirichletLim_eq_of_solution hreg hKne (r • f)
        (hh f).const_smul ((hc f).const_smul r)
        (by simpa [Pi.smul_def, smul_eq_mul] using isBounded_linear_image r 0 (hb f) (hb f))
        (fun z hz ↦ by simp [he f z hz]) ((ht f).const_mul r)).symm }
  have h1 : L 1 = 1 := (exteriorDirichletLim_eq_of_solution hreg hKne 1 (harmonicOnNhd_const 1)
    continuousOn_const ((Bornology.isBounded_singleton (x := (1 : ℝ))).subset
      (by rintro _ ⟨_, _, rfl⟩; rfl)) (fun _ _ ↦ rfl) tendsto_const_nhds).symm
  have hnn : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ L f := fun f hf ↦ by
    obtain ⟨c, hc_lim, -, hc_nn⟩ := nonneg_of_harmonicOnNhd_compl_of_nonneg_frontier
      hreg.isCompact hKne (hh f) (hc f) (hb f) (fun z hz ↦ by rw [he f z hz]; exact hf _)
    exact (show c = L f from tendsto_nhds_unique hc_lim (ht f)) ▸ hc_nn
  obtain ⟨ν, hprob, -, hint⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by rw [h1]; exact zero_lt_one) hnn
  exact ⟨ν, hprob, fun h ↦ by rw [hint h, h1, div_one]; rfl⟩

/-- The *exterior harmonic measure at infinity* $\omega_K^\infty$ on a nonempty Dirichlet-regular
compact set `K ⊆ ℂ`, obtained by pushing forward the Riesz--Markov--Kakutani probability measure
representing `f ↦ lim_{z → ∞} exteriorDirichletSolution K hreg hKne f z`. -/
noncomputable def exteriorHarmonicMeasureInf (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) : Measure ℂ := Measure.map (Subtype.val : K → ℂ)
  (Classical.choose (exists_exteriorHarmonicMeasureOnSubtype K hreg hKne))

/-- `exteriorHarmonicMeasureInf` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_exteriorHarmonicMeasureInf (K : Set ℂ)
    (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty) :
    IsProbabilityMeasure (exteriorHarmonicMeasureInf K hreg hKne) :=
  have := (Classical.choose_spec (exists_exteriorHarmonicMeasureOnSubtype K hreg hKne)).1
  ⟨by rw [exteriorHarmonicMeasureInf, Measure.map_apply continuous_subtypeVal.measurable
        MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `exteriorHarmonicMeasureInf` is supported on `K`, i.e., assigns zero measure to `Kᶜ`. -/
theorem exteriorHarmonicMeasureInf_compl_eq_zero (K : Set ℂ) (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) : exteriorHarmonicMeasureInf K hreg hKne Kᶜ = 0 := by
  rw [exteriorHarmonicMeasureInf, Measure.map_apply continuous_subtypeVal.measurable
    hreg.isCompact.isClosed.measurableSet.compl,
    show (Subtype.val : K → ℂ) ⁻¹' Kᶜ = ∅ by ext ⟨x, hx⟩; simp, measure_empty]

/-- For every continuous boundary datum `f` on `K` and any bounded exterior harmonic extension `u`
agreeing with `f` on `frontier Kᶜ` with limit `c` at infinity, the integral of `f` against
`exteriorHarmonicMeasureInf K hreg hKne` equals `c`. -/
theorem integral_exteriorHarmonicMeasureInf_eq {K : Set ℂ} (hreg : IsDirichletRegularCompact K)
    (hKne : K.Nonempty) {f u : ℂ → ℝ} (hf : ContinuousOn f K)
    (hu : HarmonicOnNhd u Kᶜ) (huc : ContinuousOn u (closure Kᶜ))
    (hub : Bornology.IsBounded (u '' Kᶜ)) (heq : EqOn u f (frontier Kᶜ))
    {c : ℝ} (hc : Tendsto u (cocompact ℂ) (𝓝 c)) :
    ∫ y, f y ∂exteriorHarmonicMeasureInf K hreg hKne = c := by
  let fK : C(K, ℝ) := ⟨f ∘ Subtype.val, hf.comp_continuous continuous_subtypeVal Subtype.coe_prop⟩
  have hf_aesm : AEStronglyMeasurable f (exteriorHarmonicMeasureInf K hreg hKne) := by
    have h1 := hf.aestronglyMeasurable hreg.isCompact.isClosed.measurableSet
      (μ := exteriorHarmonicMeasureInf K hreg hKne)
    rwa [Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (exteriorHarmonicMeasureInf_compl_eq_zero K hreg hKne))] at h1
  rw [exteriorHarmonicMeasureInf, integral_map continuous_subtypeVal.aemeasurable hf_aesm]
  exact ((Classical.choose_spec (exists_exteriorHarmonicMeasureOnSubtype K hreg hKne)).2 fK).trans
    (exteriorDirichletLim_eq_of_solution hreg hKne fK hu huc hub (fun z hz ↦ heq hz) hc).symm

/-! ### 5. Wiener Regularity for Planar Ahlfors-Regular Compact Sets -/

private lemma exists_harmonic_comparison_of_isAhlforsRegularUpTo {μ : Measure ℂ} {K : Set ℂ}
    {s c₁ c₂ M₀ r : ℝ} {R₀ : ℝ≥0∞} (hs : 0 < s) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K)
    (hM₀ : ∀ ξ ∈ K, ∀ {ρ : ℝ}, 0 < ρ → ENNReal.ofReal (4 * ρ) < R₀ → ∀ z : ℂ,
      ∫ y in K ∩ closedBall ξ ρ, Real.log (4 * ρ / ‖z - y‖) ∂((μ (K ∩ closedBall ξ ρ))⁻¹ • μ)
        ≤ M₀)
    {ζ : ℂ} (hζ : ζ ∈ K) (hr : 0 < r) (hrR₀ : ENNReal.ofReal (4 * r) < R₀) :
    let Mden : ℝ := max (M₀ + Real.log 2) (Real.log (32 / 5)) + 1
    let θ : ℝ := 1 - (Real.log (32 / 5) - Real.log (8 / 3)) / Mden
    ∃ H : ℂ → ℝ, Continuous H ∧ HarmonicOnNhd H Kᶜ ∧ (∀ z : ℂ, 0 ≤ H z) ∧
      (∀ z : ℂ, z ∉ ball ζ (4 * r) → 1 ≤ H z) ∧
      (∀ z : ℂ, z ∈ closedBall ζ (r / 4) → H z ≤ θ) := by
  intro Mden θ; let E : Set ℂ := K ∩ closedBall ζ r
  have hE_comp : IsCompact E := hK.inter_right isClosed_closedBall
  have hr_lt : ENNReal.ofReal r < R₀ := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrR₀
  have hm_pos : 0 < μ E :=
    (ENNReal.ofReal_pos.mpr (mul_pos hreg.c₁_pos (Real.rpow_pos_of_pos hr s))).trans_le
      (hreg.le_measure_inter_closedBall hζ hr hr_lt)
  have hm_ne_top : μ E ≠ ⊤ :=
    ((hreg.measure_inter_closedBall_le hζ hr hr_lt).trans_lt ENNReal.ofReal_lt_top).ne
  let ν : Measure ℂ := ((μ E)⁻¹ • μ).restrict E; have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hm_pos.ne' hm_ne_top⟩
  have hν_supp : ν Eᶜ = 0 := by
    rw [Measure.restrict_apply hE_comp.isClosed.measurableSet.compl, compl_inter_self]; simp
  obtain ⟨ρ₀, -, hρ₀_pos, hρ₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
  have hr₀_pos : 0 < ρ₀ / 2 := half_pos (ENNReal.ofReal_pos.mp hρ₀_pos)
  obtain ⟨RE, hRE⟩ := hE_comp.isBounded.subset_closedBall (0 : ℂ)
  have hν_RE := measure_mono_null (compl_subset_compl.mpr hRE) hν_supp
  let C_ball : ℝ := (μ E)⁻¹.toReal * (c₂ * 2 ^ s)
  have hinv_ne_top := ENNReal.inv_ne_top.mpr hm_pos.ne'
  have hinv_pos := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hm_ne_top) hinv_ne_top
  have hC_ball_pos : 0 < C_ball :=
    mul_pos hinv_pos (mul_pos hreg.c₂_pos (Real.rpow_pos_of_pos zero_lt_two s))
  have hν_ball : ∀ z : ℂ, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ / 2 →
      ν (closedBall z ρ) ≤ ENNReal.ofReal (C_ball * ρ ^ s) := fun z ρ hρ hρlt ↦
    (Measure.restrict_apply_le _ _).trans <| (mul_le_mul_of_nonneg_left
      (ball_upper_of_isAhlforsRegularUpTo hμ hreg z hρ ((ENNReal.ofReal_le_ofReal
        (by linarith)).trans_lt hρ₀_lt)) zero_le).trans_eq <| by
          rw [← ENNReal.ofReal_toReal hinv_ne_top, ← ENNReal.ofReal_mul hinv_pos.le]
          congr 1; dsimp [C_ball]; ring
  have hpot_cont := continuous_planarLogPotential_of_ball_upper hν_RE hC_ball_pos hs hr₀_pos hν_ball
  have hpot_harm := (harmonicOnNhd_planarLogPotential hE_comp hν_supp).mono
    (compl_subset_compl.mpr inter_subset_left)
  have hint := integrable_log_norm_sub_of_ball_upper hν_RE hC_ball_pos hs hr₀_pos hν_ball
  have hν_sing : ∀ z : ℂ, ν {z} = 0 := fun z ↦ by
    have hρ4 : 0 < ρ₀ / 4 := by linarith
    have hrad : Tendsto (fun n : ℕ ↦ (ρ₀ / 4) * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (ρ₀ / 4)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (by
        simpa [Real.zero_rpow hs.ne'] using ENNReal.tendsto_ofReal
          (((continuousAt_id.rpow_const (Or.inr hs.le)).tendsto.comp hrad).const_mul C_ball))
      fun n ↦ (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self (ε := (ρ₀ / 4) *
        (2 : ℝ)⁻¹ ^ n) (by positivity)))).trans (hν_ball z _ (by positivity) (by
          have := mul_le_of_le_one_right hρ4.le
            (pow_le_one₀ (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := n)); linarith)))
      zero_le
  let p : ℂ → ℝ := fun z ↦ Real.log (8 * r) - planarLogPotential ν z
  have hMden_pos : 0 < Mden := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 32 / 5),
      le_max_right (M₀ + Real.log 2) (Real.log (32 / 5))]
  have hlog_sub : ∀ {a : ℝ}, 0 < a → Real.log (8 * r) - Real.log (a * r) = Real.log (8 / a) :=
    fun ha ↦ by rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp [hr.ne']
  have hp_le_M : ∀ z : ℂ, p z ≤ M₀ + Real.log 2 := fun z ↦ by
    have h1 : ∫ y, (Real.log (4 * r) - Real.log ‖z - y‖) ∂ν =
        Real.log (4 * r) - planarLogPotential ν z := by
      rw [integral_sub (integrable_const _) (hint z), integral_const, probReal_univ, one_smul,
        planarLogPotential_def]
    dsimp [p]; rw [show Real.log (8 * r) = Real.log 2 + Real.log (4 * r) by
        rw [show (8 * r : ℝ) = 2 * (4 * r) by ring, Real.log_mul two_ne_zero (by positivity)],
      add_sub_assoc, ← h1, integral_congr_ae (Eventually.mono
        (ae_iff.mpr (by simpa using hν_sing z) : ∀ᵐ y ∂ν, y ≠ z) fun y hy ↦
          (Real.log_div (by positivity) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm))).symm)]
    linarith [hM₀ ζ hζ hr hrR₀ z]
  have hp_far : ∀ z : ℂ, z ∉ ball ζ (4 * r) → p z ≤ Real.log (8 / 3) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm, not_lt] at hz
    have hge : Real.log (3 * r) ≤ planarLogPotential ν z := by
      rw [planarLogPotential_def, show Real.log (3 * r) = ∫ _, Real.log (3 * r) ∂ν by simp]
      refine integral_mono_ae (integrable_const _) (hint z) ?_
      filter_upwards [mem_ae_iff.mpr hν_supp] with y hy
      have hyr : ‖y - ζ‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hy.2
      have htri := norm_add_le (z - y) (y - ζ); rw [sub_add_sub_cancel] at htri
      exact Real.log_le_log (by positivity) (by linarith)
    dsimp [p]; linarith [hlog_sub (by norm_num : (0 : ℝ) < 3)]
  have hp_near : ∀ z : ℂ, z ∈ closedBall ζ (r / 4) → Real.log (32 / 5) ≤ p z := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hle : planarLogPotential ν z ≤ Real.log ((5 / 4) * r) := by
      rw [planarLogPotential_def,
        show Real.log ((5 / 4) * r) = ∫ _, Real.log ((5 / 4) * r) ∂ν by simp]
      refine integral_mono_ae (hint z) (integrable_const _) ?_
      filter_upwards [mem_ae_iff.mpr hν_supp,
        (ae_iff.mpr (by simpa using hν_sing z) : ∀ᵐ y ∂ν, y ≠ z)] with y hy hyz
      have hyr : ‖ζ - y‖ ≤ r := by simpa [dist_eq_norm, norm_sub_rev] using mem_closedBall.mp hy.2
      have htri := norm_add_le (z - ζ) (ζ - y); rw [sub_add_sub_cancel] at htri
      exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hyz.symm)) (by linarith)
    dsimp [p]; have := hlog_sub (by norm_num : (0 : ℝ) < 5 / 4); norm_num at this; linarith
  refine ⟨fun z ↦ 1 - (p z - Real.log (8 / 3)) / Mden, by dsimp [p]; fun_prop,
    by rw [show (fun z ↦ 1 - (p z - Real.log (8 / 3)) / Mden) =
             fun z ↦ 1 - Mden⁻¹ • (p z - Real.log (8 / 3)) by ext z; simp [div_eq_inv_mul]]
       exact (harmonicOnNhd_const 1).sub
         (((harmonicOnNhd_const _).sub hpot_harm).sub (harmonicOnNhd_const _)).const_smul,
    fun z ↦ by
      rw [sub_nonneg, div_le_one hMden_pos]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 8 / 3), hp_le_M z,
        le_max_left (M₀ + Real.log 2) (Real.log (32 / 5))],
    fun z hz ↦ by
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hp_far z hz)) hMden_pos.le],
    fun z hz ↦ by
      dsimp [θ]; linarith [div_le_div_of_nonneg_right
        (sub_le_sub_right (hp_near z hz) (Real.log (8 / 3))) hMden_pos.le]⟩

/-- **Wiener regularity for planar Ahlfors-regular compacts**: if `K ⊆ ℂ` is compact and supports
a measure `μ` that is Ahlfors `(s, c₁, c₂)`-regular on `K` up to scale `R₀` with `s > 0`, then
every point `ξ ∈ frontier Kᶜ` is a regular boundary point of `K`. -/
theorem isRegularBoundaryPoint_of_isAhlforsRegularUpTo {μ : Measure ℂ} {s c₁ c₂ : ℝ}
    {R₀ : ℝ≥0∞} {K : Set ℂ} (hs : 0 < s) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) {ξ : ℂ} (hξ : ξ ∈ frontier Kᶜ) :
    IsRegularBoundaryPoint K ξ := by
  classical
  let Ω : Set ℂ := Kᶜ ∩ ball ξ 1; let g : ℂ → ℝ := fun z ↦ dist z ξ
  have hΩ_open : IsOpen Ω := hK.isClosed.isOpen_compl.inter isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset inter_subset_right
  have hcl_sub : closure Ω ⊆ closedBall ξ 1 :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hg_cont : Continuous g := continuous_id.dist continuous_const
  have hgbdd := isBounded_image_frontier hΩ_bdd hg_cont
  have hpf_ne := TauCeti.perronFamily_nonempty hgbdd.bddBelow
  let u : ℂ → ℝ := TauCeti.perronSolution Ω g; have hu_harm : HarmonicOnNhd u Ω :=
    TauCeti.harmonicOnNhd_perronSolution hΩ_open hΩ_bdd hgbdd.bddAbove hpf_ne
  obtain ⟨M₀, -, hM₀⟩ :=
    exists_integral_log_div_norm_le_of_isAhlforsRegularUpTo hs hreg.c₁_pos hreg.c₂_pos
  let Mden : ℝ := max (M₀ + Real.log 2) (Real.log (32 / 5)) + 1
  let θ : ℝ := 1 - (Real.log (32 / 5) - Real.log (8 / 3)) / Mden
  have hMden_pos : 0 < Mden := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 32 / 5),
      le_max_right (M₀ + Real.log 2) (Real.log (32 / 5))]
  have hθ_pos : 0 < θ := by
    have : Real.log (32 / 5) - Real.log (8 / 3) < Mden := by
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 8 / 3),
        le_max_right (M₀ + Real.log 2) (Real.log (32 / 5))]
    dsimp [θ]; linarith [(div_lt_one hMden_pos).mpr this]
  have hθ_lt : θ < 1 := by
    dsimp [θ]; linarith [div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num)
      (by norm_num : (8 / 3 : ℝ) < 32 / 5))) hMden_pos]
  have htendsto : ∀ ζ ∈ frontier Ω, Tendsto u (𝓝[closure Ω] ζ) (𝓝 (g ζ)) := fun ζ hζ ↦ by
    by_cases hζK : ζ ∈ K
    · rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨ρ₀, -, hρ₀_pos, hρ₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
      let r₁ : ℝ := min (ρ₀ / 8) (ε / 10); let r : ℕ → ℝ := fun k ↦ r₁ * (20 : ℝ)⁻¹ ^ k
      have hr₁_pos : 0 < r₁ := lt_min (by linarith [ENNReal.ofReal_pos.mp hρ₀_pos]) (by linarith)
      have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
      have hr_le : ∀ k, r k ≤ r₁ := fun k ↦
        mul_le_of_le_one_right hr₁_pos.le (pow_le_one₀ (by positivity) (by norm_num))
      have hr_step : ∀ k, 5 * r (k + 1) = r k / 4 := fun k ↦ by dsimp [r]; rw [pow_succ]; ring
      have hg_lip : ∀ y ∈ closedBall ζ (5 * r₁), |g y - g ζ| ≤ ε / 2 := fun y hy ↦ by
        linarith [abs_dist_sub_le y ζ ξ, mem_closedBall.mp hy, min_le_right (ρ₀ / 8) (ε / 10)]
      have hg_le1 : ∀ y ∈ closure Ω, 0 ≤ g y ∧ g y ≤ 1 := fun y hy ↦
        ⟨dist_nonneg, mem_closedBall.mp (hcl_sub hy)⟩
      have hH_ex := fun k ↦ exists_harmonic_comparison_of_isAhlforsRegularUpTo hs hK hμ hreg
        (fun x hx {_} hρ hρR z ↦ hM₀ hK hμ hreg x hx hρ hρR z) hζK (hr_pos k)
        ((ENNReal.ofReal_le_ofReal (by
          linarith [(hr_le k).trans (min_le_left _ _), ENNReal.ofReal_pos.mp hρ₀_pos])).trans_lt
          hρ₀_lt)
      have hup_ind : ∀ k : ℕ, ∀ v ∈ TauCeti.perronFamily Ω g,
          ∀ z ∈ closure Ω ∩ closedBall ζ (5 * r k), v z ≤ g ζ + ε / 2 + θ ^ k * 2 := by
        intro k; induction k with
        | zero =>
          intro v hv z hz; have hv' := TauCeti.mem_perronFamily.mp hv
          have := hv'.1.le_of_le_frontier hΩ_open hΩ_bdd hv'.2.1 (harmonicOnNhd_const 1)
            continuousOn_const
            (fun y hy ↦ (hv'.2.2 y hy).trans (hg_le1 y (frontier_subset_closure hy)).2) z hz.1
          simp only [pow_zero, one_mul]; linarith [(hg_le1 ζ (frontier_subset_closure hζ)).1]
        | succ k ih =>
          intro v hv z hz; have hv' := TauCeti.mem_perronFamily.mp hv
          obtain ⟨H, hH_cont, hH_harm, hH_nn, hH_far, hH_near⟩ := hH_ex k
          have hle_U := (hv'.1.mono inter_subset_left).le_of_le_frontier
            (hΩ_open.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)
            (hv'.2.1.mono (closure_mono inter_subset_left))
            ((harmonicOnNhd_const (g ζ + ε / 2)).add
              ((hH_harm.mono (inter_subset_left.trans inter_subset_left)).const_smul
                (c := θ ^ k * 2)))
            (continuous_const.add (continuous_const.mul hH_cont)).continuousOn fun y hy ↦ by
              have hy_cb4 : y ∈ closedBall ζ (4 * r k) := closure_minimal
                (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
                (frontier_subset_closure hy)
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rcases frontier_inter_subset _ _ hy with ⟨hyΩ, _⟩ | ⟨_, hyB⟩
              · have := (abs_le.mp (hg_lip y (closedBall_subset_closedBall
                  (by linarith [hr_le k, hr_pos k]) hy_cb4))).2
                have : 0 ≤ θ ^ k * 2 * H y := by have := hH_nn y; positivity
                linarith [hv'.2.2 y hyΩ]
              · have := ih v hv y ⟨closure_mono inter_subset_left (frontier_subset_closure hy),
                  closedBall_subset_closedBall (by linarith [hr_pos k]) hy_cb4⟩
                have := hH_far y (by rw [mem_ball, not_lt]; exact (mem_sphere.mp
                  ((frontier_ball ζ (by positivity : 4 * r k ≠ 0)) ▸ hyB)).ge)
                nlinarith [pow_nonneg hθ_pos.le k]
          have hfinal := hle_U z (mem_closure_inter_ball hz.1
            (by rw [mem_ball]; linarith [mem_closedBall.mp (hr_step k ▸ hz.2), hr_pos k]))
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfinal
          have := hH_near z (hr_step k ▸ hz.2); rw [pow_succ]; nlinarith [pow_nonneg hθ_pos.le k]
      have hlo_ind : ∀ k : ℕ, ∃ b ∈ TauCeti.perronFamily Ω g,
          ∀ z ∈ closure Ω ∩ closedBall ζ (5 * r k), g ζ - ε / 2 - θ ^ k * 2 ≤ b z := by
        intro k; induction k with
        | zero =>
          refine ⟨fun _ ↦ g ζ - 2, TauCeti.mem_perronFamily.mpr
            ⟨(harmonicOnNhd_const _).subharmonicOn, continuousOn_const, fun y hy ↦ by
              linarith [(hg_le1 ζ (frontier_subset_closure hζ)).2,
                (hg_le1 y (frontier_subset_closure hy)).1]⟩,
            fun _ _ ↦ by simp only [pow_zero, one_mul]; linarith⟩
        | succ k ih =>
          obtain ⟨b, hb_mem, hb_lo⟩ := ih; have hb' := TauCeti.mem_perronFamily.mp hb_mem
          obtain ⟨H, hH_cont, hH_harm, hH_nn, hH_far, hH_near⟩ := hH_ex k
          let ψ : ℂ → ℝ := fun w ↦ g ζ - ε / 2 - θ ^ k * 2 * H w
          have ⟨hb'_sub, hb'_cont⟩ := ite_max_subharmonic_continuous (c := ζ) (f₂ := ψ) hΩ_open
            (by linarith [hr_pos k] : 4 * r k < 5 * r k) hb'.1 hb'.2.1
            (((harmonicOnNhd_const (g ζ - ε / 2)).sub ((hH_harm.mono inter_subset_left).const_smul
              (c := θ ^ k * 2))).mono inter_subset_left).subharmonicOn
            (continuous_const.sub (continuous_const.mul hH_cont)).continuousOn
            fun w hw hw5 hw4 ↦ by
              have := hH_far w (fun h ↦ hw4 (ball_subset_closedBall h))
              have := hb_lo w ⟨hw, ball_subset_closedBall hw5⟩
              dsimp [ψ]; nlinarith [pow_nonneg hθ_pos.le k]
          refine ⟨_, TauCeti.mem_perronFamily.mpr ⟨hb'_sub, hb'_cont, fun y hy ↦ ?_⟩, fun z hz ↦ ?_⟩
          · dsimp only; split_ifs with hy5
            · have := (abs_le.mp (hg_lip y (closedBall_subset_closedBall
                (by linarith [hr_le k]) (ball_subset_closedBall hy5)))).1
              have : 0 ≤ θ ^ k * 2 * H y := by have := hH_nn y; positivity
              exact max_le (hb'.2.2 y hy) (by dsimp [ψ]; linarith)
            · exact hb'.2.2 y hy
          · have hz5 : z ∈ ball ζ (5 * r k) := by
              rw [mem_ball]; linarith [mem_closedBall.mp (hr_step k ▸ hz.2), hr_pos k]
            dsimp only; rw [ite_eq_left_iff.mpr (absurd hz5)]; have := hH_near z (hr_step k ▸ hz.2)
            exact (show g ζ - ε / 2 - θ ^ (k + 1) * 2 ≤ ψ z by
              dsimp [ψ]; rw [pow_succ]; nlinarith [pow_nonneg hθ_pos.le k]).trans (le_max_right _ _)
      obtain ⟨k, hk⟩ := ((tendsto_order.mp (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const (2 : ℝ) :
        Tendsto (fun k : ℕ ↦ θ ^ k * 2) atTop (𝓝 0))).2 (ε / 2) (half_pos hε)).exists
      obtain ⟨b, hb_mem, hb_lo⟩ := hlo_ind k
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
        (mem_ball_self (by positivity : 0 < 5 * r k)))] with z hz_cl hz_ball
      have := TauCeti.perronSolution_le_of_forall_le hpf_ne fun v hv ↦
        hup_ind k v hv z ⟨hz_cl, ball_subset_closedBall hz_ball⟩
      have := (hb_lo z ⟨hz_cl, ball_subset_closedBall hz_ball⟩).trans
        (TauCeti.le_perronSolution hΩ_open hΩ_bdd hgbdd.bddAbove hb_mem hz_cl)
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨_, hw⟩ := exists_isBarrier_of_subset_closedBall one_pos hcl_sub
        ((frontier_inter_subset _ _ hζ).elim
          (fun ⟨hζKc, _⟩ ↦ absurd (frontier_compl_subset hK hζKc) hζK)
          (fun ⟨_, hζB⟩ ↦ (frontier_ball ξ one_ne_zero) ▸ hζB))
      exact TauCeti.tendsto_perronSolution_of_isBarrier hΩ_open hΩ_bdd hgbdd hw
        (hg_cont.continuousOn ζ hζ)
  have hu_eq : ∀ ζ ∈ frontier Ω, u ζ = dist ζ ξ := fun ζ hζ ↦
    tendsto_nhds_unique (tendsto_pure_nhds u ζ)
      ((htendsto ζ hζ).mono_left (pure_le_nhdsWithin (frontier_subset_closure hζ)))
  exact (hu_harm.isBarrier hΩ_open hΩ_bdd
    (fun z hz ↦ (em (z ∈ Ω)).elim (fun h ↦ (hu_harm z h).1.continuousAt.continuousWithinAt)
      fun hzΩ ↦ by
        have hz_fr : z ∈ frontier Ω := hΩ_open.frontier_eq.symm ▸ ⟨hz, hzΩ⟩
        rw [ContinuousWithinAt, hu_eq z hz_fr]; exact htendsto z hz_fr)
    (hΩ_open.frontier_eq.symm ▸ ⟨mem_closure_inter_ball (frontier_subset_closure hξ)
      (mem_ball_self one_pos), fun h ↦ (hK.isClosed.isOpen_compl.frontier_eq ▸ hξ).2 h.1⟩)
    hu_eq).exists_isBarrier_of_inter hK.isClosed.isOpen_compl
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))

/-- Every compact set `K ⊆ ℂ` supporting an Ahlfors `(s, c₁, c₂)`-regular measure with `s > 0`
is Dirichlet-regular. -/
theorem isDirichletRegularCompact_of_isAhlforsRegularUpTo {μ : Measure ℂ} {s c₁ c₂ : ℝ}
    {R₀ : ℝ≥0∞} {K : Set ℂ} (hs : 0 < s) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) : IsDirichletRegularCompact K :=
  ⟨hK, fun _ hξ ↦ isRegularBoundaryPoint_of_isAhlforsRegularUpTo hs hK hμ hreg hξ⟩

/-! ### 6. Equilibrium Measure Identification -/

private lemma eq_of_abs_sub_le_two_mul {a b : ℝ} (h : ∀ δ > 0, |a - b| ≤ 2 * δ) : a = b :=
  sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by linarith [h (ε / 2) (half_pos hε)]) (abs_nonneg _)))

private lemma abs_integral_le_of_abs_le {ν : Measure ℂ} {f g : ℂ → ℝ} (hg : Integrable g ν)
    (h : ∀ᵐ z ∂ν, |f z| ≤ g z) : |∫ z, f z ∂ν| ≤ ∫ z, g z ∂ν :=
  Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hg (h.mono fun _ hz ↦ Real.norm_eq_abs _ ▸ hz)

private lemma integral_sub_mul_cs {f₁ f₂ g : ℂ → ℝ} (h1 : Continuous f₁) (h2 : Continuous f₂)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ z, (f₁ z - f₂ z) * g z = (∫ z, f₁ z * g z) - ∫ z, f₂ z * g z := by
  simpa only [Pi.mul_apply, sub_mul] using integral_sub
    ((h1.mul hg).integrable_of_hasCompactSupport hgc.mul_left)
    ((h2.mul hg).integrable_of_hasCompactSupport hgc.mul_left)

private lemma integral_mul_sub_cs {f g₁ g₂ : ℂ → ℝ} (hf : Continuous f) (h1 : Continuous g₁)
    (h2 : Continuous g₂) (hfc : HasCompactSupport f) :
    ∫ z, f z * (g₁ z - g₂ z) = (∫ z, f z * g₁ z) - ∫ z, f z * g₂ z := by
  simpa only [Pi.mul_apply, mul_sub] using integral_sub
    ((hf.mul h1).integrable_of_hasCompactSupport hfc.mul_right)
    ((hf.mul h2).integrable_of_hasCompactSupport hfc.mul_right)

private lemma integral_laplacian_mul_planarLogPotential {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ z, Δ ψ z * planarLogPotential μ z = 2 * Real.pi * ∫ y, ψ y ∂μ := by
  obtain ⟨R₁, _, hKR₁⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨R₂, -, hψR₂⟩ := hψc.isBounded.subset_ball_lt 0 0; let R : ℝ := max R₁ R₂
  have hK_sub : K ⊆ closedBall (0 : ℂ) R :=
    hKR₁.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have hψ_sub : tsupport (Δ ψ) ⊆ closedBall (0 : ℂ) R := (TauCeti.tsupport_laplacian_subset ψ).trans
    (hψR₂.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_right _ _))))
  obtain ⟨MΔ, hMΔ⟩ := hψ.continuous_laplacian.bounded_above_of_compact_support hψc.laplacian
  have hlog_eq : (fun w : ℂ ↦ Real.log ‖w‖) = (-(2 * Real.pi)) • TauCeti.planarNewtonianKernel := by
    ext w; simp [TauCeti.planarNewtonianKernel_def]; field_simp [Real.pi_ne_zero]
  have hlog_loc : IntegrableOn (fun w : ℂ ↦ Real.log ‖w‖) (closedBall (0 : ℂ) (2 * R)) volume :=
    hlog_eq ▸ (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) (2 * R))).smul (-(2 * Real.pi))
  have hprod_int : Integrable (Function.uncurry fun z y : ℂ ↦ Δ ψ z * Real.log ‖z - y‖)
      (volume.prod μ) := by
    have hmeas : Measurable (Function.uncurry fun z y : ℂ ↦ Δ ψ z * Real.log ‖z - y‖) :=
      (hψ.continuous_laplacian.measurable.comp measurable_fst).mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.log)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal MΔ *
        ∫⁻ w in closedBall (0 : ℂ) (2 * R), ‖Real.log ‖w‖‖ₑ ∂volume)
      (Eventually.mono (mem_ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hK_sub) hμ))
        fun y hy ↦ ?_)).trans_lt (by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlog_loc.2)
            (measure_lt_top μ _))
    have hpre : (fun z : ℂ ↦ z - y) ⁻¹' closedBall (0 : ℂ) (2 * R) = closedBall y (2 * R) := by
      ext z; simp [mem_closedBall, dist_eq_norm]
    calc ∫⁻ z, ‖Δ ψ z * Real.log ‖z - y‖‖ₑ ∂volume
        = ∫⁻ z in closedBall (0 : ℂ) R, ‖Δ ψ z * Real.log ‖z - y‖‖ₑ ∂volume :=
          (setLIntegral_eq_of_support_subset fun z hz ↦
            hψ_sub (subset_tsupport _ fun h ↦ hz (by simp [h]))).symm
      _ ≤ ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal MΔ * ‖Real.log ‖z - y‖‖ₑ ∂volume :=
          setLIntegral_mono' measurableSet_closedBall fun z _ ↦ by
            rw [eNorm_mul]; exact mul_le_mul_of_nonneg_right
              ((Real.eNorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal (hMΔ z))) zero_le
      _ = ENNReal.ofReal MΔ * ∫⁻ z in closedBall (0 : ℂ) R, ‖Real.log ‖z - y‖‖ₑ ∂volume :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal MΔ * ∫⁻ z in closedBall y (2 * R), ‖Real.log ‖z - y‖‖ₑ ∂volume :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set fun z hz ↦ by
            rw [mem_closedBall, dist_eq_norm]
            have := mem_closedBall_zero_iff.mp hz; have := mem_closedBall_zero_iff.mp hy
            exact (norm_sub_le z y).trans (by linarith)) zero_le
      _ = ENNReal.ofReal MΔ * ∫⁻ w in closedBall (0 : ℂ) (2 * R), ‖Real.log ‖w‖‖ₑ ∂volume := by
          congr 1; rw [← hpre, ← lintegral_indicator measurableSet_closedBall,
            ← lintegral_indicator (hpre ▸ measurableSet_closedBall)]
          exact (lintegral_congr fun z ↦ by simp [indicator]).trans (lintegral_sub_right_eq_self
            ((closedBall (0 : ℂ) (2 * R)).indicator fun w ↦ ‖Real.log ‖w‖‖ₑ) y)
  calc ∫ z, Δ ψ z * planarLogPotential μ z
      = ∫ z, ∫ y, Δ ψ z * Real.log ‖z - y‖ ∂μ := integral_congr_ae (Eventually.of_forall
          fun z ↦ by dsimp only; rw [planarLogPotential_def, integral_const_mul])
    _ = ∫ y, ∫ z, Δ ψ z * Real.log ‖z - y‖ ∂volume ∂μ := integral_integral_swap hprod_int
    _ = ∫ y, (2 * Real.pi * ψ y) ∂μ := integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [show (fun z : ℂ ↦ Δ ψ z * Real.log ‖z - y‖) =
            fun z ↦ (-(2 * Real.pi)) * (Δ ψ z * TauCeti.planarNewtonianKernel (z - y)) by
              ext z; simp [congrFun hlog_eq (z - y)]; ring,
          integral_const_mul, TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hψ hψc y]
        ring)
    _ = 2 * Real.pi * ∫ y, ψ y ∂μ := integral_const_mul _ _

private lemma integral_mul_laplacian_eq_of_hasCompactSupport {f₁ f₂ : ℂ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hfc : HasCompactSupport f₁) :
    ∫ z, f₁ z * Δ f₂ z = ∫ z, Δ f₁ z * f₂ z := by
  obtain ⟨R, hR_pos, hsub⟩ := hfc.isBounded.subset_ball_lt 0 0
  let η : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR_pos, by linarith⟩
  let g : ℂ → ℝ := fun z ↦ η z * f₂ z
  have hg_cd : ContDiff ℝ 2 g := (η.contDiff (n := (2 : ℕ∞))).mul hf₂
  have hg_eq : ∀ z ∈ ball (0 : ℂ) R, g =ᶠ[𝓝 z] f₂ := fun z hz ↦ Eventually.mono
    (isOpen_ball.mem_nhds hz) fun w hw ↦ by
      simp [g, η.one_of_mem_closedBall (ball_subset_closedBall hw)]
  have h1 : ∫ z, f₁ z * Δ f₂ z = ∫ z, f₁ z * Δ g z := integral_congr_ae (Eventually.of_forall
    fun z ↦ (em (z ∈ ball (0 : ℂ) R)).elim
      (fun hz ↦ congrArg (f₁ z * ·) (laplacian_congr_nhds (hg_eq z hz)).eq_of_nhds.symm)
      fun hz ↦ by simp [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hz (hsub h)) |>.eq_of_nhds])
  have h2 : ∫ z, g z * Δ f₁ z = ∫ z, Δ f₁ z * f₂ z := integral_congr_ae (Eventually.of_forall
    fun z ↦ (em (z ∈ ball (0 : ℂ) R)).elim
      (fun hz ↦ by dsimp only; rw [(hg_eq z hz).eq_of_nhds, mul_comm])
      fun hz ↦ by simp [notMem_tsupport_iff_eventuallyEq.mp
        (fun h ↦ hz (hsub (TauCeti.tsupport_laplacian_subset f₁ h))) |>.eq_of_nhds])
  have := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun _ _ ↦ hg_cd.contDiffAt) (hf₁.of_le one_le_two) hfc
  have := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun _ _ ↦ hf₁.contDiffAt) (hg_cd.of_le one_le_two) η.hasCompactSupport.mul_right
  have := integral_congr_ae (μ := volume)
    (Eventually.of_forall fun z ↦ real_inner_comm (gradient f₁ z) (gradient g z))
  rw [h1, ← h2]; linarith

private noncomputable def smoothHinge (ε t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition ((s - ε / 2) / ε)

private lemma smoothHinge_properties {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (smoothHinge ε) ∧ (∀ t, 0 ≤ deriv (deriv (smoothHinge ε)) t) ∧
    (∀ t ≤ ε / 2, smoothHinge ε t = 0) ∧
    (∀ t ≥ 3 * ε / 2, smoothHinge ε t = t - (3 * ε / 2 - smoothHinge ε (3 * ε / 2))) ∧
    (∀ t ≥ 0, 0 ≤ smoothHinge ε t ∧ 0 ≤ t - smoothHinge ε t ∧
      t - smoothHinge ε t ≤ 3 * ε / 2) := by
  let σ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - ε / 2) / ε); have hσ_cd : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hderiv : ∀ t, HasDerivAt (smoothHinge ε) (σ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hσ_cd.continuous.intervalIntegrable 0 t)
      (hσ_cd.continuous.stronglyMeasurableAtFilter _ _) hσ_cd.continuous.continuousAt
  have hderiv_eq : deriv (smoothHinge ε) = σ := funext fun t ↦ (hderiv t).deriv
  have haff : ∀ t ≥ 3 * ε / 2,
      smoothHinge ε t = t - (3 * ε / 2 - smoothHinge ε (3 * ε / 2)) := fun t ht ↦ by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hσ_cd.continuous.intervalIntegrable (μ := volume) 0 (3 * ε / 2))
      (hσ_cd.continuous.intervalIntegrable (μ := volume) (3 * ε / 2) t)
    have : ∫ s in (3 * ε / 2)..t, σ s = t - 3 * ε / 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦
          Real.smoothTransition.one_of_one_le
            ((one_le_div hε).mpr (by linarith [(uIcc_of_le ht ▸ hs).1])),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp [smoothHinge]; linarith
  have hnn : ∀ t ≥ 0, 0 ≤ smoothHinge ε t := fun t ht ↦ by
    simpa [smoothHinge] using intervalIntegral.integral_mono_on (μ := volume) ht
      intervalIntegrable_const (hσ_cd.continuous.intervalIntegrable (μ := volume) 0 t)
      (fun _ _ ↦ Real.smoothTransition.nonneg _)
  refine ⟨by rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
             exact ⟨fun t ↦ (hderiv t).differentiableAt, fun h ↦ by simp at h,
               hderiv_eq ▸ hσ_cd.of_le (by simp)⟩,
    fun t ↦ by rw [hderiv_eq]; exact Monotone.deriv_nonneg fun _ _ hab ↦
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hε.le),
    fun t ht ↦ by
      rw [smoothHinge, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
          have := (mem_uIcc.mp hs).elim (fun h ↦ h.2.trans ht) (fun h ↦ h.2.trans (by linarith))
          linarith) hε.le), intervalIntegral.integral_zero],
    haff, fun t ht ↦ ⟨hnn t ht, by
      have : smoothHinge ε t ≤ t := by
        simpa [smoothHinge] using intervalIntegral.integral_mono_on (μ := volume) ht
          (hσ_cd.continuous.intervalIntegrable (μ := volume) 0 t) intervalIntegrable_const
          (fun _ _ ↦ Real.smoothTransition.le_one _)
      linarith, (le_or_gt t (3 * ε / 2)).elim (fun _ ↦ by linarith [hnn t ht])
        (fun h ↦ by rw [haff t h.le]; linarith [hnn (3 * ε / 2) (by linarith)])⟩⟩

private lemma integral_eq_exteriorHarmonicMeasureInf_of_contDiff {K : Set ℂ}
    (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμ_supp : μ Kᶜ = 0)
    (hpot_cont : Continuous (planarLogPotential μ))
    {c : ℝ} (hconst : EqOn (planarLogPotential μ) (fun _ ↦ c) K)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ y, φ y ∂μ = ∫ y, φ y ∂exteriorHarmonicMeasureInf K hreg hKne := by
  have hK := hreg.isCompact; let g : ℂ → ℝ := fun z ↦ planarLogPotential μ z - c
  have hg_cont : Continuous g := hpot_cont.sub continuous_const
  have hg_harm : HarmonicOnNhd g Kᶜ :=
    (harmonicOnNhd_planarLogPotential hK hμ_supp).sub (harmonicOnNhd_const c)
  have hg_zero : ∀ z ∈ K, g z = 0 := fun z hz ↦ by simp [g, hconst hz]
  have hg_Kc : ∀ z : ℂ, 0 < g z → z ∈ Kᶜ := fun z hgz hKmem ↦ by linarith [hg_zero z hKmem]
  have hg_atTop : Tendsto g (cocompact ℂ) atTop :=
    (tendsto_planarLogPotential_atTop_cocompact hK hμ_supp
      (by rw [probReal_univ]; exact zero_lt_one)).atTop_add tendsto_const_nhds
  have hg_nonneg : ∀ z : ℂ, 0 ≤ g z := fun z ↦ (em (z ∈ K)).elim (fun h ↦ (hg_zero z h).ge)
    fun hzK ↦ by
      obtain ⟨R₂, hR₂⟩ := eventually_norm_ge_of_cocompact (hg_atTop.eventually_ge_atTop 0)
      exact le_of_harmonicOnNhd_compl_inter_ball hK hg_harm hg_cont.continuousOn 0
        (max R₂ (‖z‖ + 1)) ((by positivity : 0 < ‖z‖ + 1).trans_le (le_max_right R₂ _))
        (fun y hy ↦ (hg_zero y (frontier_compl_subset hK hy)).ge)
        (fun y hy ↦ hR₂ (hy.symm ▸ le_max_left _ _)) hzK (by linarith [le_max_right R₂ (‖z‖ + 1)])
  obtain ⟨u, hu_harm, hu_cont, hu_eq, hu_bdd, cu, hcu_lim⟩ :=
    exists_bounded_exteriorDirichlet hreg hKne hφ.continuous.continuousOn
  rw [integral_exteriorHarmonicMeasureInf_eq hreg hKne hφ.continuous.continuousOn hu_harm hu_cont
    (hu_bdd.subset (image_subset_range _ _)) hu_eq hcu_lim]
  obtain ⟨R₀, hR₀_pos, hKR₀⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨Bu, hBu⟩ := hu_bdd.exists_norm_le
  obtain ⟨v_inf, -, -, -, hv_lim, Cu, hCu_pos, R_u, -, hu_decay⟩ :=
    kelvinTransform_harmonic_extension hR₀_pos (hu_harm.mono (exterior_subset_compl hKR₀))
      ⟨Bu, fun z _ ↦ by simpa [Real.norm_eq_abs] using hBu (u z) (mem_range_self z)⟩
  rw [tendsto_nhds_unique hv_lim hcu_lim] at hu_decay; have hμR₀ : μ (closedBall (0 : ℂ) R₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (hKR₀.trans ball_subset_closedBall)) hμ_supp
  obtain ⟨Cχ, hCχ⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := ℂ)
  refine eq_of_abs_sub_le_two_mul fun δ hδ ↦ ?_
  obtain ⟨η, hη_pos, hη_close⟩ : ∃ η > 0, ∀ z : ℂ, 0 < g z → g z ≤ η → |u z - φ z| ≤ δ := by
    by_contra hnot; push Not at hnot
    choose z hz_pos hz_le hz_gt using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨Rg, hRg⟩ := eventually_norm_ge_of_cocompact (hg_atTop.eventually_gt_atTop 1)
    obtain ⟨z₀, -, a, ha_mono, ha_lim⟩ := (isCompact_closedBall (0 : ℂ) (max Rg 1)).tendsto_subseq
      fun n ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
        linarith [hRg ((le_max_left Rg 1).trans hgt.le),
          (hz_le n).trans (div_le_one_of_le₀ (by linarith) (by positivity))]
    have hgz₀ : g z₀ = 0 := le_antisymm (le_of_tendsto_of_tendsto'
      (hg_cont.continuousAt.tendsto.comp ha_lim)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp ha_mono.tendsto_atTop) fun n ↦ hz_le (a n))
      (hg_nonneg z₀)
    have hz_Kc : ∀ n, z (a n) ∈ Kᶜ := fun n ↦ hg_Kc _ (hz_pos (a n))
    have hz₀_cl : z₀ ∈ closure Kᶜ := mem_closure_of_tendsto ha_lim (Eventually.of_forall hz_Kc)
    have hz₀_fr : z₀ ∈ frontier Kᶜ := hK.isClosed.isOpen_compl.frontier_eq.symm ▸ ⟨hz₀_cl,
      fun hz₀Kc ↦ by
        have hU₀ := hK.isClosed.isOpen_compl.connectedComponentIn (x := z₀)
        have hconst0 := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn_of_isOpen hU₀
          (mem_connectedComponentIn hz₀Kc) isPreconnected_connectedComponentIn
          (hg_harm.mono (connectedComponentIn_subset Kᶜ z₀)) (fun w _ ↦ hgz₀.symm ▸ hg_nonneg w)
        obtain ⟨n, hn⟩ := (ha_lim.eventually (hU₀.mem_nhds (mem_connectedComponentIn hz₀Kc))).exists
        linarith [hz_pos (a n), (by simpa [hgz₀] using hconst0 hn : g (z (a n)) = 0)]⟩
    have hdiff_lim : Tendsto (fun n ↦ |u (z (a n)) - φ (z (a n))|) atTop (𝓝 0) := by
      simpa [hu_eq hz₀_fr] using (((hu_cont z₀ hz₀_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
          (Eventually.of_forall fun n ↦ subset_closure (hz_Kc n)))).sub
        (hφ.continuous.continuousAt.tendsto.comp ha_lim)).abs
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hdiff_lim).2 δ hδ).exists; linarith [hz_gt (a n)]
  have hΔφ_int := hφ.continuous_laplacian.abs.integrable_of_hasCompactSupport
    (μ := volume) hφc.laplacian.norm
  let Iφ : ℝ := ∫ z, |Δ φ z|; have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ ↦ abs_nonneg _
  let ε : ℝ := min (2 * η / 3) (2 * Real.pi * δ / (3 * (Iφ + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨hψ_cd, hψ_dd, hψ_zero, hψ_aff, hψ_gap⟩ := smoothHinge_properties hε_pos
  let aε : ℝ := 3 * ε / 2 - smoothHinge ε (3 * ε / 2)
  let hεf : ℂ → ℝ := fun z ↦ smoothHinge ε (g z)
  have hcd : ∀ {f : ℂ → ℝ} {t : ℝ}, (∀ z, g z < t → f =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ)) →
      (∀ z, t ≤ g z → ContDiffAt ℝ 2 f z) → ContDiff ℝ 2 f := fun {_ t} h0 h1 ↦
    contDiff_iff_contDiffAt.mpr fun z ↦ (em (g z < t)).elim
      (fun hz ↦ contDiffAt_const.congr_of_eventuallyEq (h0 z hz)) (fun hz ↦ h1 z (not_lt.mp hz))
  have hh_ev0 : ∀ z, g z < ε / 2 → hεf =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := fun z hz ↦ Eventually.mono
    ((isOpen_lt hg_cont continuous_const).mem_nhds hz) fun w hw ↦ hψ_zero (g w) hw.le
  have hh_cd : ContDiff ℝ 2 hεf :=
    hcd hh_ev0 fun z hz ↦ hψ_cd.contDiffAt.comp z (hg_harm z (hg_Kc z (by linarith))).1
  have hΔh_nn : ∀ z : ℂ, 0 ≤ Δ hεf z := fun z ↦ (em (g z < ε / 2)).elim
    (fun hz ↦ by simp [(laplacian_congr_nhds (hh_ev0 z hz)).eq_of_nhds])
    fun hz ↦ by
      have hz_Kc := hg_Kc z (by linarith [not_lt.mp hz]); change 0 ≤ Δ (smoothHinge ε ∘ g) z
      rw [(hψ_cd.contDiffAt (x := g z)).laplacian_comp (hg_harm z hz_Kc).1,
        (hg_harm z hz_Kc).2.eq_of_nhds, Pi.zero_apply, mul_zero, add_zero]
      exact mul_nonneg (hψ_dd (g z)) (sq_nonneg _)
  have hΔh_supp : ∀ z : ℂ, Δ hεf z ≠ 0 → ε / 2 ≤ g z ∧ g z ≤ 3 * ε / 2 := fun z hz ↦
    ⟨by by_contra hlt; exact hz (by
        simp [(laplacian_congr_nhds (hh_ev0 z (not_le.mp hlt))).eq_of_nhds]),
     by by_contra hgt; exact hz ((laplacian_congr_nhds (Eventually.mono
        ((isOpen_lt continuous_const hg_cont).mem_nhds (not_le.mp hgt)) fun w hw ↦
          hψ_aff (g w) hw.le)).eq_of_nhds.trans
        ((hg_harm.sub (harmonicOnNhd_const aε)) z (hg_Kc z (by linarith))).2.eq_of_nhds)⟩
  obtain ⟨Rε, hRε⟩ := eventually_norm_ge_of_cocompact (hg_atTop.eventually_gt_atTop (3 * ε / 2))
  let R_big : ℝ := max (max R₀ Rε) 1; have hR₀_le : R₀ ≤ R_big := (le_max_left R₀ Rε).trans
    (le_max_left _ 1)
  have hRε_le : Rε ≤ R_big := (le_max_right R₀ Rε).trans (le_max_left _ 1)
  have hΔh_cs : HasCompactSupport (Δ hεf) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) R_big) fun z hz ↦ by
      rw [mem_closedBall_zero_iff]; by_contra hgt
      linarith [(hΔh_supp z hz).2, hRε (hRε_le.trans (not_le.mp hgt).le)]
  have hmass : ∫ z, Δ hεf z = 2 * Real.pi := by
    obtain ⟨χ, hχ_cd, hχ_cs, hχ1, -, -, -, -⟩ := hCχ (R_big + 1)
      (by linarith [le_max_right (max R₀ Rε) 1])
    have hχ2 : ContDiff ℝ 2 χ := hχ_cd.of_le (by simp)
    calc ∫ z, Δ hεf z
        = ∫ z, χ z * Δ hεf z := integral_congr_ae (Eventually.of_forall fun z ↦ by
            by_cases hz : ‖z‖ < R_big + 1
            · simp [(hχ1 z hz).eq_of_nhds]
            · have : Δ hεf z = 0 := by
                by_contra hne; linarith [(hΔh_supp z hne).2, hRε (by linarith [not_lt.mp hz])]
              simp [this])
      _ = ∫ z, Δ χ z * hεf z := integral_mul_laplacian_eq_of_hasCompactSupport hχ2 hh_cd hχ_cs
      _ = ∫ z, Δ χ z * (planarLogPotential μ z - (c + aε)) :=
            integral_congr_ae (Eventually.of_forall fun z ↦ by
              by_cases hz : ‖z‖ < R_big + 1
              · simp [(laplacian_congr_nhds (hχ1 z hz)).eq_of_nhds, laplacian_const]
              · dsimp only; rw [show hεf z = g z - aε from hψ_aff (g z)
                  (hRε (by linarith [not_lt.mp hz])).le]; dsimp [g]; ring)
      _ = 2 * Real.pi := by
            rw [integral_mul_sub_cs hχ2.continuous_laplacian hpot_cont continuous_const
              hχ_cs.laplacian, integral_mul_const,
              integral_laplacian_mul_planarLogPotential hK hμ_supp hχ2 hχ_cs,
              TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hχ2 hχ_cs, zero_mul,
              sub_zero, integral_congr_ae (Eventually.mono (mem_ae_iff.mpr hμ_supp) fun y hy ↦
                (hχ1 y (by linarith [mem_ball_zero_iff.mp (hKR₀ hy)])).eq_of_nhds),
              integral_const, probReal_univ, smul_eq_mul]; ring
  let Θ : ℂ → ℝ := fun z ↦ Real.smoothTransition ((g z - ε / 8) / (ε / 8))
  have hΘ0 : ∀ z, g z < ε / 8 → Θ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := fun z hz ↦ Eventually.mono
    ((isOpen_lt hg_cont continuous_const).mem_nhds hz) fun w hw ↦
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hΘ_cd : ContDiff ℝ 2 Θ := hcd hΘ0 fun z hz ↦
    (((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).div_const (ε / 8))).contDiffAt).comp z
      (hg_harm z (hg_Kc z (by linarith))).1
  let uTilde : ℂ → ℝ := fun z ↦ Θ z * (u z - cu); have huTilde_cd : ContDiff ℝ 2 uTilde := hcd
    (fun z hz ↦ (hΘ0 z hz).mono fun _ hw ↦ by simp [uTilde, hw])
    (fun z hz ↦ hΘ_cd.contDiffAt.mul ((hu_harm z (hg_Kc z (by linarith))).1.sub contDiffAt_const))
  have huTilde_eq : ∀ z : ℂ, ε / 4 < g z → uTilde =ᶠ[𝓝 z] fun w ↦ u w - cu := fun z hz ↦
    Eventually.mono ((isOpen_lt continuous_const hg_cont).mem_nhds hz) fun w hw ↦ by
      simp [uTilde, Θ, Real.smoothTransition.one_of_one_le
        ((one_le_div (by positivity : 0 < ε / 8)).mpr (by linarith : ε / 8 ≤ g w - ε / 8))]
  have hu_int_zero : ∫ z, uTilde z * Δ hεf z = 0 := by
    suffices hsmall : ∀ γ > 0, |∫ z, uTilde z * Δ hεf z| < γ by
      by_contra hne; exact absurd (hsmall _ (abs_pos.mpr hne)) (lt_irrefl _)
    intro γ hγ; let V1 : ℝ := volume.real (closedBall (0 : ℂ) 1)
    let C1 : ℝ := (|Cχ| + 1) * Cu * 3; let Cg : ℝ := 2 + |c|; have hlim_log :
        Tendsto (fun R : ℝ ↦ 4 * V1 * C1 * (Real.log (2 * R) + Cg) / R) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ 2 * (Real.log (2 * R) / (2 * R))) atTop (𝓝 0) := by
        have hlt : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
        simpa using (hlt.comp (tendsto_id.const_mul_atTop zero_lt_two)).const_mul (2 : ℝ)
      simpa [mul_add, add_div, mul_div_assoc] using
        ((h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by field_simp [hR.ne'])).add
        (tendsto_const_nhds.div_atTop tendsto_id)).const_mul (4 * V1 * C1)
    obtain ⟨R, hR_gt, hR_lt⟩ := ((eventually_gt_atTop (max (max (max R_big R_u) (2 * R₀)) 2)).and
      ((tendsto_order.mp hlim_log).2 γ hγ)).exists
    simp only [max_lt_iff] at hR_gt; obtain ⟨⟨⟨hR_big_lt, hRu_lt⟩, h2R₀_lt⟩, h2_lt⟩ := hR_gt
    have hR_pos : 0 < R := by linarith
    obtain ⟨χ, hχ_cd, hχ_cs, hχ1, hχ0, hχ_grad, hχ_lap, -⟩ := hCχ R hR_pos
    let wR : ℂ → ℝ := fun z ↦ χ z * uTilde z
    rw [show ∫ z, uTilde z * Δ hεf z = ∫ z, wR z * Δ hεf z from integral_congr_ae
        (Eventually.of_forall fun z ↦ by
          by_cases hΔ0 : Δ hεf z = 0
          · simp [hΔ0]
          · have hz_lt : ‖z‖ < R := by
              by_contra hge; linarith [(hΔh_supp z hΔ0).2, hRε (by linarith [not_lt.mp hge])]
            dsimp [wR]; rw [(hχ1 z hz_lt).eq_of_nhds, one_mul]),
      integral_mul_laplacian_eq_of_hasCompactSupport
        ((hχ_cd.of_le (by simp)).mul huTilde_cd) hh_cd hχ_cs.mul_right]
    let M_ann : ℝ := C1 * (Real.log (2 * R) + Cg) / R ^ 3
    let dom : ℂ → ℝ := (closedBall (0 : ℂ) (2 * R)).indicator fun _ ↦ M_ann
    have hM_ann_nn : 0 ≤ M_ann := div_nonneg (mul_nonneg (by dsimp [C1]; positivity)
      (add_nonneg (Real.log_nonneg (by linarith)) (by dsimp [Cg]; linarith [abs_nonneg c])))
      (by positivity)
    let uc : ℂ → ℝ := u - fun _ : ℂ ↦ cu; have hΔuc : ∀ z ∈ Kᶜ, Δ uc z = 0 := fun z hz ↦ by
      simpa [uc] using ((hu_harm.sub (harmonicOnNhd_const cu)) z hz).2.eq_of_nhds
    refine (abs_integral_le_of_abs_le (g := dom)
      ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall) (Eventually.of_forall fun z ↦ ?_)).trans_lt ?_
    · have hdom_nn : 0 ≤ dom z := indicator_nonneg (fun _ _ ↦ hM_ann_nn) z
      by_cases hgz : g z < ε / 2
      · rw [show hεf z = 0 from hψ_zero (g z) hgz.le, mul_zero, abs_zero]; exact hdom_nn
      by_cases hz_in : ‖z‖ < R
      · have hev : wR =ᶠ[𝓝 z] uc := (hχ1 z hz_in).and (huTilde_eq z (by linarith)) |>.mono
          fun _ ⟨h1, h2⟩ ↦ by simp [wR, uc, h1, h2]
        rw [(laplacian_congr_nhds hev).eq_of_nhds, hΔuc z (hg_Kc z (by linarith)),
          zero_mul, abs_zero]; exact hdom_nn
      by_cases hz_out : 2 * R < ‖z‖
      · change |Δ wR z * hεf z| ≤ dom z
        simp [(laplacian_congr_nhds
                ((hχ0 z hz_out).mono fun _ hy ↦ by simp [wR, hy] :
                  wR =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ))).eq_of_nhds,
          hdom_nn]
      have hR_le_z := not_lt.mp hz_in; have hz_le_2R := not_lt.mp hz_out
      have hz_Kc := hg_Kc z (by linarith)
      rw [show dom z = M_ann from indicator_of_mem (mem_closedBall_zero_iff.mpr hz_le_2R) _]
      have hΔ_exp : Δ wR z = (u z - cu) * Δ χ z + 2 * inner ℝ (gradient χ z) (gradient uc z) := by
        rw [(laplacian_congr_nhds ((huTilde_eq z (by linarith)).mono fun _ hy ↦ by
              simp [wR, uc, hy] : wR =ᶠ[𝓝 z] fun y ↦ χ y * uc y)).eq_of_nhds,
          (hχ_cd.of_le (by simp)).contDiffAt.laplacian_fun_mul (g := uc)
            ((hu_harm z hz_Kc).1.sub contDiffAt_const), hΔuc z hz_Kc, mul_zero, zero_add, add_comm]
        rfl
      obtain ⟨hu_val, hu_fd⟩ := hu_decay z (hRu_lt.le.trans hR_le_z)
      have hΔw_le : |Δ wR z| ≤ C1 / R ^ 3 := by
        have hgrad_u : ‖gradient uc z‖ ≤ Cu / R ^ 2 := by
          rw [gradient, LinearIsometryEquiv.norm_map, show uc = fun y ↦ u y - cu from rfl,
            fderiv_sub_const]
          exact hu_fd.trans (div_le_div_of_nonneg_left hCu_pos.le (by positivity)
            (sq_le_sq' (by linarith) hR_le_z))
        have hgrad_χ : ‖gradient χ z‖ ≤ |Cχ| / R := by
          rw [gradient, LinearIsometryEquiv.norm_map]
          exact (hχ_grad z).trans (div_le_div_of_nonneg_right (le_abs_self Cχ) hR_pos.le)
        have ht1 : |(u z - cu) * Δ χ z| ≤ (|Cχ| * Cu) / R ^ 3 := by
          rw [abs_mul]; exact (mul_le_mul (hu_val.trans (div_le_div_of_nonneg_left hCu_pos.le
            hR_pos hR_le_z)) ((Real.norm_eq_abs _ ▸ hχ_lap z).trans (div_le_div_of_nonneg_right
              (le_abs_self Cχ) (sq_nonneg R))) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have ht2 : |2 * inner ℝ (gradient χ z) (gradient uc z)| ≤ 2 * (|Cχ| * Cu) / R ^ 3 := by
          rw [abs_mul, abs_of_pos zero_lt_two]
          exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul hgrad_χ hgrad_u (norm_nonneg _) (by positivity))) zero_le_two).trans_eq
            (by ring)
        rw [hΔ_exp]; exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans (by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by dsimp [C1]; nlinarith)
            (by positivity)))
      have hh_le : |hεf z| ≤ Real.log (2 * R) + Cg := by
        have hgap := hψ_gap (g z) (hg_nonneg z); have hpot_far :=
          abs_planarLogPotential_sub_mul_log_norm_le hR₀_pos hμR₀ (h2R₀_lt.le.trans hR_le_z)
        rw [probReal_univ, one_mul] at hpot_far
        have := (div_le_one (hR_pos.trans_le hR_le_z)).mpr (h2R₀_lt.le.trans hR_le_z)
        rw [abs_of_nonneg hgap.1]; dsimp [g, Cg] at *
        linarith [(abs_le.mp hpot_far).2, neg_abs_le c, hgap.2.1,
          Real.log_le_log (hR_pos.trans_le hR_le_z) hz_le_2R]
      rw [abs_mul]; exact (mul_le_mul hΔw_le hh_le (abs_nonneg _)
        (by dsimp [C1]; positivity)).trans_eq (by dsimp [M_ann]; ring)
    · rwa [integral_indicator_const _ measurableSet_closedBall,
        Measure.addHaar_real_closedBall' volume _ (by positivity), finrank_real_complex,
        smul_eq_mul, show (2 * R) ^ 2 * V1 * M_ann = 4 * V1 * C1 * (Real.log (2 * R) + Cg) / R by
          dsimp [V1, M_ann]; field_simp [hR_pos.ne']; ring]
  have hdiff_uφ : |∫ z, (φ z - cu) * Δ hεf z| ≤ 2 * Real.pi * δ := by
    rw [show ∫ z, (φ z - cu) * Δ hεf z = ∫ z, ((φ z - cu) - uTilde z) * Δ hεf z by
      rw [integral_sub_mul_cs (f₁ := fun z ↦ φ z - cu) (hφ.continuous.sub continuous_const)
        huTilde_cd.continuous hh_cd.continuous_laplacian hΔh_cs, hu_int_zero, sub_zero]]
    refine (abs_integral_le_of_abs_le (g := fun z ↦ δ * Δ hεf z)
      ((continuous_const.mul hh_cd.continuous_laplacian).integrable_of_hasCompactSupport
        hΔh_cs.mul_left) (Eventually.of_forall fun z ↦ by
        rw [abs_mul, abs_of_nonneg (hΔh_nn z)]; by_cases hΔ0 : Δ hεf z = 0
        · simp [hΔ0]
        · have hbd := hΔh_supp z hΔ0; have : ε ≤ 2 * η / 3 := min_le_left _ _
          rw [(huTilde_eq z (by linarith)).eq_of_nhds,
            show φ z - cu - (u z - cu) = φ z - u z by ring, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right
            (hη_close z (by linarith) (hbd.2.trans (by linarith))) (hΔh_nn z))).trans_eq ?_
    rw [integral_const_mul, hmass]; ring
  have hφ_eval :
      |(∫ z, (φ z - cu) * Δ hεf z) - 2 * Real.pi * (∫ y, φ y ∂μ - cu)| ≤ 2 * Real.pi * δ := by
    have hsplit : ∫ z, (φ z - cu) * Δ hεf z = (∫ z, Δ φ z * hεf z) - 2 * Real.pi * cu := by
      rw [integral_sub_mul_cs hφ.continuous continuous_const hh_cd.continuous_laplacian hΔh_cs,
        integral_const_mul, hmass, integral_mul_laplacian_eq_of_hasCompactSupport hφ hh_cd hφc,
        mul_comm cu]
    have hpot_id : ∫ z, Δ φ z * g z = 2 * Real.pi * ∫ y, φ y ∂μ := by
      rw [integral_mul_sub_cs hφ.continuous_laplacian hpot_cont continuous_const hφc.laplacian,
        integral_laplacian_mul_planarLogPotential hK hμ_supp hφ hφc, integral_mul_const,
        TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hφ hφc, zero_mul, sub_zero]
    rw [show (∫ z, (φ z - cu) * Δ hεf z) - 2 * Real.pi * (∫ y, φ y ∂μ - cu) =
        ∫ z, Δ φ z * (hεf z - g z) by
      rw [hsplit, integral_mul_sub_cs hφ.continuous_laplacian hh_cd.continuous hg_cont
        hφc.laplacian, hpot_id]; ring]
    refine (abs_integral_le_of_abs_le (hΔφ_int.const_mul _) (Eventually.of_forall fun z ↦ by
      have hgap := hψ_gap (g z) (hg_nonneg z)
      rw [abs_mul, mul_comm, abs_sub_comm, abs_of_nonneg hgap.2.1]
      exact mul_le_mul_of_nonneg_right hgap.2.2 (abs_nonneg _))).trans ?_
    rw [integral_const_mul]; have := (le_div_iff₀ (by linarith : 0 < 3 * (Iφ + 1))).mp
      (min_le_right (2 * η / 3) (2 * Real.pi * δ / (3 * (Iφ + 1))))
    dsimp [ε] at *; nlinarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine le_of_mul_le_mul_left ?_ h2pi_pos
  have htri := abs_sub_le (2 * Real.pi * (∫ y, φ y ∂μ - cu)) (∫ z, (φ z - cu) * Δ hεf z) 0
  simp only [sub_zero] at htri; rw [abs_sub_comm (2 * Real.pi * (∫ y, φ y ∂μ - cu))] at htri
  rw [abs_mul, abs_of_pos h2pi_pos] at htri; linarith

/-- **Equilibrium measure identification**: if `K ⊆ ℂ` is a nonempty Dirichlet-regular compact set
and `μ` is a probability measure supported on `K` whose logarithmic potential is globally
continuous on `ℂ` and constant on `K`, then `μ` equals the exterior harmonic measure at infinity
`exteriorHarmonicMeasureInf K hreg hKne`. -/
theorem exteriorHarmonicMeasureInf_eq_of_planarLogPotential_eqOn {K : Set ℂ}
    (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμ_supp : μ Kᶜ = 0)
    (hpot_cont : Continuous (planarLogPotential μ))
    (hconst : ∃ c : ℝ, EqOn (planarLogPotential μ) (fun _ ↦ c) K) :
    μ = exteriorHarmonicMeasureInf K hreg hKne := by
  obtain ⟨c, hc⟩ := hconst; have := isProbabilityMeasure_exteriorHarmonicMeasureInf K hreg hKne
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
    eq_of_abs_sub_le_two_mul fun δ hδ ↦ ?_
  obtain ⟨R, hR_pos, hKR⟩ := hreg.isCompact.isBounded.subset_ball_lt 0 0
  let bump : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR_pos, by linarith⟩
  let f₁ : ℂ → ℝ := fun z ↦ bump z * f z; have hf₁_eq : EqOn f₁ f K := fun z hz ↦ by
    simp [f₁, bump.one_of_mem_closedBall (ball_subset_closedBall (hKR hz))]
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp
    (ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℂ)) one_pos)
      (bump.hasCompactSupport.mul_right.uniformContinuous_of_continuous
        (bump.continuous.mul f.continuous))) δ hδ).exists
  let ρ : ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (c := (0 : ℂ)) one_pos n
  let φ : ℂ → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₁
  have hφ_cd : ContDiff ℝ 2 φ :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ.contDiff_normed (n := (2 : ℕ∞))) (bump.continuous.mul f.continuous).locallyIntegrable
  have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : ℂ) ρ.rOut).add bump.hasCompactSupport.mul_right)
    ((subset_tsupport φ).trans ρ.tsupport_normed_convolution_subset)
  have hdiff : ∀ (ν : Measure ℂ) [IsProbabilityMeasure ν], ν Kᶜ = 0 →
      |∫ z, f z ∂ν - ∫ z, φ z ∂ν| ≤ δ := fun ν _ hν_supp ↦ by
    obtain ⟨M, hM⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
    rw [← integral_sub (f.integrable ν)
      (Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable M (Eventually.of_forall hM))]
    exact (abs_integral_le_of_abs_le (integrable_const δ)
      (Eventually.mono (mem_ae_iff.mpr hν_supp) fun z hz ↦ by
        rw [← hf₁_eq hz, ← Real.dist_eq]; exact (hn z).le)).trans_eq (by simp)
  have h1 := hdiff μ hμ_supp; rw [integral_eq_exteriorHarmonicMeasureInf_of_contDiff
    hreg hKne hμ_supp hpot_cont hc hφ_cd hφ_cs] at h1
  have h2 := hdiff _ (exteriorHarmonicMeasureInf_compl_eq_zero K hreg hKne)
  have htri := abs_sub_le (∫ z, f z ∂μ) (∫ z, φ z ∂exteriorHarmonicMeasureInf K hreg hKne)
    (∫ z, f z ∂exteriorHarmonicMeasureInf K hreg hKne)
  rw [abs_sub_comm (∫ z, φ z ∂exteriorHarmonicMeasureInf K hreg hKne)] at htri; linarith

end Complex

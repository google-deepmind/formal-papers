/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesBoundaryIntegral.LorentzReciprocal

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Interior Somigliana Boundary Integral Representation in Three Dimensions

This module establishes the interior Somigliana boundary integral representation for classical
homogeneous Stokes flows with $C^1$ pressure on bounded $C^{2,0}$ domains
$\Omega \subset \mathbb{R}^3$:
$$\mu^{-1}\,\mathcal{S}_\Omega[\sigma(u, p)\,\nu_\Omega](y) + \mathcal{D}_\Omega[u](y)
= \frac{c_\Omega(y)}{8\pi}\,u(y) \qquad (y \in \mathbb{R}^3),$$
together with smooth radial shell cutoff approximations around the Stokeslet pole $y$ used in both
interior and exterior Somigliana representations.

## Main declarations

* `TauCeti.PDE.somiglianaShellCutoff`, `contDiff_somiglianaShellCutoff`,
  `somiglianaShellCutoff_eq_one_of_ge`, `contDiffOn_cutoff_smul_compl_singleton`,
  `tendsto_integral_somiglianaShellCutoff_frontier`,
  `tendsto_integral_cutoff_stresslet_frontier`, `surfaceMeasure_ball_three`,
  `isHomogeneousStokesOn_stokeslet_sub`, `contDiffOn_stokesletPress_sub`,
  `integral_set_pointwiseDiv_cutoff_W0_eq`, `somigliana_cutoff_tendsto_of_stresslet_tendsto`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.somigliana_interior`.

## References

* J. Thomas Beale, Christina Jones, Jillian Reale, Svetlana Tlupova, *A Novel Regularization for
  Higher Accuracy in the Solution of 3D Stokes Flow*, arXiv:2108.13330 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace

/-- Shifted fundamental Stokeslet solution $(v(w), q(w))$ centered at $y \in \mathbb{R}^3$ solves
the homogeneous Stokes equations on $\{y\}^c$. -/
theorem isHomogeneousStokesOn_stokeslet_sub {μ : ℝ} (hμ : 0 < μ)
    (b y : EuclideanSpace ℝ (Fin 3)) :
    IsHomogeneousStokesOn ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) μ
      (fun w ↦ stokesletVel 3 μ b (w - y)) (fun w ↦ stokesletPress 3 b (w - y)) := by
  have h0 : IsClassicalStokesSolutionOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) μ 0
      (stokesletVel 3 μ b) (stokesletPress 3 b) :=
    isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stokeslet (by norm_num : 3 ≤ 3) hμ b)
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨(h0.contDiffOn_vel.comp (contDiff_id.sub contDiff_const).contDiffOn fun z hz ↦
      sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)).of_le le_rfl,
    h0.differentiableOn_press.comp (differentiable_id.sub_const y).differentiableOn fun z hz ↦
      sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz), ?_, ?_⟩
  · intro z hz
    have hsub : z - y ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)
    have hfd : HasFDerivAt (stokesletVel 3 μ b ∘ fun w ↦ w - y)
        ((fderiv ℝ (stokesletVel 3 μ b) (z - y)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) z :=
      ((h0.contDiffOn_vel.contDiffAt (isOpen_compl_singleton.mem_nhds hsub)).differentiableAt
        (by norm_num)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
    change pointwiseDiv (stokesletVel 3 μ b ∘ fun w ↦ w - y) z = 0
    rw [pointwiseDiv_apply, hfd.fderiv, ContinuousLinearMap.comp_id, ← pointwiseDiv_apply]
    exact h0.pointwiseDiv_eq_zero hsub
  · intro z hz
    have hsub : z - y ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)
    have hq_d : DifferentiableAt ℝ (stokesletPress 3 b) (z - y) :=
      h0.differentiableOn_press.differentiableAt (isOpen_compl_singleton.mem_nhds hsub)
    have hlap : Δ (fun w ↦ stokesletVel 3 μ b (w - y)) z = Δ (stokesletVel 3 μ b) (z - y) := by
      have hcomp : (fun w ↦ stokesletVel 3 μ b (w - y)) =
          fun w ↦ stokesletVel 3 μ b (w + (-y)) := funext fun w ↦ by rw [sub_eq_add_neg]
      rw [hcomp, TauCeti.laplacian_comp_add_right]; simp [sub_eq_add_neg]
    have hgrad : ∇ (fun w ↦ stokesletPress 3 b (w - y)) z = ∇ (stokesletPress 3 b) (z - y) := by
      rw [← (toDual ℝ _).injective.eq_iff, toDual_gradient, toDual_gradient]
      have hfd : HasFDerivAt (stokesletPress 3 b ∘ fun w ↦ w - y)
          ((fderiv ℝ (stokesletPress 3 b) (z - y)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) z :=
        hq_d.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
      change fderiv ℝ (stokesletPress 3 b ∘ fun w ↦ w - y) z = _
      rw [hfd.fderiv, ContinuousLinearMap.comp_id]
    rw [stokesResidual_def, hlap, hgrad, ← stokesResidual_def]; exact h0.stokesResidual_eq hsub

/-- $C^1$ regularity of the shifted fundamental Stokeslet pressure on $\{y\}^c$. -/
theorem contDiffOn_stokesletPress_sub (b y : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ 1 (fun w ↦ stokesletPress 3 b (w - y))
      ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
  ((contDiffOn_stokesletPress 3 b).comp (contDiff_id.sub contDiff_const).contDiffOn
    fun z hz ↦ sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)).of_le (by simp)

private def somiglianaBumpUnit : ContDiffBump (0 : ℝ) := ⟨1, 4, zero_lt_one, by norm_num⟩

/-- Smooth radial shell cutoff $\eta_\varepsilon(x) \in [0, 1]$ vanishing on $\overline{B(y,
\varepsilon)}$ and identically equal to $1$ for $\|x - y\| \ge 2\varepsilon$. -/
def somiglianaShellCutoff (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - somiglianaBumpUnit (ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)

/-- Smoothness ($C^\infty$) of `somiglianaShellCutoff y ε`. -/
theorem contDiff_somiglianaShellCutoff (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    ContDiff ℝ ∞ (somiglianaShellCutoff y ε) :=
  contDiff_const.sub (somiglianaBumpUnit.contDiff.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))

private lemma somiglianaShellCutoff_nonneg (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ somiglianaShellCutoff y ε x := by
  dsimp [somiglianaShellCutoff]; linarith [somiglianaBumpUnit.le_one (x := ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)]

private lemma somiglianaShellCutoff_le_one (y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : somiglianaShellCutoff y ε x ≤ 1 := by
  dsimp [somiglianaShellCutoff]; linarith [somiglianaBumpUnit.nonneg (x := ε⁻¹ ^ 2 * ‖x - y‖ ^ 2)]

private lemma somiglianaShellCutoff_eq_zero_of_le {y x : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hε : 0 < ε) (hx : ‖x - y‖ ≤ ε) : somiglianaShellCutoff y ε x = 0 := by
  dsimp [somiglianaShellCutoff]
  have hmem : ε⁻¹ ^ 2 * ‖x - y‖ ^ 2 ∈ closedBall (0 : ℝ) somiglianaBumpUnit.rIn := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hm := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hε.le).mpr hx) (sq_nonneg ε⁻¹)
    have hc : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by field_simp
    change ε⁻¹ ^ 2 * ‖x - y‖ ^ 2 ≤ 1; linarith
  rw [somiglianaBumpUnit.one_of_mem_closedBall hmem, sub_self]

/-- Outside $B(y, 2\varepsilon)$, `somiglianaShellCutoff y ε x = 1`. -/
theorem somiglianaShellCutoff_eq_one_of_ge {y x : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hε : 0 < ε) (hx : 2 * ε ≤ ‖x - y‖) : somiglianaShellCutoff y ε x = 1 := by
  dsimp [somiglianaShellCutoff]
  have hge : somiglianaBumpUnit.rOut ≤ dist (ε⁻¹ ^ 2 * ‖x - y‖ ^ 2) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hm := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity : 0 ≤ 2 * ε) (norm_nonneg _)).mpr hx) (sq_nonneg ε⁻¹)
    have hc : ε⁻¹ ^ 2 * (2 * ε) ^ 2 = 4 := by field_simp; ring
    change 4 ≤ ε⁻¹ ^ 2 * ‖x - y‖ ^ 2; linarith
  rw [somiglianaBumpUnit.zero_of_le_dist hge, sub_zero]

/-- Multiplying a $C^1(U \setminus \{y\})$ vector field by `somiglianaShellCutoff y ε` extends it
to a $C^1(U)$ vector field across the pole $y$. -/
theorem contDiffOn_cutoff_smul_compl_singleton {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {y : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 < ε)
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiffOn ℝ 1 G (U \ {y})) :
    ContDiffOn ℝ 1 (fun z ↦ somiglianaShellCutoff y ε z • G z) U := by
  intro z hzU
  rcases eq_or_ne z y with rfl | hzy
  · refine ((contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [ball_mem_nhds z hε] with w hw
    rw [mem_ball, dist_eq_norm] at hw; simp [somiglianaShellCutoff_eq_zero_of_le hε hw.le]
  · exact (((contDiff_somiglianaShellCutoff y ε).of_le (by simp)).contDiffAt.smul
      (hG.contDiffAt ((hU.sdiff isClosed_singleton).mem_nhds
        ⟨hzU, mem_compl_singleton_iff.mpr hzy⟩))).contDiffWithinAt

private lemma euclideanHausdorffMeasure_two_singleton_pole (y : EuclideanSpace ℝ (Fin 3)) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) {y} = 0 :=
  (Measure.euclideanHausdorffMeasure_zero_or_top (by norm_num : 0 < 2) {y}).resolve_right
    (by simp [Measure.euclideanHausdorffMeasure_zero])

/-- Dominated convergence for the boundary flux of `somiglianaShellCutoff y (ε m) • g` as
$\varepsilon_m \to 0^+$. -/
theorem tendsto_integral_somiglianaShellCutoff_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg_int : Integrable (fun x ↦ ⟪g x, domainOutwardUnitNormal Ω x⟫_ℝ)
      (euclideanSurfaceMeasure Ω))
    (y : EuclideanSpace ℝ (Fin 3)) {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, ⟪somiglianaShellCutoff y (ε m) x • g x, domainOutwardUnitNormal Ω x⟫_ℝ
      ∂(euclideanSurfaceMeasure Ω)) atTop
      (𝓝 (∫ x, ⟪g x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω))) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖⟪g x, domainOutwardUnitNormal Ω x⟫_ℝ‖)
    (fun m ↦ ((contDiff_somiglianaShellCutoff y (ε m)).continuous.aestronglyMeasurable.mul
      hg_int.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ by simp [real_inner_smul_left]))
    hg_int.norm (fun m ↦ Eventually.of_forall fun x ↦ by
      simp only [real_inner_smul_left, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (somiglianaShellCutoff_nonneg y (ε m) x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (somiglianaShellCutoff_le_one y (ε m) x)) ?_
  rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂μHE[2], x ≠ y := by
    rw [ae_iff]; simpa using euclideanHausdorffMeasure_two_singleton_pole y
  filter_upwards [hne] with x hxy _
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hev : ∀ᶠ m in atTop, 2 * ε m ≤ ‖x - y‖ :=
    (hε_tend.const_mul 2).eventually_le_const (by linarith)
  have hlim_cut : Tendsto (fun m ↦ somiglianaShellCutoff y (ε m) x) atTop (𝓝 1) :=
    tendsto_const_nhds.congr'
      (hev.mono fun m hm ↦ (somiglianaShellCutoff_eq_one_of_ge (hε_pos m) hm).symm)
  simpa [real_inner_smul_left] using hlim_cut.mul_const ⟪g x, domainOutwardUnitNormal Ω x⟫_ℝ

/-- Limit of the cutoff boundary stresslet integral as $\varepsilon_m \to 0^+$. -/
theorem tendsto_integral_cutoff_stresslet_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, ⟪somiglianaShellCutoff y (ε m) x • stressletColVec y i j x,
        domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) atTop
      (𝓝 (stokesSolidAngleWeight Ω y * (if i = j then 1 else 0))) := by
  rw [← hΩ.integral_stresslet_eq_solidAngleWeight y i j]
  by_cases hy_fr : y ∈ frontier Ω
  · exact tendsto_integral_somiglianaShellCutoff_frontier
      (hΩ.integrable_stresslet_frontier hy_fr i j) y hε_pos hε_tend
  · obtain ⟨δ, hδ, hball_disj⟩ := Metric.mem_nhds_iff.mp
      (isClosed_frontier.isOpen_compl.mem_nhds hy_fr)
    refine tendsto_const_nhds.congr' ?_
    have h2ε : Tendsto (fun m ↦ 2 * ε m) atTop (𝓝 0) := by
      simpa using hε_tend.const_mul 2
    have hev_lt : ∀ᶠ m in atTop, 2 * ε m < δ := h2ε.eventually_lt_const hδ
    filter_upwards [hev_lt] with m hm
    rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    have hx_not_ball : x ∉ ball y δ := fun hxb ↦ hball_disj hxb hx
    rw [mem_ball, dist_eq_norm, not_lt] at hx_not_ball
    simp [somiglianaShellCutoff_eq_one_of_ge (hε_pos m) (by linarith)]

/-- Surface area $4\pi R^2$ of a three-dimensional Euclidean sphere of radius $R > 0$. -/
theorem surfaceMeasure_ball_three (y : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    (euclideanSurfaceMeasure (ball y R)).real univ = 4 * Real.pi * R ^ 2 := by
  have hΩ := isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 3) le_rfl le_rfl zero_le_one hR y
  have hdiv : ∀ x, pointwiseDiv (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - y) x = 3 := fun x ↦ by
    have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
    rw [pointwiseDiv_apply, hfd.fderiv]; simp [LinearMap.trace_id]
  have hgg := hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open
    (F := fun z : EuclideanSpace ℝ (Fin 3) ↦ z - y) isOpen_univ (subset_univ _)
    (contDiff_id.sub contDiff_const).contDiffOn
  simp_rw [hdiv] at hgg
  rw [setIntegral_const, smul_eq_mul, EuclideanSpace.volume_real_ball_fin_three y hR.le] at hgg
  have hbdy : ∫ x, ⟪x - y, domainOutwardUnitNormal (ball y R) x⟫_ℝ
      ∂(euclideanSurfaceMeasure (ball y R)) =
      R * (euclideanSurfaceMeasure (ball y R)).real univ := by
    have hcongr : ∫ x, ⟪x - y, domainOutwardUnitNormal (ball y R) x⟫_ℝ
        ∂(euclideanSurfaceMeasure (ball y R)) =
        ∫ _, R ∂(euclideanSurfaceMeasure (ball y R)) := by
      rw [euclideanSurfaceMeasure_def, show (3 : ℕ) - 1 = 2 by norm_num]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
      rw [frontier_ball y hR.ne'] at hx
      rw [domainOutwardUnitNormal_ball (by norm_num : 2 ≤ 3) hR y hx]
      have hnorm : ‖x - y‖ = R := by rwa [mem_sphere, dist_eq_norm] at hx
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
      have hR0 : R ≠ 0 := hR.ne'; field_simp
    rw [hcongr, integral_const, smul_eq_mul, mul_comm]
  rw [hbdy] at hgg; have hR0 : R ≠ 0 := hR.ne'; field_simp at hgg ⊢; linarith

/-- Expansion of the volume integral of $\mathrm{div}(\eta_\varepsilon W_0)$ into a sum over the
three stresslet columns. -/
theorem integral_set_pointwiseDiv_cutoff_W0_eq
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB_meas : MeasurableSet B)
    (hB_bdd : Bornology.IsBounded B)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y ε z •
        ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)) x =
      (8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
        ∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y ε z •
          stressletColVec y i j z) x := by
  have hcd_j : ∀ j : Fin 3, ContDiff ℝ 1
      (fun z ↦ somiglianaShellCutoff y ε z • stressletColVec y i j z) := fun j ↦
    contDiffOn_univ.mp (contDiffOn_cutoff_smul_compl_singleton isOpen_univ hε
      (compl_eq_univ_sdiff (s := ({y} : Set (EuclideanSpace ℝ (Fin 3)))) ▸
        (contDiffOn_stressletColVec y i j).of_le (by simp)))
  have hfn : (fun z ↦ somiglianaShellCutoff y ε z •
      ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)) =
      fun z ↦ (8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j •
        (somiglianaShellCutoff y ε z • stressletColVec y i j z) := by
    funext z; rw [smul_comm, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _)
  have hdiv_fn : ∀ z, pointwiseDiv (fun w ↦ somiglianaShellCutoff y ε w •
      ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j w)) z =
      (8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
        pointwiseDiv (fun w ↦ somiglianaShellCutoff y ε w • stressletColVec y i j w) z := by
    intro z
    let L_j : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun j ↦
      (u y).ofLp j • fderiv ℝ (fun w ↦ somiglianaShellCutoff y ε w • stressletColVec y i j w) z
    have hfd_sum : HasFDerivAt (fun w ↦ somiglianaShellCutoff y ε w •
        ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j w))
        ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, L_j j) z := by
      rw [hfn]
      exact (HasFDerivAt.fun_sum fun j _ ↦
        ((hcd_j j).differentiable one_ne_zero z).hasFDerivAt.const_smul
          ((u y).ofLp j)).const_smul (8 * Real.pi)⁻¹
    rw [pointwiseDiv_apply, hfd_sum.fderiv, ContinuousLinearMap.toLinearMap_smul, map_smul,
      smul_eq_mul]; congr 1
    have hlin : (∑ j : Fin 3, L_j j).toLinearMap = ∑ j : Fin 3, (L_j j).toLinearMap := by
      ext w; simp
    rw [hlin, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [L_j, smul_eq_mul]
  have hint_j : ∀ j : Fin 3, IntegrableOn
      (fun z ↦ (u y).ofLp j *
        pointwiseDiv (fun w ↦ somiglianaShellCutoff y ε w • stressletColVec y i j w) z) B :=
    fun j ↦ ((((continuousOn_pointwiseDiv isOpen_univ (hcd_j j).contDiffOn).mono
      (subset_univ (closure B))).integrableOn_compact
      hB_bdd.isCompact_closure).mono_set subset_closure).const_mul _
  rw [setIntegral_congr_fun hB_meas fun z _ ↦ hdiv_fn z,
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)

private lemma lorentzReciprocalFlux_stokeslet_sub_stresslet_ofLp_apply {μ : ℝ} (hμ : μ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) {y z : EuclideanSpace ℝ (Fin 3)} (hzy : z ≠ y)
    (i k : Fin 3) :
    (lorentzReciprocalFlux μ u
        (fun w ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (w - y))
        p (fun w ↦ stokesletPress 3 (EuclideanSpace.single i 1) (w - y)) z -
      ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)).ofLp k =
      (∑ j : Fin 3, newtonianCauchyStress μ u p z j k *
        ((8 * Real.pi * μ)⁻¹ * stokesletMatrix y z i j)) +
        (8 * Real.pi)⁻¹ * ∑ j : Fin 3, ((u z).ofLp j - (u y).ofLp j) *
          stressletTensor y z i j k := by
  change (lorentzReciprocalFlux μ u
        (fun w ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (w - y))
        p (fun w ↦ stokesletPress 3 (EuclideanSpace.single i 1) (w - y)) z).ofLp k -
      (8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j * (stressletColVec y i j z).ofLp k = _
  rw [lorentzReciprocalFlux_ofLp_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ ↦ ?_
  rw [stokesletVel_single_ofLp_apply hμ y z i, newtonianCauchyStress_stokeslet_single hμ hzy i,
    stressletColVec_ofLp_apply]
  ring

private lemma somigliana_remainder_bound
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (y : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (hball_sub : closedBall y r ⊆ U)
    {μ : ℝ} (hμ : 0 < μ)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsHomogeneousStokesOn U μ u p) (hp : ContDiffOn ℝ 1 p U) (i : Fin 3) :
    ∃ C_W ≥ 0, ∀ z ∈ closedBall y r, z ≠ y →
      ‖lorentzReciprocalFlux μ u
          (fun w ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (w - y))
          p (fun w ↦ stokesletPress 3 (EuclideanSpace.single i 1) (w - y)) z -
        ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)‖ ≤
      C_W / ‖z - y‖ := by
  have hu' : IsClassicalStokesSolutionOn U μ 0 u p := isHomogeneousStokesOn_iff.mp hu
  have hK_cb : IsCompact (closedBall y r) := isCompact_closedBall y r
  obtain ⟨B_fd, hB_fd⟩ := hK_cb.exists_bound_of_continuousOn
    ((hu'.contDiffOn_vel.fderiv_of_isOpen hU (m := 1)
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn.mono hball_sub)
  let L_u : ℝ≥0 := ⟨max B_fd 0, le_max_right _ _⟩
  have hLu : LipschitzOnWith L_u u (closedBall y r) :=
    (convex_closedBall y r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hu'.contDiffOn_vel.contDiffAt (hU.mem_nhds (hball_sub hz))).differentiableAt
        (by norm_num))
      (fun z hz ↦ NNReal.coe_le_coe.mp ((hB_fd z hz).trans (le_max_left _ _)))
  choose B_σ hB_σ using fun j k : Fin 3 ↦ hK_cb.exists_bound_of_continuousOn
    ((contDiffOn_newtonianCauchyStress hU μ hu'.contDiffOn_vel hp j k).continuousOn.mono hball_sub)
  obtain ⟨M_σ, hMσ_nn, hMσ⟩ : ∃ M_σ ≥ 0, ∀ j k : Fin 3, ∀ z ∈ closedBall y r,
      |newtonianCauchyStress μ u p z j k| ≤ M_σ :=
    ⟨Finset.univ.sup' Finset.univ_nonempty fun idx : Fin 3 × Fin 3 ↦ max (B_σ idx.1 idx.2) 0,
      le_trans (le_max_right _ _) (Finset.le_sup'
        (fun idx : Fin 3 × Fin 3 ↦ max (B_σ idx.1 idx.2) 0) (Finset.mem_univ (0, 0))),
      fun j k z hz ↦ ((hB_σ j k z hz).trans (le_max_left _ _)).trans (Finset.le_sup'
        (fun idx : Fin 3 × Fin 3 ↦ max (B_σ idx.1 idx.2) 0) (Finset.mem_univ (j, k)))⟩
  refine ⟨3 * (3 * M_σ * (2 * (8 * Real.pi * μ)⁻¹) + 3 * (8 * Real.pi)⁻¹ * (L_u * 6)),
    by have : 0 ≤ (L_u : ℝ) := L_u.val_nonneg; positivity, ?_⟩
  intro z hz hzy
  have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hne : ‖z - y‖ ≠ 0 := hpos.ne'
  have hu_diff_le : ∀ j : Fin 3, |(u z).ofLp j - (u y).ofLp j| ≤ L_u * ‖z - y‖ := fun j ↦ by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (u z - u y) j).trans
      (by simpa [dist_eq_norm] using hLu.dist_le_mul z hz y (mem_closedBall_self hr.le))
  refine (norm_euclideanThree_le_sum_abs _).trans ?_
  have hcomp_le : ∀ k : Fin 3,
      |(lorentzReciprocalFlux μ u
          (fun w ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (w - y))
          p (fun w ↦ stokesletPress 3 (EuclideanSpace.single i 1) (w - y)) z -
        ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)).ofLp k| ≤
      3 * M_σ * (2 * (8 * Real.pi * μ)⁻¹) / ‖z - y‖ +
        3 * (8 * Real.pi)⁻¹ * (L_u * 6) / ‖z - y‖ := fun k ↦ by
    rw [lorentzReciprocalFlux_stokeslet_sub_stresslet_ofLp_apply hμ.ne' u p hzy i k]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin 3,
          |newtonianCauchyStress μ u p z j k * ((8 * Real.pi * μ)⁻¹ * stokesletMatrix y z i j)| ≤
          M_σ * (2 * (8 * Real.pi * μ)⁻¹) / ‖z - y‖ := fun j ↦ by
        have hσ_le := hMσ j k z hz
        have hst := abs_stokesletMatrix_le hzy i j; rw [norm_sub_rev] at hst
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (8 * Real.pi * μ)⁻¹)]
        calc |newtonianCauchyStress μ u p z j k| * ((8 * Real.pi * μ)⁻¹ * |stokesletMatrix y z i j|)
            ≤ M_σ * ((8 * Real.pi * μ)⁻¹ * (2 / ‖z - y‖)) := by gcongr
          _ = M_σ * (2 * (8 * Real.pi * μ)⁻¹) / ‖z - y‖ := by ring
      calc ∑ j : Fin 3, |newtonianCauchyStress μ u p z j k *
              ((8 * Real.pi * μ)⁻¹ * stokesletMatrix y z i j)|
          ≤ ∑ _ : Fin 3, (M_σ * (2 * (8 * Real.pi * μ)⁻¹) / ‖z - y‖) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 3 * M_σ * (2 * (8 * Real.pi * μ)⁻¹) / ‖z - y‖ := by simp [Finset.sum_const]; ring
    · rw [abs_mul, abs_of_pos (by positivity : 0 < (8 * Real.pi)⁻¹)]
      have hterm : ∀ j : Fin 3, |((u z).ofLp j - (u y).ofLp j) * stressletTensor y z i j k| ≤
          (L_u * 6) / ‖z - y‖ := fun j ↦ by
        rw [abs_mul]; have hst := abs_stressletTensor_le hzy i j k; rw [norm_sub_rev] at hst
        have hu_j := hu_diff_le j; have hLu_nn : 0 ≤ (L_u : ℝ) := L_u.val_nonneg
        calc |(u z).ofLp j - (u y).ofLp j| * |stressletTensor y z i j k|
            ≤ (L_u * ‖z - y‖) * (6 / ‖z - y‖ ^ 2) := by gcongr
          _ = (L_u * 6) / ‖z - y‖ := by field_simp
      calc (8 * Real.pi)⁻¹ *
            |∑ j : Fin 3, ((u z).ofLp j - (u y).ofLp j) * stressletTensor y z i j k|
          ≤ (8 * Real.pi)⁻¹ * ∑ j : Fin 3,
              |((u z).ofLp j - (u y).ofLp j) * stressletTensor y z i j k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (8 * Real.pi)⁻¹ * ∑ _ : Fin 3, ((L_u * 6) / ‖z - y‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
        _ = 3 * (8 * Real.pi)⁻¹ * (L_u * 6) / ‖z - y‖ := by simp [Finset.sum_const]; ring
  calc ∑ k : Fin 3, |(lorentzReciprocalFlux μ u
            (fun w ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (w - y))
            p (fun w ↦ stokesletPress 3 (EuclideanSpace.single i 1) (w - y)) z -
          ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)).ofLp k|
      ≤ ∑ _ : Fin 3, (3 * M_σ * (2 * (8 * Real.pi * μ)⁻¹) / ‖z - y‖ +
          3 * (8 * Real.pi)⁻¹ * (L_u * 6) / ‖z - y‖) :=
        Finset.sum_le_sum fun k _ ↦ hcomp_le k
    _ = 3 * (3 * M_σ * (2 * (8 * Real.pi * μ)⁻¹) + 3 * (8 * Real.pi)⁻¹ * (L_u * 6)) /
          ‖z - y‖ := by simp [Finset.sum_const]; ring

private lemma somigliana_remainder_tendsto_zero
    {U B : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hB_open : IsOpen B) (hB_sub : B ⊆ U)
    (y : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (hball_sub : closedBall y r ⊆ U)
    {μ : ℝ} (hμ : 0 < μ)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsHomogeneousStokesOn U μ u p) (hp : ContDiffOn ℝ 1 p U) (i : Fin 3)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_tend : Tendsto ε atTop (𝓝 0))
    (h3ε_lt : ∀ m, 3 * ε m < r) :
    let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    let W_rem : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦
      lorentzReciprocalFlux μ u (fun w ↦ stokesletVel 3 μ b (w - y))
        p (fun w ↦ stokesletPress 3 b (w - y)) z -
      ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)
    Tendsto (fun m ↦ ∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W_rem z) x)
      atTop (𝓝 0) := by
  intro b W_rem
  have hu' : IsClassicalStokesSolutionOn U μ 0 u p := isHomogeneousStokesOn_iff.mp hu
  have hv_st : IsClassicalStokesSolutionOn ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) μ 0
      (fun w ↦ stokesletVel 3 μ b (w - y)) (fun w ↦ stokesletPress 3 b (w - y)) :=
    isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stokeslet_sub hμ b y)
  have hsub_compl : U \ {y} ⊆ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hz ↦ hz.2
  have hW0_cd : ContDiffOn ℝ 1
      (fun z ↦ (8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z) (U \ {y}) :=
    (ContDiffOn.sum fun j _ ↦
      ((contDiffOn_stressletColVec y i j).mono hsub_compl |>.of_le (by simp)).const_smul
        _).const_smul _
  have hW_cd : ContDiffOn ℝ 1 W_rem (U \ {y}) :=
    (contDiffOn_lorentzReciprocalFlux (hU.sdiff isClosed_singleton) μ
      (hu'.contDiffOn_vel.mono sdiff_subset) (hv_st.contDiffOn_vel.mono hsub_compl)
      (hp.mono sdiff_subset) ((contDiffOn_stokesletPress_sub b y).mono hsub_compl)).sub hW0_cd
  have hW_div0 : ∀ z ∈ U \ {y}, pointwiseDiv W_rem z = 0 := by
    rintro z ⟨hzU, hzy⟩
    have hzy' : z ≠ y := mem_compl_singleton_iff.mp hzy
    have h1 := pointwiseDiv_lorentzReciprocalFlux_eq_zero (hU.sdiff isClosed_singleton)
      (hu.mono sdiff_subset) ((isHomogeneousStokesOn_stokeslet_sub hμ b y).mono hsub_compl)
      (hp.mono sdiff_subset) ((contDiffOn_stokesletPress_sub b y).mono hsub_compl) ⟨hzU, hzy⟩
    have h2 : pointwiseDiv (fun w ↦ (8 * Real.pi)⁻¹ • ∑ j : Fin 3,
        (u y).ofLp j • stressletColVec y i j w) z = 0 := by
      let L_sum : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • fderiv ℝ (stressletColVec y i j) z
      have hfd_sum : HasFDerivAt
          (fun w ↦ (8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j w)
          L_sum z :=
        (HasFDerivAt.fun_sum fun j _ ↦
          (((contDiffOn_stressletColVec y i j).contDiffAt
            (isOpen_compl_singleton.mem_nhds hzy')).differentiableAt
              (by simp)).hasFDerivAt.const_smul
            ((u y).ofLp j)).const_smul (8 * Real.pi)⁻¹
      rw [pointwiseDiv_apply, hfd_sum.fderiv]
      simp only [L_sum, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
      have hlin : (∑ j : Fin 3, (u y).ofLp j • fderiv ℝ (stressletColVec y i j) z :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap =
          ∑ j : Fin 3, (u y).ofLp j • (fderiv ℝ (stressletColVec y i j) z).toLinearMap := by
        ext w; simp
      rw [hlin, map_sum]
      have htr0 : ∑ j : Fin 3, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          ((u y).ofLp j • (fderiv ℝ (stressletColVec y i j) z).toLinearMap) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, smul_eq_mul, ← pointwiseDiv_apply,
            pointwiseDiv_stressletColVec_eq_zero y i j hzy', mul_zero]
      rw [htr0, mul_zero]
    have h1d := ((contDiffOn_lorentzReciprocalFlux (hU.sdiff isClosed_singleton) μ
      (hu'.contDiffOn_vel.mono sdiff_subset) (hv_st.contDiffOn_vel.mono hsub_compl)
      (hp.mono sdiff_subset) ((contDiffOn_stokesletPress_sub b y).mono hsub_compl)).contDiffAt
      ((hU.sdiff isClosed_singleton).mem_nhds ⟨hzU, hzy⟩)).differentiableAt one_ne_zero
    have h2d : DifferentiableAt ℝ (fun w ↦ (8 * Real.pi)⁻¹ • ∑ j : Fin 3,
        (u y).ofLp j • stressletColVec y i j w) z :=
      (hW0_cd.contDiffAt ((hU.sdiff isClosed_singleton).mem_nhds ⟨hzU, hzy⟩)).differentiableAt
        one_ne_zero
    rw [pointwiseDiv_apply, (h1d.hasFDerivAt.fun_sub h2d.hasFDerivAt).fderiv,
      ContinuousLinearMap.toLinearMap_sub, map_sub, ← pointwiseDiv_apply, ← pointwiseDiv_apply,
      h1, h2, sub_self]
  obtain ⟨C_W, hCW_nn, hW_rem_le⟩ := somigliana_remainder_bound hU y hr hball_sub hμ hu hp i
  obtain ⟨B_bump, hBb⟩ := (somiglianaBumpUnit.hasCompactSupport.deriv).exists_bound_of_continuous
    ((somiglianaBumpUnit.contDiff (n := 1)).continuous_deriv le_rfl)
  let B₀ : ℝ := max B_bump 0; let C_div : ℝ := 4 * B₀ * C_W + 1
  have hCdiv_pos : 0 < C_div := by positivity
  have hdiv_bound : ∀ m, ∀ z ∈ closedBall y r,
      |pointwiseDiv (fun w ↦ somiglianaShellCutoff y (ε m) w • W_rem w) z| ≤
        C_div / (ε m) ^ 2 := by
    intro m z hz_cb
    by_cases hlt : ‖z - y‖ < ε m
    · have hev : (fun w ↦ somiglianaShellCutoff y (ε m) w • W_rem w) =ᶠ[𝓝 z] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])] with w hw
        rw [mem_ball, dist_eq_norm] at hw
        simp [somiglianaShellCutoff_eq_zero_of_le (hε_pos m) hw.le]
      rw [pointwiseDiv_apply, hev.fderiv_eq]
      simp only [fderiv_zero, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero,
        map_zero, abs_zero]
      positivity
    by_cases hgt : 2 * ε m < ‖z - y‖
    · have hzy : z ≠ y := by intro h; rw [h, sub_self, norm_zero] at hgt; linarith [hε_pos m]
      have hev : (fun w ↦ somiglianaShellCutoff y (ε m) w • W_rem w) =ᶠ[𝓝 z] W_rem := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (by
          rw [mem_compl_iff, mem_closedBall, dist_eq_norm]; exact not_le.mpr hgt)] with w hw
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hw
        simp [somiglianaShellCutoff_eq_one_of_ge (hε_pos m) hw.le]
      rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply,
        hW_div0 z ⟨hball_sub hz_cb, mem_compl_singleton_iff.mpr hzy⟩, abs_zero]; positivity
    have hge : ε m ≤ ‖z - y‖ := not_lt.mp hlt; have hle : ‖z - y‖ ≤ 2 * ε m := not_lt.mp hgt
    have hzy : z ≠ y := by intro h; rw [h, sub_self, norm_zero] at hge; linarith [hε_pos m]
    have hW_diff : DifferentiableAt ℝ W_rem z :=
      ((hW_cd.contDiffAt ((hU.sdiff isClosed_singleton).mem_nhds
        ⟨hball_sub hz_cb, mem_compl_singleton_iff.mpr hzy⟩)).differentiableAt one_ne_zero)
    have hnsq_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (ε m)⁻¹ ^ 2 * ‖w - y‖ ^ 2)
        (((ε m)⁻¹ ^ 2 * 2) • innerSL ℝ (z - y)) z := by
      refine (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y).norm_sq.const_mul
        ((ε m)⁻¹ ^ 2)).congr_fderiv ?_
      ext v; simp [mul_assoc]
    have hη_fd : HasFDerivAt (somiglianaShellCutoff y (ε m))
        ((-deriv somiglianaBumpUnit ((ε m)⁻¹ ^ 2 * ‖z - y‖ ^ 2) * (ε m)⁻¹ ^ 2 * 2) •
          innerSL ℝ (z - y)) z := by
      have hc := ((somiglianaBumpUnit.contDiff (n := 1)).differentiable one_ne_zero
        (x := (ε m)⁻¹ ^ 2 * ‖z - y‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z hnsq_fd
      refine ((hasFDerivAt_const (1 : ℝ) z).sub hc).congr_fderiv ?_; ext v; simp; ring
    rw [pointwiseDiv_smul hη_fd.differentiableAt hW_diff,
      hW_div0 z ⟨hball_sub hz_cb, mem_compl_singleton_iff.mpr hzy⟩, mul_zero, add_zero,
      inner_gradient_left, hη_fd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg (ε m)⁻¹), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hW_bound : ‖W_rem z‖ ≤ C_W / ε m :=
      (hW_rem_le z hz_cb hzy).trans (div_le_div_of_nonneg_left hCW_nn (hε_pos m) hge)
    have hε0 : ε m ≠ 0 := (hε_pos m).ne'
    calc |deriv somiglianaBumpUnit ((ε m)⁻¹ ^ 2 * ‖z - y‖ ^ 2)| * (ε m)⁻¹ ^ 2 * 2 *
          |⟪z - y, W_rem z⟫_ℝ|
        ≤ B₀ * (ε m)⁻¹ ^ 2 * 2 * (‖z - y‖ * (C_W / ε m)) := by
          gcongr
          · exact (hBb _).trans (le_max_left _ _)
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hW_bound (norm_nonneg _))
      _ ≤ B₀ * (ε m)⁻¹ ^ 2 * 2 * ((2 * ε m) * (C_W / ε m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (div_nonneg hCW_nn (hε_pos m).le)) (by positivity)
      _ = (4 * B₀ * C_W) / (ε m) ^ 2 := by field_simp; ring
      _ ≤ C_div / (ε m) ^ 2 := by gcongr; dsimp [C_div]; linarith
  refine squeeze_zero_norm' (Eventually.of_forall fun m ↦ ?_)
    (by simpa only [mul_zero] using hε_tend.const_mul (36 * Real.pi * C_div))
  let G_m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun w ↦ somiglianaShellCutoff y (ε m) w • W_rem w
  have hsupp_div : ∀ z ∈ B, z ∉ ball y (3 * ε m) → pointwiseDiv G_m z = 0 := by
    intro z hzB hzb
    have hgt : 2 * ε m < ‖z - y‖ := by
      rw [mem_ball, dist_eq_norm, not_lt] at hzb; linarith [hε_pos m]
    have hzy : z ≠ y := by intro h; rw [h, sub_self, norm_zero] at hgt; linarith [hε_pos m]
    have hev : G_m =ᶠ[𝓝 z] W_rem := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (by
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm]; exact not_le.mpr hgt)] with w hw
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hw
      simp [G_m, somiglianaShellCutoff_eq_one_of_ge (hε_pos m) hw.le]
    rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply,
      hW_div0 z ⟨hB_sub hzB, mem_compl_singleton_iff.mpr hzy⟩]
  have hB_eq : ∫ x in B, pointwiseDiv G_m x = ∫ x in B ∩ ball y (3 * ε m), pointwiseDiv G_m x := by
    rw [← integral_indicator hB_open.measurableSet,
      ← integral_indicator (hB_open.inter isOpen_ball).measurableSet]
    congr 1; ext x; by_cases hxB : x ∈ B
    · by_cases hxb : x ∈ ball y (3 * ε m)
      · simp [hxB, hxb]
      · have hnot : x ∉ B ∩ ball y (3 * ε m) := fun h ↦ hxb h.2
        simp only [Set.indicator_of_mem hxB, Set.indicator_of_notMem hnot, hsupp_div x hxB hxb]
    · simp [hxB]
  rw [hB_eq]
  refine (norm_setIntegral_le_of_norm_le_const (C := C_div / (ε m) ^ 2)
    (measure_mono inter_subset_right |>.trans_lt measure_ball_lt_top) fun x hx ↦ ?_).trans ?_
  · have hx_cb : x ∈ closedBall y r := by
      have hxb : ‖x - y‖ < 3 * ε m := by simpa [mem_ball, dist_eq_norm] using hx.2
      rw [mem_closedBall, dist_eq_norm]; linarith [h3ε_lt m]
    simpa [Real.norm_eq_abs] using hdiv_bound m x hx_cb
  · calc (C_div / (ε m) ^ 2) * volume.real (B ∩ ball y (3 * ε m))
        ≤ (C_div / (ε m) ^ 2) * volume.real (ball y (3 * ε m)) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right))
            (by positivity)
      _ = (C_div / (ε m) ^ 2) * ((3 * ε m) ^ 3 * (Real.pi * 4 / 3)) := by
          rw [EuclideanSpace.volume_real_ball_fin_three y
            (mul_nonneg (by norm_num) (hε_pos m).le)]
      _ = 36 * Real.pi * C_div * ε m := by have hε0 := (hε_pos m).ne'; field_simp; ring

/-- Reduction of the cutoff Lorentz-flux integral limit on a bounded open region $B \subset U$
to the principal stresslet term $W_0(z) = (8\pi)^{-1} \sum_j u_j(y)\,T_{ij\cdot}(y, z)$. -/
theorem somigliana_cutoff_tendsto_of_stresslet_tendsto
    {U B : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hB_open : IsOpen B)
    (hB_bdd : Bornology.IsBounded B) (hB_cl_sub : closure B ⊆ U)
    (y : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (hball_sub : closedBall y r ⊆ U)
    {μ : ℝ} (hμ : 0 < μ)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsHomogeneousStokesOn U μ u p) (hp : ContDiffOn ℝ 1 p U) (i : Fin 3)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_tend : Tendsto ε atTop (𝓝 0))
    (h3ε_lt : ∀ m, 3 * ε m < r) {L : ℝ}
    (hW0_lim : Tendsto (fun m ↦ ∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z •
      ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)) x)
      atTop (𝓝 L)) :
    Tendsto (fun m ↦ ∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z •
      lorentzReciprocalFlux μ u
        (fun w ↦ stokesletVel 3 μ (EuclideanSpace.single i 1) (w - y))
        p (fun w ↦ stokesletPress 3 (EuclideanSpace.single i 1) (w - y)) z) x)
      atTop (𝓝 L) := by
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  let W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := lorentzReciprocalFlux μ u
    (fun w ↦ stokesletVel 3 μ b (w - y)) p (fun w ↦ stokesletPress 3 b (w - y))
  let W_0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ (8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z
  let W_rem : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦ W z - W_0 z
  have hu' : IsClassicalStokesSolutionOn U μ 0 u p := isHomogeneousStokesOn_iff.mp hu
  have hv_st : IsClassicalStokesSolutionOn ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) μ 0
      (fun w ↦ stokesletVel 3 μ b (w - y)) (fun w ↦ stokesletPress 3 b (w - y)) :=
    isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stokeslet_sub hμ b y)
  have hsub_compl : U \ {y} ⊆ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hz ↦ hz.2
  have hW0_cd : ContDiffOn ℝ 1 W_0 (U \ {y}) :=
    (ContDiffOn.sum fun j _ ↦
      ((contDiffOn_stressletColVec y i j).mono hsub_compl |>.of_le (by simp)).const_smul
        _).const_smul _
  have hW_cd : ContDiffOn ℝ 1 W_rem (U \ {y}) :=
    (contDiffOn_lorentzReciprocalFlux (hU.sdiff isClosed_singleton) μ
      (hu'.contDiffOn_vel.mono sdiff_subset) (hv_st.contDiffOn_vel.mono hsub_compl)
      (hp.mono sdiff_subset) ((contDiffOn_stokesletPress_sub b y).mono hsub_compl)).sub hW0_cd
  have hlim_rem := somigliana_remainder_tendsto_zero hU hB_open (subset_closure.trans hB_cl_sub)
    y hr hball_sub hμ hu hp i hε_pos hε_tend h3ε_lt
  have hsplit : ∀ m, ∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W z) x =
      (∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W_rem z) x) +
      ∫ x in B, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W_0 z) x := by
    intro m
    have hcd1 := contDiffOn_cutoff_smul_compl_singleton hU (hε_pos m) hW_cd
    have hcd2 := contDiffOn_cutoff_smul_compl_singleton hU (hε_pos m) hW0_cd
    have hint1 : IntegrableOn
        (pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W_rem z)) B :=
      (((continuousOn_pointwiseDiv hU hcd1).mono hB_cl_sub).integrableOn_compact
        hB_bdd.isCompact_closure).mono_set subset_closure
    have hint2 : IntegrableOn
        (pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W_0 z)) B :=
      (((continuousOn_pointwiseDiv hU hcd2).mono hB_cl_sub).integrableOn_compact
        hB_bdd.isCompact_closure).mono_set subset_closure
    have hcongr : EqOn (pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W z))
        (fun z ↦ pointwiseDiv (fun w ↦ somiglianaShellCutoff y (ε m) w • W_rem w) z +
          pointwiseDiv (fun w ↦ somiglianaShellCutoff y (ε m) w • W_0 w) z) B := by
      intro z hz
      have h1d := (hcd1.contDiffAt (hU.mem_nhds (hB_cl_sub (subset_closure hz)))).differentiableAt
        one_ne_zero
      have h2d := (hcd2.contDiffAt (hU.mem_nhds (hB_cl_sub (subset_closure hz)))).differentiableAt
        one_ne_zero
      have hsum_fn : (fun w ↦ somiglianaShellCutoff y (ε m) w • W w) =
          (fun w ↦ somiglianaShellCutoff y (ε m) w • W_rem w) +
            (fun w ↦ somiglianaShellCutoff y (ε m) w • W_0 w) := by
        funext w; dsimp [W_rem]; rw [smul_sub, sub_add_cancel]
      have hfd_sum : HasFDerivAt (fun w ↦ somiglianaShellCutoff y (ε m) w • W w)
          (fderiv ℝ (fun w ↦ somiglianaShellCutoff y (ε m) w • W_rem w) z +
            fderiv ℝ (fun w ↦ somiglianaShellCutoff y (ε m) w • W_0 w) z) z := by
        rw [hsum_fn]; exact h1d.hasFDerivAt.add h2d.hasFDerivAt
      rw [pointwiseDiv_apply, hfd_sum.fderiv,
        ContinuousLinearMap.toLinearMap_add, map_add, ← pointwiseDiv_apply, ← pointwiseDiv_apply]
    rw [setIntegral_congr_fun hB_open.measurableSet hcongr, integral_add hint1 hint2]
  have hadd := hlim_rem.add hW0_lim
  rw [zero_add] at hadd
  exact (tendsto_congr hsplit).mpr hadd

/-- **Interior Somigliana boundary integral representation.** For a bounded $C^{2,0}$ domain
$\Omega \subset \mathbb{R}^3$, viscosity $\mu > 0$, open neighborhood
$U \supseteq \overline{\Omega}$,
classical homogeneous Stokes solution $(u, p)$ on $U$ with $p \in C^1(U)$, and boundary traction
$f = \sigma(u, p)\,\nu_\Omega$, for every $y \in \mathbb{R}^3$:
$$\mu^{-1}\,\mathcal{S}_\Omega[f](y) + \mathcal{D}_\Omega[u](y)
= \frac{c_\Omega(y)}{8\pi}\,u(y).$$ -/
theorem IsBoundedCkHolderDomain.somigliana_interior
    {Ω U : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {μ : ℝ} (hμ : 0 < μ) (hU : IsOpen U) (hU_sub : closure Ω ⊆ U)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsHomogeneousStokesOn U μ u p) (hp : ContDiffOn ℝ 1 p U)
    (y : EuclideanSpace ℝ (Fin 3)) :
    μ⁻¹ • stokesSingleLayerPotential Ω
        (newtonianCauchyTraction μ u p (domainOutwardUnitNormal Ω)) y +
      stokesDoubleLayerPotential Ω u y =
      (stokesSolidAngleWeight Ω y / (8 * Real.pi)) • u y := by
  ext i
  have hu' : IsClassicalStokesSolutionOn U μ 0 u p := isHomogeneousStokesOn_iff.mp hu
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w ↦ stokesletVel 3 μ b (w - y)
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ stokesletPress 3 b (w - y)
  let W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := lorentzReciprocalFlux μ u v p q
  have hf_cont := continuousOn_newtonianCauchyTraction_frontier hΩ hU
    (frontier_subset_closure.trans hU_sub) μ hu'.contDiffOn_vel hp
  have hu_cont : ContinuousOn u (frontier Ω) :=
    hu'.contDiffOn_vel.continuousOn.mono (frontier_subset_closure.trans hU_sub)
  obtain ⟨hW_int, hbdy_ident⟩ :=
    integrable_and_integral_lorentz_stokeslet_frontier hΩ hμ.ne' hu_cont hf_cont y i
  have hv_st : IsClassicalStokesSolutionOn ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) μ 0 v q :=
    isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stokeslet_sub hμ b y)
  have hq_cd := contDiffOn_stokesletPress_sub b y
  have hsub_compl : U \ {y} ⊆ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hz ↦ hz.2
  by_cases hycl : y ∈ closure Ω
  · obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hU_sub hycl))
    have hcb_sub : closedBall y (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball_sub
    let ε : ℕ → ℝ := fun m ↦ (r / 8) / ((m : ℝ) + 1)
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ div_pos (by positivity) (by positivity)
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      simpa [ε, div_eq_mul_inv] using
        (tendsto_const_nhds (x := r / 8)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h3ε_lt : ∀ m, 3 * ε m < r / 2 := fun m ↦ by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hle : ε m ≤ r / 8 := div_le_self (by positivity) (by linarith); linarith
    have hW0_lim : Tendsto (fun m ↦ ∫ x in Ω,
        pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z •
          ((8 * Real.pi)⁻¹ • ∑ j : Fin 3, (u y).ofLp j • stressletColVec y i j z)) x) atTop
        (𝓝 ((stokesSolidAngleWeight Ω y / (8 * Real.pi)) * (u y).ofLp i)) := by
      simp_rw [integral_set_pointwiseDiv_cutoff_W0_eq hΩ.isOpen.measurableSet hΩ.isBounded u y i
        (hε_pos _)]
      have hterm_j : ∀ j : Fin 3, Tendsto (fun m ↦ ∫ x in Ω,
          pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • stressletColVec y i j z) x)
          atTop (𝓝 (stokesSolidAngleWeight Ω y * (if i = j then 1 else 0))) := fun j ↦ by
        have hgg_j : ∀ m, ∫ x in Ω,
            pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • stressletColVec y i j z) x =
            ∫ x, ⟪somiglianaShellCutoff y (ε m) x • stressletColVec y i j x,
              domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := fun m ↦
          hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open isOpen_univ (subset_univ _)
            (contDiffOn_cutoff_smul_compl_singleton isOpen_univ (hε_pos m)
              (compl_eq_univ_sdiff (s := ({y} : Set (EuclideanSpace ℝ (Fin 3)))) ▸
                (contDiffOn_stressletColVec y i j).of_le (by simp)))
        simp_rw [hgg_j]
        exact tendsto_integral_cutoff_stresslet_frontier hΩ y i j hε_pos hε_tend
      have hsum_lim : Tendsto (fun m ↦ (8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
          ∫ x in Ω, pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z •
            stressletColVec y i j z) x) atTop
          (𝓝 ((8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
            (stokesSolidAngleWeight Ω y * (if i = j then 1 else 0)))) := by
        simp_rw [Fin.sum_univ_three]
        exact ((((hterm_j 0).const_mul ((u y).ofLp 0)).add
          ((hterm_j 1).const_mul ((u y).ofLp 1))).add
          ((hterm_j 2).const_mul ((u y).ofLp 2))).const_mul (8 * Real.pi)⁻¹
      have hval_eq : (8 * Real.pi)⁻¹ * ∑ j : Fin 3, (u y).ofLp j *
          (stokesSolidAngleWeight Ω y * (if i = j then 1 else 0)) =
          (stokesSolidAngleWeight Ω y / (8 * Real.pi)) * (u y).ofLp i := by
        rw [Finset.sum_eq_single i]; · simp; ring
        · intro j _ hj; simp [hj.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hval_eq] at hsum_lim
    have htot_lim := somigliana_cutoff_tendsto_of_stresslet_tendsto hU hΩ.isOpen hΩ.isBounded
      hU_sub y (half_pos hr) hcb_sub hμ hu hp i hε_pos hε_tend h3ε_lt hW0_lim
    have htot_bdy : Tendsto (fun m ↦ ∫ x in Ω,
        pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W z) x) atTop
        (𝓝 (∫ x, ⟪W x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω))) := by
      have hgg_m : ∀ m, ∫ x in Ω,
          pointwiseDiv (fun z ↦ somiglianaShellCutoff y (ε m) z • W z) x =
          ∫ x, ⟪somiglianaShellCutoff y (ε m) x • W x, domainOutwardUnitNormal Ω x⟫_ℝ
            ∂(euclideanSurfaceMeasure Ω) := fun m ↦
        hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open hU hU_sub
          (contDiffOn_cutoff_smul_compl_singleton hU (hε_pos m)
            (contDiffOn_lorentzReciprocalFlux (hU.sdiff isClosed_singleton) μ
              (hu'.contDiffOn_vel.mono sdiff_subset) (hv_st.contDiffOn_vel.mono hsub_compl)
              (hp.mono sdiff_subset) (hq_cd.mono hsub_compl)))
      simp_rw [hgg_m]; exact tendsto_integral_somiglianaShellCutoff_frontier hW_int y hε_pos hε_tend
    have heq_lim := tendsto_nhds_unique htot_bdy htot_lim
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hbdy_ident, heq_lim]
  · rw [stokesSolidAngleWeight_of_notMem_closure hycl, zero_div, zero_smul, PiLp.zero_apply]
    have hU_y : IsOpen (U \ {y}) := hU.sdiff isClosed_singleton
    have hsub_y : closure Ω ⊆ U \ {y} := fun z hz ↦ ⟨hU_sub hz, fun hzy ↦ hycl (hzy ▸ hz)⟩
    have hgg := hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open hU_y hsub_y
      (contDiffOn_lorentzReciprocalFlux hU_y μ (hu'.contDiffOn_vel.mono sdiff_subset)
        (hv_st.contDiffOn_vel.mono hsub_compl) (hp.mono sdiff_subset) (hq_cd.mono hsub_compl))
    have hvol0 : ∫ x in Ω, pointwiseDiv W x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦
        pointwiseDiv_lorentzReciprocalFlux_eq_zero hU_y (hu.mono sdiff_subset)
          ((isHomogeneousStokesOn_stokeslet_sub hμ b y).mono hsub_compl)
          (hp.mono sdiff_subset) (hq_cd.mono hsub_compl) ⟨hU_sub (subset_closure hz),
            fun hzy ↦ hycl (hzy ▸ subset_closure hz)⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hbdy_ident, hgg, hvol0]

end TauCeti.PDE
end

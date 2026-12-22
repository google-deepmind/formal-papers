module

public import PaperLib.Optimization.Control.FilippovCesari
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.ODE.PeriodicPoincare
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Measure.Real

/-!
# Pontryagin's Minimum Principle on Convex Control Sets

This module develops Pontryagin's minimum principle with free terminal state for nonlinear and
control-affine ordinary differential equations on compact intervals `[a, b]` with bounded convex
control constraint sets `U ⊆ W` in finite-dimensional real Hilbert spaces, stated on the canonical
Pontryagin control Hamiltonian `Dynamics.pontryaginHamiltonian`:

1. **Free-endpoint Pontryagin minimum principle (perturbation form)**
   (`ODE.pontryagin_freeEndpoint_convex`): backward Carathéodory adjoint equation with `p b = 0`,
   almost-everywhere variational inequality, and pointwise minimization of
   `Dynamics.pontryaginHamiltonian` under convexity.
2. **Unconditional `C¹` global optimality form**
   (`ODE.pontryagin_freeEndpoint_convex_of_contDiff`): proves via `ODE.radialProj` clamping and
   `L¹` Grönwall stability that small convex control perturbations automatically admit global
   trajectories on `[a, b]`, eliminating auxiliary perturbation-existence callbacks.
3. **Control-affine specialization** (`ODE.pontryagin_controlAffine_freeEndpoint`):
   specializes `F(x, w) = f x + G x w` under convex running cost `w ↦ L(x, w)`, yielding the
   explicit adjoint-input gradient `∇_u L(x_star t, u_star t) + (G (x_star t)).adjoint (p t)` and
   pointwise minimization of `Dynamics.pontryaginHamiltonian` almost everywhere on `Icc a b`.

## Main declarations

* `ODE.pontryagin_freeEndpoint_convex`, `ODE.pontryagin_freeEndpoint_convex_of_contDiff`,
  `ODE.pontryagin_controlAffine_freeEndpoint`.

## References

* Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri,
  *Assessing the Impact of Mutations and Horizontal Gene Transfer on the AMR Control: A
  Mathematical Model*, arXiv:2302.02280 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace ODE

/-! ### 4. Pontryagin's Minimum Principle on Convex Control Sets (Free Terminal State) -/

section PontryaginMinimumPrinciple

section Helpers

private lemma fderiv_pontryaginHamiltonian_control
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {L : H × W → ℝ} {F : H × W → H} (hL : Differentiable ℝ L) (hF : Differentiable ℝ F)
    (t : ℝ) (x p : H) (u dw : W) :
    fderiv ℝ (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
        (fun _ y w ↦ L (y, w)) t x p w') u dw =
      ⟪gradient (fun w' ↦ L (x, w')) u + (fderiv ℝ (fun w' ↦ F (x, w')) u).adjoint p, dw⟫_ℝ := by
  have hdL : DifferentiableAt ℝ (fun w' ↦ L (x, w')) u :=
    ((hL (x, u)).hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)).differentiableAt
  have hdF : DifferentiableAt ℝ (fun w' ↦ F (x, w')) u :=
    ((hF (x, u)).hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)).differentiableAt
  have h1 : HasFDerivAt (fun w' ↦ L (x, w')) (InnerProductSpace.toDual ℝ W
      (gradient (fun w' ↦ L (x, w')) u)) u := hdL.hasGradientAt.hasFDerivAt
  have h2 : HasFDerivAt (fun w' ↦ ⟪p, F (x, w')⟫_ℝ)
      ((innerSL ℝ p).comp (fderiv ℝ (fun w' ↦ F (x, w')) u)) u :=
    (innerSL ℝ p).hasFDerivAt.comp u hdF.hasFDerivAt
  have h12 : HasFDerivAt (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
        (fun _ y w ↦ L (y, w)) t x p w')
      (InnerProductSpace.toDual ℝ W (gradient (fun w' ↦ L (x, w')) u) +
        (innerSL ℝ p).comp (fderiv ℝ (fun w' ↦ F (x, w')) u)) u := h1.add h2
  rw [h12.fderiv, add_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]

private lemma le_of_convexOn_of_fderiv_nonneg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set W} {h : W → ℝ} {u w : W} (hconv : ConvexOn ℝ U h) (hu : u ∈ U) (hw : w ∈ U)
    (hd : DifferentiableAt ℝ h u) (hpos : 0 ≤ fderiv ℝ h u (w - u)) :
    h u ≤ h w := by
  let g : ℝ → ℝ := fun θ ↦ h (u + θ • (w - u))
  have hline : HasDerivAt g (fderiv ℝ h u (w - u)) 0 := by
    have haff : HasDerivAt (fun θ : ℝ ↦ u + θ • (w - u)) (w - u) 0 := by
      have hraw := ((hasDerivAt_id (0 : ℝ)).smul_const (w - u)).const_add u
      simpa only [id_eq, one_smul] using hraw
    have hhd : HasFDerivAt h (fderiv ℝ h u) (u + (0 : ℝ) • (w - u)) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    exact hhd.comp_hasDerivAt 0 haff
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (fderiv ℝ h u (w - u))) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hline.hasDerivWithinAt (s := Ioi 0))
    rwa [sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl (0 : ℝ)))] at h1
  have hle_diff : ∀ᶠ θ : ℝ in 𝓝[>] 0, slope g 0 θ ≤ h w - h u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    rw [slope_def_field]
    dsimp only [g]
    rw [zero_smul, add_zero, sub_zero]
    have hcomb : u + θ • (w - u) = (1 - θ) • u + θ • w := by module
    have hineq := hconv.2 hu hw (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    rw [← hcomb] at hineq
    simp only [smul_eq_mul] at hineq
    exact (div_le_iff₀ hθ.1).mpr (by nlinarith)
  linarith [le_of_tendsto hslope hle_diff]

private lemma ae_forall_mem_of_forall_measurableSet_integral_nonneg
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [SecondCountableTopology W]
    [MeasurableSpace W] [BorelSpace W] {a b : ℝ} {U : Set W} (hU_bdd : IsBounded U)
    {u_star q : ℝ → W} (hu_star : IsAdmissibleControlOn U a b u_star)
    (hq_int : IntegrableOn q (Icc a b))
    (hint : ∀ w ∈ U, ∀ s : Set ℝ, MeasurableSet s →
      0 ≤ ∫ t in s ∩ Icc a b, ⟪q t, w - u_star t⟫_ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ U, 0 ≤ ⟪q t, w - u_star t⟫_ℝ := by
  let μ := volume.restrict (Icc a b)
  rcases U.eq_empty_or_nonempty with rfl | _
  · exact Eventually.of_forall fun _ _ hw ↦ False.elim hw
  obtain ⟨R_U, hR_U⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  set R₁ : ℝ := max R_U 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R₁ := fun w hw ↦ (hR_U w hw).trans (le_max_left R_U 0)
  have hsingle (w : W) (hw : w ∈ U) : ∀ᵐ t ∂μ, 0 ≤ ⟪q t, w - u_star t⟫_ℝ := by
    let ψ : ℝ → ℝ := fun t ↦ ⟪q t, w - u_star t⟫_ℝ
    have hψ_int : Integrable ψ μ := by
      have hm : AEStronglyMeasurable ψ μ :=
        hq_int.aestronglyMeasurable.inner
          (aestronglyMeasurable_const.sub hu_star.aestronglyMeasurable)
      refine (hq_int.norm.mul_const (2 * R₁)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      calc |⟪q t, w - u_star t⟫_ℝ|
          ≤ ‖q t‖ * ‖w - u_star t‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖q t‖ * (‖w‖ + ‖u_star t‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖q t‖ * (2 * R₁) := mul_le_mul_of_nonneg_left
            (by linarith [hU_norm w hw, hu_star.norm_le hU_norm ht]) (norm_nonneg _)
    let ψ_mk : ℝ → ℝ := hψ_int.aestronglyMeasurable.mk ψ
    have hmk_meas : Measurable ψ_mk := hψ_int.aestronglyMeasurable.measurable_mk
    have hmk_ae : ψ =ᵐ[μ] ψ_mk := hψ_int.aestronglyMeasurable.ae_eq_mk
    have hnull_n (n : ℕ) : μ {t | ψ_mk t ≤ -(1 / ((n : ℝ) + 1))} = 0 := by
      set E : Set ℝ := {t | ψ_mk t ≤ -(1 / ((n : ℝ) + 1))}
      have hE_meas : MeasurableSet E := hmk_meas measurableSet_Iic
      have hnonneg : 0 ≤ ∫ t in E, ψ t ∂μ := by
        rw [Measure.restrict_restrict hE_meas]
        exact hint w hw E hE_meas
      have hmk_E : ∫ t in E, ψ t ∂μ = ∫ t in E, ψ_mk t ∂μ :=
        integral_congr_ae (ae_restrict_of_ae hmk_ae)
      have hle_const : ∫ t in E, ψ_mk t ∂μ ≤
          ∫ _ in E, (-(1 / ((n : ℝ) + 1))) ∂μ := by
        refine integral_mono_ae (hψ_int.congr hmk_ae).restrict
          (integrable_const _) ?_
        filter_upwards [ae_restrict_mem hE_meas] with t ht using ht
      rw [setIntegral_const, smul_eq_mul] at hle_const
      have hmul_le : 0 ≤ μ.real E * (-(1 / ((n : ℝ) + 1))) := by linarith
      have hneg_c : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
      have hreal0 : μ.real E = 0 :=
        le_antisymm (nonpos_of_mul_nonneg_left hmul_le hneg_c) ENNReal.toReal_nonneg
      exact (measureReal_eq_zero_iff (by finiteness)).mp hreal0
    have hmk_nn : ∀ᵐ t ∂μ, 0 ≤ ψ_mk t := by
      rw [eventually_iff, mem_ae_iff]
      have hsub_union : {t | ¬ 0 ≤ ψ_mk t} ⊆ ⋃ n : ℕ, {t | ψ_mk t ≤ -(1 / ((n : ℝ) + 1))} := by
        intro t ht
        have hlt : ψ_mk t < 0 := not_le.mp ht
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-ψ_mk t))
        refine mem_iUnion.mpr ⟨n, ?_⟩
        change ψ_mk t ≤ -(1 / ((n : ℝ) + 1))
        have hpos : 0 < -ψ_mk t := neg_pos.mpr hlt
        have hn' : 1 / (-ψ_mk t) < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have hmul : 1 < ((n : ℝ) + 1) * (-ψ_mk t) := by
          have h1 := (div_lt_iff₀ hpos).mp hn'
          linarith
        have hdiv : 1 / ((n : ℝ) + 1) < -ψ_mk t := (div_lt_iff₀ (by positivity)).mpr (by linarith)
        linarith
      exact measure_mono_null hsub_union (measure_iUnion_null hnull_n)
    filter_upwards [hmk_ae, hmk_nn] with t heq hnn
    dsimp only [ψ] at heq
    rwa [heq]
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset U
  have hall_D : ∀ᵐ t ∂μ, ∀ d ∈ D, 0 ≤ ⟪q t, d - u_star t⟫_ℝ :=
    (ae_ball_iff hD_cnt).mpr fun d hd ↦ hsingle d (hD_sub hd)
  filter_upwards [hall_D] with t ht w hw
  have hcl : w ∈ closure D := hD_dense hw
  rw [Metric.mem_closure_iff] at hcl
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨d, hdD, hdist⟩ := hcl (ε / (‖q t‖ + 1)) (by positivity)
  have hdiff : |⟪q t, d - w⟫_ℝ| ≤ ε := by
    calc |⟪q t, d - w⟫_ℝ| ≤ ‖q t‖ * ‖d - w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖q t‖ + 1) * (ε / (‖q t‖ + 1)) := by
          rw [← dist_eq_norm, dist_comm]
          exact mul_le_mul (by linarith) hdist.le dist_nonneg (by positivity)
      _ = ε := by field_simp [show (‖q t‖ + 1) ≠ 0 by positivity]
  have hsplit : ⟪q t, d - u_star t⟫_ℝ = ⟪q t, w - u_star t⟫_ℝ + ⟪q t, d - w⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  linarith [ht d hdD, le_of_abs_le hdiff]

private lemma aestronglyMeasurable_clm_apply
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (μ : Measure ℝ) {B : ℝ → W →L[ℝ] H} {v : ℝ → W}
    (hB : AEStronglyMeasurable B μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t ↦ B t (v t)) μ := by
  let bW := stdOrthonormalBasis ℝ W
  have heq : (fun t ↦ B t (v t)) =
      fun t ↦ ∑ i : Fin (Module.finrank ℝ W), ⟪bW i, v t⟫_ℝ • B t (bW i) := by
    ext t; symm
    simpa only [map_sum, map_smul] using congrArg (B t) (bW.sum_repr' (v t))
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hBi : AEStronglyMeasurable (fun t ↦ B t (bW i)) μ :=
    (ContinuousLinearMap.apply ℝ H (bW i)).continuous.comp_aestronglyMeasurable hB
  exact (aestronglyMeasurable_const.inner hv).smul hBi

private lemma aestronglyMeasurable_adjoint_apply
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (μ : Measure ℝ) {B : ℝ → W →L[ℝ] H} {p : ℝ → H}
    (hB : AEStronglyMeasurable B μ) (hp : AEStronglyMeasurable p μ) :
    AEStronglyMeasurable (fun t ↦ (B t).adjoint (p t)) μ := by
  let bW := stdOrthonormalBasis ℝ W
  have heq : (fun t ↦ (B t).adjoint (p t)) =
      fun t ↦ ∑ i : Fin (Module.finrank ℝ W), ⟪p t, B t (bW i)⟫_ℝ • bW i := by
    ext t; symm
    simpa only [ContinuousLinearMap.adjoint_inner_right, real_inner_comm] using
      bW.sum_repr' ((B t).adjoint (p t))
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hBi : AEStronglyMeasurable (fun t ↦ B t (bW i)) μ :=
    (ContinuousLinearMap.apply ℝ H (bW i)).continuous.comp_aestronglyMeasurable hB
  exact (hp.inner hBi).smul_const (bW i)

private lemma isCaratheodoryLipschitzOn_radialProj_comp
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b R_x1 R_u1 K_F : ℝ} (hab : a ≤ b) (hR_x1 : 0 < R_x1) (hK_F : 0 ≤ K_F)
    {U : Set W} (hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_u1)
    {F : H × W → H} (hF_cont : Continuous F)
    (hF_lip_box : LipschitzOnWith ⟨K_F, hK_F⟩ F
      (closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1))
    {v : ℝ → W} (hv : IsAdmissibleControlOn U a b v) :
    IsCaratheodoryLipschitzOn (fun s z ↦ F (radialProj 0 R_x1 z, v s)) a b (fun _ ↦ K_F) := by
  let B_box : Set (H × W) := closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1
  have hB_comp : IsCompact B_box :=
    (isCompact_closedBall 0 R_x1).prod (isCompact_closedBall 0 R_u1)
  obtain ⟨M_F0, hM_F0⟩ := hB_comp.exists_bound_of_continuousOn hF_cont.continuousOn
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hK_F, fun _ ↦ ?_, ?_, ?_⟩
  · exact hF_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk hv.aestronglyMeasurable)
  · refine (integrableOn_const (C := max M_F0 0) (hs := measure_Icc_lt_top.ne)).mono'
      (hF_cont.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk hv.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hM_F0 _ ⟨radialProj_mem_closedBall hR_x1.le 0,
      mem_closedBall_zero_iff.mpr (hv.norm_le hU_norm hs)⟩).trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs z₁ z₂
    have hp₁ : (radialProj 0 R_x1 z₁, v s) ∈ B_box :=
      ⟨radialProj_mem_closedBall hR_x1.le z₁,
        mem_closedBall_zero_iff.mpr (hv.norm_le hU_norm hs)⟩
    have hp₂ : (radialProj 0 R_x1 z₂, v s) ∈ B_box :=
      ⟨radialProj_mem_closedBall hR_x1.le z₂,
        mem_closedBall_zero_iff.mpr (hv.norm_le hU_norm hs)⟩
    have h1 : ‖F (radialProj 0 R_x1 z₁, v s) - F (radialProj 0 R_x1 z₂, v s)‖ ≤
        K_F * dist (radialProj 0 R_x1 z₁, v s) (radialProj 0 R_x1 z₂, v s) := by
      have hr := hF_lip_box.dist_le_mul _ hp₁ _ hp₂
      rw [dist_eq_norm] at hr
      exact hr
    have hdist_prod : dist (radialProj 0 R_x1 z₁, v s) (radialProj 0 R_x1 z₂, v s) =
        dist (radialProj 0 R_x1 z₁) (radialProj 0 R_x1 z₂) := by simp [Prod.dist_eq]
    have h2 : dist (radialProj 0 R_x1 z₁) (radialProj 0 R_x1 z₂) ≤ ‖z₁ - z₂‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
        (lipschitzWith_one_radialProj (0 : H) hR_x1.le).dist_le_mul z₁ z₂
    exact h1.trans (mul_le_mul_of_nonneg_left (hdist_prod ▸ h2) hK_F)

private lemma exists_clamped_forwardSol_norm_sub_le
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b R_x0 R_u1 K_F : ℝ} (hab : a ≤ b) (hR_x0 : 0 ≤ R_x0) (hR_u1 : 0 ≤ R_u1)
    (hK_F : 0 ≤ K_F) {U : Set W} (hU_conv : Convex ℝ U) (hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_u1)
    {F : H × W → H} (hF_cont : Continuous F)
    (hF_lip_box : LipschitzOnWith ⟨K_F, hK_F⟩ F
      (closedBall (0 : H) (R_x0 + 1) ×ˢ closedBall (0 : W) R_u1))
    {x₀ : H} {x_star : ℝ → H} {u_star u : ℝ → W}
    (hu_star : IsAdmissibleControlOn U a b u_star)
    (hx_star_cont : ContinuousOn x_star (Icc a b))
    (hx_star_bound : ∀ t ∈ Icc a b, ‖x_star t‖ ≤ R_x0)
    (hx_star_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, F (x_star s, u_star s))
    (hu : IsAdmissibleControlOn U a b u)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hε_small :
      ε < 1 / (2 * (2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a)) + 1))) :
    let u_eps : ℝ → W := fun s ↦ (1 - ε) • u_star s + ε • u s
    let F_cl_eps : ℝ → H → H := fun s z ↦ F (radialProj 0 (R_x0 + 1) z, u_eps s)
    ∃ x_cl : ℝ → H,
      IsCaratheodoryLipschitzOn F_cl_eps a b (fun _ ↦ K_F) ∧
      ContinuousOn x_cl (Icc a b) ∧ x_cl a = x₀ ∧
      (∀ t ∈ Icc a b, x_cl t = x₀ + ∫ s in a..t, F_cl_eps s (x_cl s)) ∧
      (∀ t ∈ Icc a b, x_cl t = x₀ + ∫ s in a..t, F (x_cl s, u_eps s)) ∧
      (∀ t ∈ Icc a b,
        ‖x_cl t - x_star t‖ ≤
          (2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a))) * ε) ∧
      (2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a))) * ε ≤ 1 / 2 := by
  intro u_eps F_cl_eps
  let R_x1 : ℝ := R_x0 + 1
  have hR_x1_pos : 0 < R_x1 := by positivity
  let B_box : Set (H × W) := closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1
  set C_gr : ℝ := 2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a))
  have hC_gr0 : 0 ≤ C_gr := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  have hstar_in_box {t : ℝ} (ht : t ∈ Icc a b) : (x_star t, u_star t) ∈ B_box := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,
      mem_closedBall_zero_iff.mpr (hu_star.norm_le hU_norm ht)⟩
    linarith [hx_star_bound t ht]
  have hu_eps : IsAdmissibleControlOn U a b u_eps :=
    hu_star.convexComb hU_conv hu hε_pos.le hε_le1
  have hu_diff_norm (s : ℝ) (hs : s ∈ Icc a b) : ‖u_eps s - u_star s‖ ≤ 2 * R_u1 * ε := by
    have hsub_u : u_eps s - u_star s = ε • (u s - u_star s) := by dsimp [u_eps]; module
    rw [hsub_u, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
    calc ‖u s - u_star s‖ ≤ ‖u s‖ + ‖u_star s‖ := norm_sub_le _ _
      _ ≤ 2 * R_u1 := by linarith [hu.norm_le hU_norm hs, hu_star.norm_le hU_norm hs]
  let F_cl_0 : ℝ → H → H := fun s z ↦ F (radialProj 0 R_x1 z, u_star s)
  have hc_eps : IsCaratheodoryLipschitzOn F_cl_eps a b (fun _ ↦ K_F) :=
    isCaratheodoryLipschitzOn_radialProj_comp hab hR_x1_pos hK_F hU_norm hF_cont hF_lip_box hu_eps
  have hc_0 : IsCaratheodoryLipschitzOn F_cl_0 a b (fun _ ↦ K_F) :=
    isCaratheodoryLipschitzOn_radialProj_comp hab hR_x1_pos hK_F hU_norm hF_cont hF_lip_box
      hu_star
  let x_cl := hc_eps.forwardSol x₀
  have hcla0 : x_cl a = x₀ := hc_eps.forwardSol_initial x₀
  have hx_star_cl_sol :
      ∀ t ∈ Icc a b, x_star t = x_star a + ∫ s in a..t, F_cl_0 s (x_star s) := by
    have hxa : x_star a = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hx_star_sol a (left_mem_Icc.mpr hab)
    intro t ht
    rw [hxa, hx_star_sol t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [F_cl_0, radialProj_eq_self (hstar_in_box ⟨hs.1, hs.2.trans ht.2⟩).1]
  have hx_cl_sol' : ∀ t ∈ Icc a b, x_cl t = x_cl a + ∫ s in a..t, F_cl_eps s (x_cl s) :=
    fun t ht ↦ hcla0 ▸ hc_eps.forwardSol_eq_add_intervalIntegral x₀ t ht
  have hcl_gronwall : ∀ t ∈ Icc a b, ‖x_cl t - x_star t‖ ≤ C_gr * ε := by
    intro t ht
    have hxa : x_star a = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hx_star_sol a (left_mem_Icc.mpr hab)
    have hbnd := norm_sub_le_of_eq_add_intervalIntegral (x₁ := x_cl) (x₂ := x_star) hc_eps
      (hc_eps.continuousOn_forwardSol x₀) hx_star_cont
      (hc_0.integrableOn_comp hx_star_cont) hx_cl_sol' hx_star_cl_sol t ht
    rw [hcla0, hxa, sub_self, norm_zero, zero_add] at hbnd
    have hint_diff : IntervalIntegrable
        (fun s ↦ ‖F_cl_eps s (x_star s) - F_cl_0 s (x_star s)‖) volume a t := by
      have hIcc : IntegrableOn
          (fun s ↦ ‖F_cl_eps s (x_star s) - F_cl_0 s (x_star s)‖) (Icc a b) :=
        ((hc_eps.integrableOn_comp hx_star_cont).sub
          (hc_0.integrableOn_comp hx_star_cont)).norm
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hIcc.mono_set (Icc_subset_Icc_right ht.2))
    have hmono := intervalIntegral.integral_mono_on ht.1 hint_diff
      (intervalIntegrable_const (c := 2 * K_F * R_u1 * ε)) fun s hsI ↦ by
        have hs_ab : s ∈ Icc a b := ⟨hsI.1, hsI.2.trans ht.2⟩
        dsimp only [F_cl_eps, F_cl_0, R_x1]
        rw [radialProj_eq_self (hstar_in_box hs_ab).1]
        have hr := hF_lip_box.dist_le_mul (x_star s, u_eps s)
          ⟨(hstar_in_box hs_ab).1, mem_closedBall_zero_iff.mpr (hu_eps.norm_le hU_norm hs_ab)⟩
          (x_star s, u_star s) (hstar_in_box hs_ab)
        have hd_prod : dist (x_star s, u_eps s) (x_star s, u_star s) =
            ‖u_eps s - u_star s‖ := by simp [dist_eq_norm]
        rw [dist_eq_norm, hd_prod] at hr
        calc ‖F (x_star s, u_eps s) - F (x_star s, u_star s)‖
            ≤ K_F * ‖u_eps s - u_star s‖ := hr
          _ ≤ K_F * (2 * R_u1 * ε) := mul_le_mul_of_nonneg_left (hu_diff_norm s hs_ab) hK_F
          _ = 2 * K_F * R_u1 * ε := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hint_le : (∫ s in a..t, ‖F_cl_eps s (x_star s) - F_cl_0 s (x_star s)‖) ≤
        2 * K_F * R_u1 * (b - a) * ε := by
      calc _ ≤ (t - a) * (2 * K_F * R_u1 * ε) := hmono
        _ ≤ (b - a) * (2 * K_F * R_u1 * ε) := mul_le_mul_of_nonneg_right
            (sub_le_sub_right ht.2 a)
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK_F) hR_u1) hε_pos.le)
        _ = 2 * K_F * R_u1 * (b - a) * ε := by ring
    have hexp_le : Real.exp (∫ _ in a..t, K_F) ≤ Real.exp (K_F * (b - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK_F)
    have hnn : 0 ≤ ∫ s in a..t, ‖F_cl_eps s (x_star s) - F_cl_0 s (x_star s)‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    exact hbnd.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
      (hnn.trans hint_le)).trans_eq (by dsimp [C_gr]; ring))
  have hC_eps_half : C_gr * ε ≤ 1 / 2 := by
    have hp : 0 < C_gr + 1 := by positivity
    have hlt' : (C_gr + 1) * ε < (C_gr + 1) * (1 / (2 * (C_gr + 1))) :=
      mul_lt_mul_of_pos_left hε_small hp
    have heq_half : (C_gr + 1) * (1 / (2 * (C_gr + 1))) = 1 / 2 := by field_simp [hp.ne']
    nlinarith [hε_pos]
  have hx_cl_ball (t : ℝ) (ht : t ∈ Icc a b) : x_cl t ∈ closedBall (0 : H) (R_x0 + 1) := by
    rw [mem_closedBall_zero_iff]
    linarith [hcl_gronwall t ht, norm_sub_norm_le (x_cl t) (x_star t), hx_star_bound t ht]
  have hx_cl_unclamped : ∀ t ∈ Icc a b, x_cl t = x₀ + ∫ s in a..t, F (x_cl s, u_eps s) := by
    intro t ht
    have hsol_t := hc_eps.forwardSol_eq_add_intervalIntegral x₀ t ht
    change x_cl t = x₀ + ∫ s in a..t, F_cl_eps s (x_cl s) at hsol_t
    rw [hsol_t]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [F_cl_eps]
    rw [radialProj_eq_self (hx_cl_ball s ⟨hs.1, hs.2.trans ht.2⟩)]
  exact ⟨x_cl, hc_eps, hc_eps.continuousOn_forwardSol x₀, hcla0,
    hc_eps.forwardSol_eq_add_intervalIntegral x₀, hx_cl_unclamped, hcl_gronwall, hC_eps_half⟩

private lemma perturbed_sol_norm_sub_le_and_mem_box
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b R_x0 R_u1 K_F : ℝ} (hab : a ≤ b) (hR_x0 : 0 ≤ R_x0) (hR_u1 : 0 ≤ R_u1)
    (hK_F : 0 ≤ K_F) {U : Set W} (hU_conv : Convex ℝ U) (hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_u1)
    {F : H × W → H} (hF_cont : Continuous F)
    (hF_lip_box : LipschitzOnWith ⟨K_F, hK_F⟩ F
      (closedBall (0 : H) (R_x0 + 1) ×ˢ closedBall (0 : W) R_u1))
    {x₀ : H} {x_star : ℝ → H} {u_star u : ℝ → W}
    (hu_star : IsAdmissibleControlOn U a b u_star)
    (hx_star_cont : ContinuousOn x_star (Icc a b))
    (hx_star_bound : ∀ t ∈ Icc a b, ‖x_star t‖ ≤ R_x0)
    (hx_star_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, F (x_star s, u_star s))
    (hu : IsAdmissibleControlOn U a b u)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hε_small :
      ε < 1 / (2 * (2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a)) + 1)))
    {x_eps : ℝ → H} (hx_eps_cont : ContinuousOn x_eps (Icc a b))
    (hx_eps_sol : ∀ t ∈ Icc a b,
      x_eps t = x₀ + ∫ s in a..t, F (x_eps s, (1 - ε) • u_star s + ε • u s)) :
    (∀ t ∈ Icc a b,
      ‖x_eps t - x_star t‖ ≤
        (2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a))) * ε) ∧
      (∀ t ∈ Icc a b,
        (x_eps t, (1 - ε) • u_star t + ε • u t) ∈
          closedBall (0 : H) (R_x0 + 1) ×ˢ closedBall (0 : W) R_u1) := by
  set R_x1 : ℝ := R_x0 + 1
  let u_eps : ℝ → W := fun s ↦ (1 - ε) • u_star s + ε • u s
  let F_cl_eps : ℝ → H → H := fun s z ↦ F (radialProj 0 R_x1 z, u_eps s)
  have hu_eps : IsAdmissibleControlOn U a b u_eps :=
    hu_star.convexComb hU_conv hu hε_pos.le hε_le1
  obtain ⟨x_cl, hc_eps, hx_cl_cont, hcla0, hx_cl_sol0, -, hcl_gronwall, hC_eps_half⟩ :=
    exists_clamped_forwardSol_norm_sub_le hab hR_x0 hR_u1 hK_F hU_conv hU_norm hF_cont hF_lip_box
      hu_star hx_star_cont hx_star_bound hx_star_sol hu hε_pos hε_le1 hε_small
  have hx_cl_sol' : ∀ t ∈ Icc a b, x_cl t = x_cl a + ∫ s in a..t, F_cl_eps s (x_cl s) :=
    fun t ht ↦ hcla0 ▸ hx_cl_sol0 t ht
  let S_eq : Set ℝ := {c ∈ Icc a b | ∀ t ∈ Icc a c, x_eps t ∈ closedBall (0 : H) R_x1}
  have ha_Seq : a ∈ S_eq := ⟨left_mem_Icc.mpr hab, fun t ht ↦ by
    rw [le_antisymm ht.2 ht.1, hx_eps_sol a (left_mem_Icc.mpr hab),
      intervalIntegral.integral_same, add_zero]
    have hxa : x_star a = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hx_star_sol a (left_mem_Icc.mpr hab)
    rw [← hxa, mem_closedBall_zero_iff]
    linarith [hx_star_bound a (left_mem_Icc.mpr hab)]⟩
  have hSeq_bdd : BddAbove S_eq := ⟨b, fun _ hc ↦ hc.1.2⟩
  set T_eq : ℝ := sSup S_eq
  have hT_Icc : T_eq ∈ Icc a b :=
    ⟨le_csSup hSeq_bdd ha_Seq, csSup_le ⟨a, ha_Seq⟩ fun _ hc ↦ hc.1.2⟩
  have hT_Seq : T_eq ∈ S_eq := by
    refine ⟨hT_Icc, fun t ht ↦ ?_⟩
    rcases ht.2.eq_or_lt with rfl | htT
    · by_contra hnot
      obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.mem_nhds_iff.mp
        (isClosed_closedBall.isOpen_compl.mem_nhds hnot)
      obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousWithinAt_iff.mp
        (hx_eps_cont T_eq hT_Icc) δ hδ_pos
      obtain ⟨c, hcS, hc_gt⟩ := exists_lt_of_lt_csSup ⟨a, ha_Seq⟩ (sub_lt_self T_eq hη_pos)
      have hcT : c ≤ T_eq := le_csSup hSeq_bdd hcS
      have hdist : dist (x_eps c) (x_eps T_eq) < δ := hη_cont hcS.1 (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcT)]; linarith)
      exact hδ_disj hdist (hcS.2 c ⟨hcS.1.1, le_rfl⟩)
    · obtain ⟨c, hcS, htc⟩ := exists_lt_of_lt_csSup ⟨a, ha_Seq⟩ htT
      exact hcS.2 t ⟨ht.1, htc.le⟩
  have heq_on_T : EqOn x_eps x_cl (Icc a T_eq) := by
    have hc_eps_sub : IsCaratheodoryLipschitzOn F_cl_eps a T_eq (fun _ ↦ K_F) :=
      ⟨hT_Icc.1, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ hK_F,
        fun z ↦ (hc_eps.aestronglyMeasurable z).mono_set (Icc_subset_Icc_right hT_Icc.2),
        hc_eps.integrableOn_zero.mono_set (Icc_subset_Icc_right hT_Icc.2),
        ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hT_Icc.2) le_rfl)
          hc_eps.ae_lipschitz⟩
    have hxa0 : x_eps a = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hx_eps_sol a (left_mem_Icc.mpr hab)
    have h1 : ∀ t ∈ Icc a T_eq, x_eps t = x_eps a + ∫ s in a..t, F_cl_eps s (x_eps s) := by
      intro t ht
      rw [hxa0, hx_eps_sol t ⟨ht.1, ht.2.trans hT_Icc.2⟩]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [F_cl_eps, u_eps, radialProj_eq_self (hT_Seq.2 s ⟨hs.1, hs.2.trans ht.2⟩)]
    have h2 : ∀ t ∈ Icc a T_eq, x_cl t = x_cl a + ∫ s in a..t, F_cl_eps s (x_cl s) :=
      fun t ht ↦ hx_cl_sol' t ⟨ht.1, ht.2.trans hT_Icc.2⟩
    intro t ht
    have hb0 := norm_sub_le_of_eq_add_intervalIntegral (x₁ := x_eps) (x₂ := x_cl) hc_eps_sub
      (hx_eps_cont.mono (Icc_subset_Icc_right hT_Icc.2))
      (hx_cl_cont.mono (Icc_subset_Icc_right hT_Icc.2))
      (hc_eps_sub.integrableOn_comp (hx_cl_cont.mono (Icc_subset_Icc_right hT_Icc.2)))
      h1 h2 t ht
    rw [hxa0, hcla0, sub_self, norm_zero, zero_add] at hb0
    have hb0' : ‖x_eps t - x_cl t‖ ≤ 0 := by
      simpa only [sub_self, norm_zero, intervalIntegral.integral_zero, zero_mul] using hb0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb0')
  have hTb_eq : T_eq = b := by
    by_contra hne
    have hlt : T_eq < b := lt_of_le_of_ne hT_Icc.2 hne
    have hxT_norm : ‖x_eps T_eq‖ ≤ R_x0 + 1 / 2 := by
      rw [heq_on_T ⟨hT_Icc.1, le_rfl⟩]
      have hd := hcl_gronwall T_eq hT_Icc
      have hxs : ‖x_star T_eq‖ ≤ R_x0 := hx_star_bound T_eq hT_Icc
      linarith [norm_sub_norm_le (x_cl T_eq) (x_star T_eq)]
    obtain ⟨η, hη_pos, hη_close⟩ := Metric.continuousWithinAt_iff.mp
      (hx_eps_cont T_eq hT_Icc) (1 / 2) (by norm_num)
    set c : ℝ := min b (T_eq + η / 2)
    have hc_gt : T_eq < c := lt_min hlt (by linarith)
    have hc_Icc : c ∈ Icc a b := ⟨hT_Icc.1.trans hc_gt.le, min_le_left _ _⟩
    have hc_in : c ∈ S_eq := by
      refine ⟨hc_Icc, fun s hs ↦ ?_⟩
      rcases le_or_gt s T_eq with hsT | hTs
      · exact hT_Seq.2 s ⟨hs.1, hsT⟩
      · have hs_Icc : s ∈ Icc a b := ⟨hs.1, hs.2.trans hc_Icc.2⟩
        have hs_dist : dist s T_eq < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hTs.le)]
          linarith [min_le_right b (T_eq + η / 2), hs.2]
        have hx_dist : ‖x_eps s - x_eps T_eq‖ < 1 / 2 := by
          simpa only [dist_eq_norm] using hη_close hs_Icc hs_dist
        rw [mem_closedBall_zero_iff]
        linarith [norm_sub_norm_le (x_eps s) (x_eps T_eq)]
    exact (not_le_of_gt hc_gt) (le_csSup hSeq_bdd hc_in)
  have hx_eq_all : EqOn x_eps x_cl (Icc a b) := hTb_eq ▸ heq_on_T
  have hx_ball_all : ∀ t ∈ Icc a b, x_eps t ∈ closedBall (0 : H) R_x1 := hTb_eq ▸ hT_Seq.2
  exact ⟨fun t ht ↦ hx_eq_all ht ▸ hcl_gronwall t ht, fun t ht ↦ ⟨hx_ball_all t ht,
    mem_closedBall_zero_iff.mpr (hu_eps.norm_le hU_norm ht)⟩⟩

private lemma integral_variational_ineq_of_bounded_deriv
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b R_x1 R_u1 K_F K_L C_gr δ₁ : ℝ} (hab : a ≤ b)
    (hK_F : 0 ≤ K_F) (hK_L : 0 ≤ K_L) (hC_gr0 : 0 ≤ C_gr)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le1 : δ₁ ≤ 1)
    {U : Set W} (hU_conv : Convex ℝ U) (hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_u1)
    {F : H × W → H} (hF : ContDiff ℝ 1 F) {L : H × W → ℝ} (hL : ContDiff ℝ 1 L)
    {x₀ : H} {x_star p : ℝ → H} {u_star u : ℝ → W}
    (hu_star : IsAdmissibleControlOn U a b u_star)
    (hx_star_cont : ContinuousOn x_star (Icc a b))
    (hx_star_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, F (x_star s, u_star s))
    (hstar_in_box : ∀ {t : ℝ}, t ∈ Icc a b →
      (x_star t, u_star t) ∈ closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1)
    {A : ℝ → H →L[ℝ] H} {B_op : ℝ → W →L[ℝ] H} {g_L : ℝ → H} {q_L : ℝ → W}
    (hfderiv_F_split : ∀ t ∈ Icc a b, ∀ (dx : H) (dw : W),
      fderiv ℝ F (x_star t, u_star t) (dx, dw) = A t dx + B_op t dw)
    (hfderiv_L_split : ∀ t ∈ Icc a b, ∀ (dx : H) (dw : W),
      fderiv ℝ L (x_star t, u_star t) (dx, dw) = ⟪g_L t, dx⟫_ℝ + ⟪q_L t, dw⟫_ℝ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hB_meas : AEStronglyMeasurable B_op (volume.restrict (Icc a b)))
    (hgL_meas : AEStronglyMeasurable g_L (volume.restrict (Icc a b)))
    (hqL_meas : AEStronglyMeasurable q_L (volume.restrict (Icc a b)))
    (hA_bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ K_F)
    (hB_bound : ∀ t ∈ Icc a b, ‖B_op t‖ ≤ K_F)
    (hgL_bound : ∀ t ∈ Icc a b, ‖g_L t‖ ≤ K_L)
    (hAnorm_int : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hgL_int : IntegrableOn g_L (Icc a b))
    (hqL_int : IntegrableOn q_L (Icc a b))
    (hp_cont : ContinuousOn p (Icc a b)) (hpb : p b = 0)
    (hp_sol : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, ((A s).adjoint (p s) + g_L s))
    (hu : IsAdmissibleControlOn U a b u)
    (hpert_box : ∀ ε ∈ Ioo (0 : ℝ) δ₁,
      ∃ x_eps : ℝ → H, ContinuousOn x_eps (Icc a b) ∧
        (∀ t ∈ Icc a b,
          x_eps t = x₀ + ∫ s in a..t, F (x_eps s, (1 - ε) • u_star s + ε • u s)) ∧
        ((∫ t in a..b, L (x_star t, u_star t)) ≤
          ∫ t in a..b, L (x_eps t, (1 - ε) • u_star t + ε • u t)) ∧
        (∀ t ∈ Icc a b, ‖x_eps t - x_star t‖ ≤ C_gr * ε) ∧
        (∀ t ∈ Icc a b,
          (x_eps t, (1 - ε) • u_star t + ε • u t) ∈
            closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1)) :
    0 ≤ ∫ t in a..b, ⟪q_L t + (B_op t).adjoint (p t), u t - u_star t⟫_ℝ := by
  let μ := volume.restrict (Icc a b)
  let B_box : Set (H × W) := closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1
  have hB_comp : IsCompact B_box :=
    (isCompact_closedBall 0 R_x1).prod (isCompact_closedBall 0 R_u1)
  have hB_conv : Convex ℝ B_box :=
    (convex_closedBall 0 R_x1).prod (convex_closedBall 0 R_u1)
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hL_diff : Differentiable ℝ L := hL.differentiable one_ne_zero
  have hdF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hdL_cont : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  have hBu_int : IntegrableOn (fun t ↦ B_op t (u t - u_star t)) (Icc a b) := by
    refine (integrableOn_const (C := K_F * (2 * R_u1)) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_clm_apply μ hB_meas
        (hu.aestronglyMeasurable.sub hu_star.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hub_t : ‖u t - u_star t‖ ≤ 2 * R_u1 :=
      (norm_sub_le _ _).trans (by
        have h1 := hu.norm_le hU_norm ht
        have h2 := hu_star.norm_le hU_norm ht
        linarith)
    calc ‖B_op t (u t - u_star t)‖
        ≤ ‖B_op t‖ * ‖u t - u_star t‖ := (B_op t).le_opNorm _
      _ ≤ K_F * (2 * R_u1) := mul_le_mul (hB_bound t ht) hub_t (norm_nonneg _) hK_F
  have hlin_cara := isCaratheodoryLipschitzOn_linear hab hA_meas hAnorm_int hBu_int
  let y := hlin_cara.forwardSol 0
  have hy_cont : ContinuousOn y (Icc a b) := hlin_cara.continuousOn_forwardSol 0
  have hy0 : y a = 0 := hlin_cara.forwardSol_initial 0
  have hy_sol : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, (A s (y s) + B_op s (u s - u_star s)) :=
    fun t ht ↦ by rw [hy0]; exact hlin_cara.forwardSol_eq_add_intervalIntegral 0 t ht
  have hF_u_int (v : ℝ → W) (hv : IsAdmissibleControlOn U a b v)
      (z : ℝ → H) (hz : ContinuousOn z (Icc a b)) :
      IntegrableOn (fun s ↦ F (z s, v s)) (Icc a b) := by
    obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
    let B_z : Set (H × W) := closedBall 0 (max M_z 0) ×ˢ closedBall 0 R_u1
    have hBz_comp : IsCompact B_z :=
      (isCompact_closedBall 0 (max M_z 0)).prod (isCompact_closedBall 0 R_u1)
    obtain ⟨M_Fz, hM_Fz⟩ := hBz_comp.exists_bound_of_continuousOn hF.continuous.continuousOn
    refine (integrableOn_const (C := max M_Fz 0) (hs := measure_Icc_lt_top.ne)).mono'
      (hF.continuous.comp_aestronglyMeasurable
        ((hz.aestronglyMeasurable measurableSet_Icc).prodMk hv.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hM_Fz _ ⟨mem_closedBall_zero_iff.mpr ((hM_z s hs).trans (le_max_left _ _)),
      mem_closedBall_zero_iff.mpr (hv.norm_le hU_norm hs)⟩).trans (le_max_left _ _)
  have hL_u_int (v : ℝ → W) (hv : IsAdmissibleControlOn U a b v)
      (z : ℝ → H) (hz : ContinuousOn z (Icc a b)) :
      IntervalIntegrable (fun s ↦ L (z s, v s)) volume a b := by
    obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
    let B_z : Set (H × W) := closedBall 0 (max M_z 0) ×ˢ closedBall 0 R_u1
    have hBz_comp : IsCompact B_z :=
      (isCompact_closedBall 0 (max M_z 0)).prod (isCompact_closedBall 0 R_u1)
    obtain ⟨M_Lz, hM_Lz⟩ := hBz_comp.exists_bound_of_continuousOn hL.continuous.continuousOn
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      (integrableOn_const (C := max M_Lz 0) (hs := measure_Icc_lt_top.ne)).mono'
        (hL.continuous.comp_aestronglyMeasurable
          ((hz.aestronglyMeasurable measurableSet_Icc).prodMk hv.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hM_Lz _ ⟨mem_closedBall_zero_iff.mpr ((hM_z s hs).trans (le_max_left _ _)),
      mem_closedBall_zero_iff.mpr (hv.norm_le hU_norm hs)⟩).trans (le_max_left _ _)
  by_contra hneg
  push Not at hneg
  set I_val : ℝ := ∫ t in a..b, ⟪q_L t + (B_op t).adjoint (p t), u t - u_star t⟫_ℝ
  have hI_neg : I_val < 0 := hneg
  have hdual_eq : (∫ t in a..b, (⟪g_L t, y t⟫_ℝ + ⟪q_L t, u t - u_star t⟫_ℝ)) = I_val := by
    have hid := inner_adjoint_sub_eq_integral hab hA_meas hAnorm_int hBu_int hgL_int
      hy_cont hp_cont hy_sol hp_sol
    rw [hpb, hy0, inner_zero_left, inner_zero_right, sub_self] at hid
    have hgy_int : IntervalIntegrable (fun t ↦ ⟪g_L t, y t⟫_ℝ) volume a b := by
      obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
        ((hgL_int.norm).mul_const (max M_y 0)).mono'
          (hgL_meas.inner (hy_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hM_y t ht).trans (le_max_left _ _)) (norm_nonneg _))
    have hpBu_int : IntervalIntegrable (fun t ↦ ⟪p t, B_op t (u t - u_star t)⟫_ℝ) volume a b := by
      obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
        ((hBu_int.norm).mul_const (max M_p 0)).mono'
          ((hp_cont.aestronglyMeasurable measurableSet_Icc).inner
            hBu_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, real_inner_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hM_p t ht).trans (le_max_left _ _)) (norm_nonneg _))
    have hqLu_int : IntervalIntegrable (fun t ↦ ⟪q_L t, u t - u_star t⟫_ℝ) volume a b := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
        ((hqL_int.norm).mul_const (2 * R_u1)).mono'
          (hqL_meas.inner (hu.aestronglyMeasurable.sub hu_star.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      have hub_t : ‖u t - u_star t‖ ≤ 2 * R_u1 :=
        (norm_sub_le _ _).trans (by
          have h1 := hu.norm_le hU_norm ht
          have h2 := hu_star.norm_le hU_norm ht
          linarith)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hub_t (norm_nonneg _))
    have hgy_eq_pBu : (∫ t in a..b, ⟪g_L t, y t⟫_ℝ) =
        ∫ t in a..b, ⟪(B_op t).adjoint (p t), u t - u_star t⟫_ℝ := by
      rw [intervalIntegral.integral_sub hpBu_int hgy_int] at hid
      have heq1 : (∫ t in a..b, ⟪g_L t, y t⟫_ℝ) =
          ∫ t in a..b, ⟪p t, B_op t (u t - u_star t)⟫_ℝ := by linarith
      rw [heq1]
      exact intervalIntegral.integral_congr fun t _ ↦
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    have hpBu_adj_int : IntervalIntegrable
        (fun t ↦ ⟪(B_op t).adjoint (p t), u t - u_star t⟫_ℝ) volume a b :=
      hpBu_int.congr fun t _ ↦ (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    dsimp only [I_val]
    simp_rw [inner_add_left]
    rw [intervalIntegral.integral_add hgy_int hqLu_int,
      intervalIntegral.integral_add hqLu_int hpBu_adj_int, hgy_eq_pBu, add_comm]
  have hab_gt : a < b := by
    rcases hab.eq_or_lt with rfl | hlt
    · simp [I_val] at hI_neg
    · exact hlt
  have hba_pos : 0 < b - a := sub_pos.mpr hab_gt
  set M_step : ℝ := max C_gr (2 * R_u1) + 1
  have hM_step_pos : 0 < M_step := by positivity
  set C_scale : ℝ := (b - a) * M_step * (K_L * (b - a) * Real.exp (K_F * (b - a)) + 1)
  have hC_scale_pos : 0 < C_scale := by positivity
  set η_tol : ℝ := (-I_val / 2) / C_scale
  have hη_pos : 0 < η_tol := div_pos (by linarith) hC_scale_pos
  have hdF_uc := hB_comp.uniformContinuousOn_of_continuous hdF_cont.continuousOn
  have hdL_uc := hB_comp.uniformContinuousOn_of_continuous hdL_cont.continuousOn
  obtain ⟨ρ_F, hρ_F_pos, hρ_F⟩ := Metric.uniformContinuousOn_iff.mp hdF_uc η_tol hη_pos
  obtain ⟨ρ_L, hρ_L_pos, hρ_L⟩ := Metric.uniformContinuousOn_iff.mp hdL_uc η_tol hη_pos
  set ρ : ℝ := min ρ_F ρ_L
  have hρ_pos : 0 < ρ := lt_min hρ_F_pos hρ_L_pos
  set ε : ℝ := min (δ₁ / 2) (ρ / (2 * M_step))
  have hε_pos : 0 < ε := lt_min (half_pos hδ₁_pos) (div_pos hρ_pos (by positivity))
  have hε_lt_δ₁ : ε < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  obtain ⟨x_eps, hx_eps_cont, hx_eps_sol, hL_opt, hx_diff_le, hx_in_box⟩ :=
    hpert_box ε ⟨hε_pos, hε_lt_δ₁⟩
  let u_eps : ℝ → W := fun s ↦ (1 - ε) • u_star s + ε • u s
  have hε_le1 : ε ≤ 1 := hε_lt_δ₁.le.trans hδ₁_le1
  have hu_eps : IsAdmissibleControlOn U a b u_eps :=
    hu_star.convexComb hU_conv hu hε_pos.le hε_le1
  let z_eps : ℝ → H := fun s ↦ ε⁻¹ • (x_eps s - x_star s)
  have hz_eps_cont : ContinuousOn z_eps (Icc a b) :=
    (hx_eps_cont.sub hx_star_cont).const_smul ε⁻¹
  have hstep_norm (s : ℝ) (hs : s ∈ Icc a b) :
      ‖(x_eps s, u_eps s) - (x_star s, u_star s)‖ ≤ M_step * ε := by
    have h1 : ‖x_eps s - x_star s‖ ≤ M_step * ε :=
      (hx_diff_le s hs).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hε_pos.le)
    have hsub_u : u_eps s - u_star s = ε • (u s - u_star s) := by dsimp [u_eps]; module
    have h2 : ‖u_eps s - u_star s‖ ≤ M_step * ε := by
      rw [hsub_u, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
      have hub_s : ‖u s - u_star s‖ ≤ 2 * R_u1 :=
        (norm_sub_le _ _).trans (by
          have ha1 := hu.norm_le hU_norm hs
          have ha2 := hu_star.norm_le hU_norm hs
          linarith)
      exact hub_s.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    rw [Prod.norm_def]
    exact max_le h1 h2
  have hstep_lt_ρ (s : ℝ) (hs : s ∈ Icc a b) :
      ‖(x_eps s, u_eps s) - (x_star s, u_star s)‖ < ρ := by
    have h1 : M_step * ε ≤ ρ / 2 := by
      have hle : ε ≤ ρ / (2 * M_step) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle hM_step_pos.le
      have heq_ρ : M_step * (ρ / (2 * M_step)) = ρ / 2 := by field_simp [hM_step_pos.ne']
      linarith
    exact (hstep_norm s hs).trans_lt (h1.trans_lt (half_lt_self hρ_pos))
  have hrem_F (s : ℝ) (hs : s ∈ Icc a b) :
      ‖ε⁻¹ • (F (x_eps s, u_eps s) - F (x_star s, u_star s)) -
        (A s (z_eps s) + B_op s (u s - u_star s))‖ ≤ η_tol * M_step := by
    set p₀ : H × W := (x_star s, u_star s)
    set p₁ : H × W := (x_eps s, u_eps s)
    have hseg_sub : segment ℝ p₀ p₁ ⊆ B_box :=
      hB_conv.segment_subset (hstar_in_box hs) (hx_in_box s hs)
    have hseg_conv : Convex ℝ (segment ℝ p₀ p₁) := convex_segment p₀ p₁
    have hdF_diff : ∀ q ∈ segment ℝ p₀ p₁, ‖fderiv ℝ F q - fderiv ℝ F p₀‖ ≤ η_tol := by
      intro q hq
      have hdist_q : dist q p₀ < ρ := by
        rw [segment_eq_image] at hq
        obtain ⟨θ, hθ, rfl⟩ := hq
        rw [dist_eq_norm, show (1 - θ) • p₀ + θ • p₁ - p₀ = θ • (p₁ - p₀) by module,
          norm_smul, Real.norm_of_nonneg hθ.1]
        calc θ * ‖p₁ - p₀‖ ≤ 1 * ‖p₁ - p₀‖ :=
              mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
          _ < ρ := by simpa only [one_mul] using hstep_lt_ρ s hs
      have hr := hρ_F q (hseg_sub hq) p₀ (hstar_in_box hs)
        (hdist_q.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at hr
      exact hr.le
    have hmvt := hseg_conv.norm_image_sub_le_of_norm_fderiv_le'
      (fun q _ ↦ hF_diff q) hdF_diff (left_mem_segment ℝ p₀ p₁) (right_mem_segment ℝ p₀ p₁)
    have hlin_eq : ε⁻¹ • fderiv ℝ F p₀ (p₁ - p₀) =
        A s (z_eps s) + B_op s (u s - u_star s) := by
      have hp_diff : p₁ - p₀ = (x_eps s - x_star s, ε • (u s - u_star s)) := by
        ext <;> simp [p₀, p₁, u_eps]; module
      rw [hp_diff, ← map_smul, Prod.smul_mk, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      exact hfderiv_F_split s hs (z_eps s) (u s - u_star s)
    rw [← hlin_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
    calc ε⁻¹ * ‖F p₁ - F p₀ - fderiv ℝ F p₀ (p₁ - p₀)‖
        ≤ ε⁻¹ * (η_tol * ‖p₁ - p₀‖) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hε_pos.le)
      _ ≤ ε⁻¹ * (η_tol * (M_step * ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hstep_norm s hs) hη_pos.le)
            (inv_nonneg.mpr hε_pos.le)
      _ = η_tol * M_step := by field_simp [hε_pos.ne']
  have hz_eps_sol : ∀ t ∈ Icc a b, z_eps t = z_eps a +
      ∫ s in a..t, ε⁻¹ • (F (x_eps s, u_eps s) - F (x_star s, u_star s)) := by
    intro t ht
    have hza : z_eps a = 0 := by
      simp [z_eps, hx_eps_sol a (left_mem_Icc.mpr hab), hx_star_sol a (left_mem_Icc.mpr hab)]
    rw [hza, zero_add]
    dsimp only [z_eps]
    rw [hx_eps_sol t ht, hx_star_sol t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hF_u_int u_eps hu_eps x_eps hx_eps_cont).mono_set (Icc_subset_Icc_right ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hF_u_int u_star hu_star x_star hx_star_cont).mono_set (Icc_subset_Icc_right ht.2))),
      ← intervalIntegral.integral_smul]
  have hz_y_diff : ∀ t ∈ Icc a b,
      ‖z_eps t - y t‖ ≤ η_tol * M_step * (b - a) * Real.exp (K_F * (b - a)) := by
    intro t ht
    have hza : z_eps a = 0 := by
      simp [z_eps, hx_eps_sol a (left_mem_Icc.mpr hab), hx_star_sol a (left_mem_Icc.mpr hab)]
    let G_z : ℝ → H → H := fun s _ ↦ ε⁻¹ • (F (x_eps s, u_eps s) - F (x_star s, u_star s))
    have hGz_int : IntegrableOn (fun s ↦ G_z s (z_eps s)) (Icc a b) :=
      ((hF_u_int u_eps hu_eps x_eps hx_eps_cont).sub
        (hF_u_int u_star hu_star x_star hx_star_cont)).smul ε⁻¹
    have hbnd := norm_sub_le_of_eq_add_intervalIntegral (x₁ := y) (x₂ := z_eps)
      hlin_cara hy_cont hz_eps_cont hGz_int hy_sol hz_eps_sol t ht
    rw [hy0, hza, sub_self, norm_zero, zero_add, norm_sub_rev] at hbnd
    have hdiff_int : IntervalIntegrable
        (fun s ↦ ‖A s (z_eps s) + B_op s (u s - u_star s) - G_z s (z_eps s)‖) volume a t := by
      have hIcc : IntegrableOn
          (fun s ↦ ‖A s (z_eps s) + B_op s (u s - u_star s) - G_z s (z_eps s)‖) (Icc a b) :=
        ((hlin_cara.integrableOn_comp hz_eps_cont).sub hGz_int).norm
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hIcc.mono_set (Icc_subset_Icc_right ht.2))
    have hmono := intervalIntegral.integral_mono_on ht.1 hdiff_int intervalIntegrable_const
      fun s hsI ↦ by
        rw [norm_sub_rev]
        exact hrem_F s ⟨hsI.1, hsI.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hint_le : (∫ s in a..t, ‖A s (z_eps s) + B_op s (u s - u_star s) - G_z s (z_eps s)‖) ≤
        η_tol * M_step * (b - a) := by
      calc (∫ s in a..t, ‖A s (z_eps s) + B_op s (u s - u_star s) - G_z s (z_eps s)‖)
          ≤ (t - a) * (η_tol * M_step) := hmono
        _ ≤ (b - a) * (η_tol * M_step) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (by positivity)
        _ = η_tol * M_step * (b - a) := by ring
    have hexp_le : Real.exp (∫ s in a..t, ‖A s‖) ≤ Real.exp (K_F * (b - a)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmA := intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hAnorm_int.mono_set (Icc_subset_Icc_right ht.2)))
        intervalIntegrable_const fun s hsI ↦ hA_bound s ⟨hsI.1, hsI.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmA
      calc (∫ s in a..t, ‖A s‖) ≤ (t - a) * K_F := hmA
        _ ≤ (b - a) * K_F := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hK_F
        _ = K_F * (b - a) := mul_comm _ _
    have hnn : 0 ≤ ∫ s in a..t,
        ‖A s (z_eps s) + B_op s (u s - u_star s) - G_z s (z_eps s)‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    exact hbnd.trans ((mul_le_mul hint_le hexp_le (Real.exp_nonneg _)
      (hnn.trans hint_le)).trans_eq (by ring))
  have hrem_L (s : ℝ) (hs : s ∈ Icc a b) :
      |ε⁻¹ * (L (x_eps s, u_eps s) - L (x_star s, u_star s)) -
        (⟪g_L s, y s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ)| ≤
        η_tol * M_step * (K_L * (b - a) * Real.exp (K_F * (b - a)) + 1) := by
    set p₀ : H × W := (x_star s, u_star s)
    set p₁ : H × W := (x_eps s, u_eps s)
    have hseg_sub : segment ℝ p₀ p₁ ⊆ B_box :=
      hB_conv.segment_subset (hstar_in_box hs) (hx_in_box s hs)
    have hseg_conv : Convex ℝ (segment ℝ p₀ p₁) := convex_segment p₀ p₁
    have hdL_diff : ∀ q ∈ segment ℝ p₀ p₁, ‖fderiv ℝ L q - fderiv ℝ L p₀‖ ≤ η_tol := by
      intro q hq
      have hdist_q : dist q p₀ < ρ := by
        rw [segment_eq_image] at hq
        obtain ⟨θ, hθ, rfl⟩ := hq
        rw [dist_eq_norm, show (1 - θ) • p₀ + θ • p₁ - p₀ = θ • (p₁ - p₀) by module,
          norm_smul, Real.norm_of_nonneg hθ.1]
        calc θ * ‖p₁ - p₀‖ ≤ 1 * ‖p₁ - p₀‖ :=
              mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
          _ < ρ := by simpa only [one_mul] using hstep_lt_ρ s hs
      have hr := hρ_L q (hseg_sub hq) p₀ (hstar_in_box hs)
        (hdist_q.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hr
      exact hr.le
    have hmvt := hseg_conv.norm_image_sub_le_of_norm_fderiv_le'
      (fun q _ ↦ hL_diff q) hdL_diff (left_mem_segment ℝ p₀ p₁) (right_mem_segment ℝ p₀ p₁)
    have hlin_L : ε⁻¹ * fderiv ℝ L p₀ (p₁ - p₀) =
        ⟪g_L s, z_eps s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ := by
      have hp_diff : p₁ - p₀ = (x_eps s - x_star s, ε • (u s - u_star s)) := by
        ext <;> simp [p₀, p₁, u_eps]; module
      rw [hp_diff, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_smul,
        inv_mul_cancel₀ hε_pos.ne', one_smul]
      exact hfderiv_L_split s hs (z_eps s) (u s - u_star s)
    have hmvt_scaled : |ε⁻¹ * (L p₁ - L p₀) -
        (⟪g_L s, z_eps s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ)| ≤ η_tol * M_step := by
      rw [← hlin_L, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hε_pos.le),
        ← Real.norm_eq_abs]
      calc ε⁻¹ * ‖L p₁ - L p₀ - fderiv ℝ L p₀ (p₁ - p₀)‖
          ≤ ε⁻¹ * (η_tol * ‖p₁ - p₀‖) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hε_pos.le)
        _ ≤ ε⁻¹ * (η_tol * (M_step * ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hstep_norm s hs) hη_pos.le)
              (inv_nonneg.mpr hε_pos.le)
        _ = η_tol * M_step := by field_simp [hε_pos.ne']
    have hzy_part : |⟪g_L s, z_eps s - y s⟫_ℝ| ≤
        K_L * (η_tol * M_step * (b - a) * Real.exp (K_F * (b - a))) := by
      calc |⟪g_L s, z_eps s - y s⟫_ℝ|
          ≤ ‖g_L s‖ * ‖z_eps s - y s‖ := abs_real_inner_le_norm _ _
        _ ≤ K_L * (η_tol * M_step * (b - a) * Real.exp (K_F * (b - a))) :=
            mul_le_mul (hgL_bound s hs) (hz_y_diff s hs) (norm_nonneg _) hK_L
    have hsplit_L : ε⁻¹ * (L p₁ - L p₀) - (⟪g_L s, y s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ) =
        (ε⁻¹ * (L p₁ - L p₀) - (⟪g_L s, z_eps s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ)) +
          ⟪g_L s, z_eps s - y s⟫_ℝ := by
      rw [inner_sub_right (g_L s) (z_eps s) (y s)]; ring
    rw [hsplit_L]
    calc |(ε⁻¹ * (L p₁ - L p₀) - (⟪g_L s, z_eps s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ)) +
            ⟪g_L s, z_eps s - y s⟫_ℝ|
        ≤ |ε⁻¹ * (L p₁ - L p₀) - (⟪g_L s, z_eps s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ)| +
            |⟪g_L s, z_eps s - y s⟫_ℝ| := abs_add_le _ _
      _ ≤ η_tol * M_step + K_L * (η_tol * M_step * (b - a) * Real.exp (K_F * (b - a))) :=
          add_le_add hmvt_scaled hzy_part
      _ = η_tol * M_step * (K_L * (b - a) * Real.exp (K_F * (b - a)) + 1) := by ring
  have hquot_nonneg :
      0 ≤ ∫ s in a..b, ε⁻¹ * (L (x_eps s, u_eps s) - L (x_star s, u_star s)) := by
    have hdiff_nn : 0 ≤ (∫ s in a..b, L (x_eps s, u_eps s)) -
        ∫ s in a..b, L (x_star s, u_star s) := sub_nonneg.mpr hL_opt
    rw [← intervalIntegral.integral_sub (hL_u_int u_eps hu_eps x_eps hx_eps_cont)
      (hL_u_int u_star hu_star x_star hx_star_cont)] at hdiff_nn
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonneg (inv_nonneg.mpr hε_pos.le) hdiff_nn
  have hquot_int : IntervalIntegrable
      (fun s ↦ ε⁻¹ * (L (x_eps s, u_eps s) - L (x_star s, u_star s))) volume a b :=
    ((hL_u_int u_eps hu_eps x_eps hx_eps_cont).sub
      (hL_u_int u_star hu_star x_star hx_star_cont)).const_mul ε⁻¹
  have hlin_int : IntervalIntegrable
      (fun s ↦ ⟪g_L s, y s⟫_ℝ + ⟪q_L s, u s - u_star s⟫_ℝ) volume a b := by
    obtain ⟨M_y, hM_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
    have hgy_i : IntegrableOn (fun s ↦ ⟪g_L s, y s⟫_ℝ) (Icc a b) := by
      refine ((hgL_int.norm).mul_const (max M_y 0)).mono'
        (hgL_meas.inner (hy_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hM_y t ht).trans (le_max_left _ _)) (norm_nonneg _))
    have hqLu_i : IntegrableOn (fun s ↦ ⟪q_L s, u s - u_star s⟫_ℝ) (Icc a b) := by
      refine ((hqL_int.norm).mul_const (2 * R_u1)).mono'
        (hqL_meas.inner (hu.aestronglyMeasurable.sub hu_star.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      have hub_t : ‖u t - u_star t‖ ≤ 2 * R_u1 :=
        (norm_sub_le _ _).trans (by
          have h1 := hu.norm_le hU_norm ht
          have h2 := hu_star.norm_le hU_norm ht
          linarith)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hub_t (norm_nonneg _))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hgy_i.add hqLu_i)
  set E_rem : ℝ := η_tol * M_step * (K_L * (b - a) * Real.exp (K_F * (b - a)) + 1)
  have hupper := intervalIntegral.integral_mono_on hab hquot_int
    (hlin_int.add (intervalIntegrable_const (c := E_rem))) fun s hs ↦
      sub_le_iff_le_add'.mp (le_of_abs_le (hrem_L s hs))
  rw [intervalIntegral.integral_add hlin_int (intervalIntegrable_const (c := E_rem)), hdual_eq,
    intervalIntegral.integral_const, smul_eq_mul] at hupper
  have herr_eq : (b - a) * E_rem = -I_val / 2 := by
    have h1 : (b - a) * E_rem = η_tol * C_scale := by
      dsimp [E_rem, C_scale]; ring
    rw [h1]
    dsimp [η_tol]
    exact div_mul_cancel₀ _ hC_scale_pos.ne'
  rw [herr_eq] at hupper
  linarith

end Helpers

/-- **Pontryagin's Minimum Principle on Convex Control Sets (Free Terminal State, Perturbation
Form).** Let `H` and `W` be finite-dimensional real Hilbert spaces, `a ≤ b`, `U ⊆ W` convex and
bounded, and `F : H × W → H`, `L : H × W → ℝ` of class `C¹`. Suppose `(x_star, u_star)` is an
admissible pair on `Icc a b` such that for every admissible `u` there exists `δ ∈ Ioo 0 1` where
each convex perturbation `u_ε = (1 - ε) • u_star + ε • u` (`ε ∈ Ioo 0 δ`) admits a continuous
trajectory `x_ε` on `Icc a b` with `∫ L(x_star, u_star) ≤ ∫ L(x_ε, u_ε)`. Then there exists a
unique continuous (and AC) backward adjoint curve `p` on `Icc a b` with `p b = 0` satisfying the
adjoint equation, the pointwise variational inequality, and (under Hamiltonian convexity in `w`)
pointwise Hamiltonian minimization. -/
theorem pontryagin_freeEndpoint_convex
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b : ℝ} (hab : a ≤ b) {U : Set W} (hU_conv : Convex ℝ U) (hU_bdd : IsBounded U)
    {F : H × W → H} (hF : ContDiff ℝ 1 F) {L : H × W → ℝ} (hL : ContDiff ℝ 1 L)
    {x₀ : H} {x_star : ℝ → H} {u_star : ℝ → W}
    (hu_star : IsAdmissibleControlOn U a b u_star)
    (hx_star_cont : ContinuousOn x_star (Icc a b))
    (hx_star_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, F (x_star s, u_star s))
    (hopt : ∀ u : ℝ → W, IsAdmissibleControlOn U a b u →
      ∃ δ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) δ,
        ∃ x_eps : ℝ → H, ContinuousOn x_eps (Icc a b) ∧
          (∀ t ∈ Icc a b,
            x_eps t = x₀ + ∫ s in a..t, F (x_eps s, (1 - ε) • u_star s + ε • u s)) ∧
          (∫ t in a..b, L (x_star t, u_star t)) ≤
            ∫ t in a..b, L (x_eps t, (1 - ε) • u_star t + ε • u t)) :
    ∃ p : ℝ → H,
      AbsolutelyContinuousOnInterval p a b ∧ p b = 0 ∧
      (∀ t ∈ Icc a b, p t = ∫ s in t..b,
        ((fderiv ℝ (fun x ↦ F (x, u_star s)) (x_star s)).adjoint (p s) +
          gradient (fun x ↦ L (x, u_star s)) (x_star s))) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p
        (-(fderiv ℝ (fun x ↦ F (x, u_star t)) (x_star t)).adjoint (p t) -
          gradient (fun x ↦ L (x, u_star t)) (x_star t)) t) ∧
      (∀ q : ℝ → H, ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b, q t = ∫ s in t..b,
          ((fderiv ℝ (fun x ↦ F (x, u_star s)) (x_star s)).adjoint (q s) +
            gradient (fun x ↦ L (x, u_star s)) (x_star s))) →
        EqOn q p (Icc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ U,
        0 ≤ ⟪gradient (fun w' ↦ L (x_star t, w')) (u_star t) +
          (fderiv ℝ (fun w' ↦ F (x_star t, w')) (u_star t)).adjoint (p t), w - u_star t⟫_ℝ) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ U,
        0 ≤ fderiv ℝ (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
          (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w') (u_star t) (w - u_star t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        ConvexOn ℝ U (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
          (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w') →
        ∀ w ∈ U, Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
            (fun _ y w ↦ L (y, w)) t (x_star t) (p t) (u_star t) ≤
          Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
            (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w) := by
  let μ := volume.restrict (Icc a b)
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hL_diff : Differentiable ℝ L := hL.differentiable one_ne_zero
  have hdF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hdL_cont : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  obtain ⟨R_x, hR_x⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_star_cont
  obtain ⟨R_U, hR_U⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  set R_x1 : ℝ := max R_x 0 + 1
  set R_u1 : ℝ := max R_U 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_u1 := fun w hw ↦ (hR_U w hw).trans (le_max_left R_U 0)
  let B_box : Set (H × W) := closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1
  have hB_comp : IsCompact B_box :=
    (isCompact_closedBall 0 R_x1).prod (isCompact_closedBall 0 R_u1)
  have hB_conv : Convex ℝ B_box := (convex_closedBall 0 R_x1).prod (convex_closedBall 0 R_u1)
  obtain ⟨M_F, hM_F⟩ := hB_comp.exists_bound_of_continuousOn hdF_cont.continuousOn
  obtain ⟨M_L, hM_L⟩ := hB_comp.exists_bound_of_continuousOn hdL_cont.continuousOn
  set K_F : ℝ := max M_F 0
  set K_L : ℝ := max M_L 0
  let L_F_nn : ℝ≥0 := ⟨K_F, le_max_right M_F 0⟩
  have hF_lip_box : LipschitzOnWith L_F_nn F B_box := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hF_diff z) (fun z hz ↦ ?_) hB_conv
    change ‖fderiv ℝ F z‖ ≤ K_F
    exact (hM_F z hz).trans (le_max_left M_F 0)
  have hstar_in_box {t : ℝ} (ht : t ∈ Icc a b) : (x_star t, u_star t) ∈ B_box := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,
      mem_closedBall_zero_iff.mpr (hu_star.norm_le hU_norm ht)⟩
    linarith [hR_x t ht, le_max_left R_x 0]
  have hpartial_F_x (x : H) (w : W) :
      fderiv ℝ (fun x' ↦ F (x', w)) x =
        (fderiv ℝ F (x, w)).comp (ContinuousLinearMap.inl ℝ H W) :=
    ((hF_diff (x, w)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x w)).fderiv
  have hpartial_F_u (x : H) (w : W) :
      fderiv ℝ (fun w' ↦ F (x, w')) w =
        (fderiv ℝ F (x, w)).comp (ContinuousLinearMap.inr ℝ H W) :=
    ((hF_diff (x, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right x w)).fderiv
  have hpartial_L_x (x : H) (w : W) :
      gradient (fun x' ↦ L (x', w)) x =
        (InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ L (x, w)).comp (ContinuousLinearMap.inl ℝ H W)) :=
    congrArg (InnerProductSpace.toDual ℝ H).symm
      ((hL_diff (x, w)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x w)).fderiv
  have hpartial_L_u (x : H) (w : W) :
      gradient (fun w' ↦ L (x, w')) w =
        (InnerProductSpace.toDual ℝ W).symm
          ((fderiv ℝ L (x, w)).comp (ContinuousLinearMap.inr ℝ H W)) :=
    congrArg (InnerProductSpace.toDual ℝ W).symm
      ((hL_diff (x, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right x w)).fderiv
  have hfderiv_F_split (x dx : H) (w dw : W) :
      fderiv ℝ F (x, w) (dx, dw) =
        fderiv ℝ (fun x' ↦ F (x', w)) x dx + fderiv ℝ (fun w' ↦ F (x, w')) w dw := by
    rw [hpartial_F_x, hpartial_F_u, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add]
    congr 1; ext <;> simp
  have hfderiv_L_split (x dx : H) (w dw : W) :
      fderiv ℝ L (x, w) (dx, dw) =
        ⟪gradient (fun x' ↦ L (x', w)) x, dx⟫_ℝ + ⟪gradient (fun w' ↦ L (x, w')) w, dw⟫_ℝ := by
    have h1 := toDual_gradient (f := fun x' ↦ L (x', w)) (x := x)
    have h2 := toDual_gradient (f := fun w' ↦ L (x, w')) (x := w)
    have hd1 : fderiv ℝ (fun x' ↦ L (x', w)) x =
        (fderiv ℝ L (x, w)).comp (ContinuousLinearMap.inl ℝ H W) :=
      ((hL_diff (x, w)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x w)).fderiv
    have hd2 : fderiv ℝ (fun w' ↦ L (x, w')) w =
        (fderiv ℝ L (x, w)).comp (ContinuousLinearMap.inr ℝ H W) :=
      ((hL_diff (x, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right x w)).fderiv
    rw [← InnerProductSpace.toDual_apply_apply, ← InnerProductSpace.toDual_apply_apply,
      h1, h2, hd1, hd2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    congr 1; ext <;> simp
  let A : ℝ → H →L[ℝ] H := fun t ↦ fderiv ℝ (fun x ↦ F (x, u_star t)) (x_star t)
  let B_op : ℝ → W →L[ℝ] H := fun t ↦ fderiv ℝ (fun w' ↦ F (x_star t, w')) (u_star t)
  let g_L : ℝ → H := fun t ↦ gradient (fun x ↦ L (x, u_star t)) (x_star t)
  let q_L : ℝ → W := fun t ↦ gradient (fun w' ↦ L (x_star t, w')) (u_star t)
  have hpair_meas : AEStronglyMeasurable (fun t ↦ (x_star t, u_star t)) μ :=
    (hx_star_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_star.aestronglyMeasurable
  have hA_meas : AEStronglyMeasurable A μ := by
    have heq : A =
        fun t ↦ (fderiv ℝ F (x_star t, u_star t)).comp (ContinuousLinearMap.inl ℝ H W) :=
      funext fun t ↦ hpartial_F_x (x_star t) (u_star t)
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ H (H × W) H).flip
      (ContinuousLinearMap.inl ℝ H W)).continuous.comp_aestronglyMeasurable
      (hdF_cont.comp_aestronglyMeasurable hpair_meas)
  have hB_meas : AEStronglyMeasurable B_op μ := by
    have heq : B_op = fun t ↦
        (fderiv ℝ F (x_star t, u_star t)).comp (ContinuousLinearMap.inr ℝ H W) :=
      funext fun t ↦ hpartial_F_u (x_star t) (u_star t)
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ W (H × W) H).flip
      (ContinuousLinearMap.inr ℝ H W)).continuous.comp_aestronglyMeasurable
      (hdF_cont.comp_aestronglyMeasurable hpair_meas)
  have hgL_meas : AEStronglyMeasurable g_L μ := by
    have heq : g_L = fun t ↦ (InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ L (x_star t, u_star t)).comp (ContinuousLinearMap.inl ℝ H W)) :=
      funext fun t ↦ hpartial_L_x (x_star t) (u_star t)
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ H).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ H (H × W) ℝ).flip
        (ContinuousLinearMap.inl ℝ H W)).continuous).comp_aestronglyMeasurable
      (hdL_cont.comp_aestronglyMeasurable hpair_meas)
  have hqL_meas : AEStronglyMeasurable q_L μ := by
    have heq : q_L = fun t ↦ (InnerProductSpace.toDual ℝ W).symm
        ((fderiv ℝ L (x_star t, u_star t)).comp (ContinuousLinearMap.inr ℝ H W)) :=
      funext fun t ↦ hpartial_L_u (x_star t) (u_star t)
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ W).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ W (H × W) ℝ).flip
        (ContinuousLinearMap.inr ℝ H W)).continuous).comp_aestronglyMeasurable
      (hdL_cont.comp_aestronglyMeasurable hpair_meas)
  have hinl_norm (z : H) : ‖ContinuousLinearMap.inl ℝ H W z‖ ≤ ‖z‖ := by simp
  have hinr_norm (w : W) : ‖ContinuousLinearMap.inr ℝ H W w‖ ≤ ‖w‖ := by simp
  have hA_bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ K_F := fun t ht ↦ by
    dsimp only [A]
    rw [hpartial_F_x]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun z ↦ ?_
    calc ‖fderiv ℝ F (x_star t, u_star t) (ContinuousLinearMap.inl ℝ H W z)‖
        ≤ ‖fderiv ℝ F (x_star t, u_star t)‖ * ‖ContinuousLinearMap.inl ℝ H W z‖ :=
          (fderiv ℝ F _).le_opNorm _
      _ ≤ K_F * ‖z‖ := mul_le_mul ((hM_F _ (hstar_in_box ht)).trans (le_max_left _ _))
          (hinl_norm z) (norm_nonneg _) (le_max_right _ _)
  have hB_bound : ∀ t ∈ Icc a b, ‖B_op t‖ ≤ K_F := fun t ht ↦ by
    dsimp only [B_op]
    rw [hpartial_F_u]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun w ↦ ?_
    calc ‖fderiv ℝ F (x_star t, u_star t) (ContinuousLinearMap.inr ℝ H W w)‖
        ≤ ‖fderiv ℝ F (x_star t, u_star t)‖ * ‖ContinuousLinearMap.inr ℝ H W w‖ :=
          (fderiv ℝ F _).le_opNorm _
      _ ≤ K_F * ‖w‖ := mul_le_mul ((hM_F _ (hstar_in_box ht)).trans (le_max_left _ _))
          (hinr_norm w) (norm_nonneg _) (le_max_right _ _)
  have hgL_bound : ∀ t ∈ Icc a b, ‖g_L t‖ ≤ K_L := fun t ht ↦ by
    dsimp only [g_L]
    rw [hpartial_L_x, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun z ↦ ?_
    calc ‖fderiv ℝ L (x_star t, u_star t) (ContinuousLinearMap.inl ℝ H W z)‖
        ≤ ‖fderiv ℝ L (x_star t, u_star t)‖ * ‖ContinuousLinearMap.inl ℝ H W z‖ :=
          (fderiv ℝ L _).le_opNorm _
      _ ≤ K_L * ‖z‖ := mul_le_mul ((hM_L _ (hstar_in_box ht)).trans (le_max_left _ _))
          (hinl_norm z) (norm_nonneg _) (le_max_right _ _)
  have hqL_bound : ∀ t ∈ Icc a b, ‖q_L t‖ ≤ K_L := fun t ht ↦ by
    dsimp only [q_L]
    rw [hpartial_L_u, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun w ↦ ?_
    calc ‖fderiv ℝ L (x_star t, u_star t) (ContinuousLinearMap.inr ℝ H W w)‖
        ≤ ‖fderiv ℝ L (x_star t, u_star t)‖ * ‖ContinuousLinearMap.inr ℝ H W w‖ :=
          (fderiv ℝ L _).le_opNorm _
      _ ≤ K_L * ‖w‖ := mul_le_mul ((hM_L _ (hstar_in_box ht)).trans (le_max_left _ _))
          (hinr_norm w) (norm_nonneg _) (le_max_right _ _)
  have hAnorm_int : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b) := by
    refine (integrableOn_const (C := K_F) (hs := measure_Icc_lt_top.ne)).mono' hA_meas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hA_bound t ht
  have hgL_int : IntegrableOn g_L (Icc a b) := by
    refine (integrableOn_const (C := K_L) (hs := measure_Icc_lt_top.ne)).mono' hgL_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hgL_bound t ht
  have hqL_int : IntegrableOn q_L (Icc a b) := by
    refine (integrableOn_const (C := K_L) (hs := measure_Icc_lt_top.ne)).mono' hqL_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hqL_bound t ht
  obtain ⟨p, hp_ac, hpb, hp_sol, hp_deriv, hp_uniq⟩ :=
    existsUnique_backwardAdjointSol hab hA_meas hAnorm_int hgL_int 0
  have hp_sol0 : ∀ t ∈ Icc a b, p t = ∫ s in t..b, ((A s).adjoint (p s) + g_L s) := fun t ht ↦ by
    simpa only [zero_add] using hp_sol t ht
  have hp_cont : ContinuousOn p (Icc a b) := uIcc_of_le hab ▸ hp_ac.continuousOn
  have hp_uniq0 : ∀ q : ℝ → H, ContinuousOn q (Icc a b) →
      (∀ t ∈ Icc a b, q t = ∫ s in t..b, ((A s).adjoint (q s) + g_L s)) →
      EqOn q p (Icc a b) := fun q hqc hqs ↦
    hp_uniq q hqc fun t ht ↦ by simpa only [zero_add] using hqs t ht
  have hvar_int : ∀ u : ℝ → W, IsAdmissibleControlOn U a b u →
      0 ≤ ∫ t in a..b, ⟪q_L t + (B_op t).adjoint (p t), u t - u_star t⟫_ℝ := by
    intro u hu
    obtain ⟨δ₀, hδ₀_pos, hpert⟩ := hopt u hu
    set C_gr : ℝ := 2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a))
    have hC_gr0 : 0 ≤ C_gr := by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      positivity
    set δ₁ : ℝ := min (min δ₀ 1) (1 / (2 * (C_gr + 1)))
    have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ₀_pos zero_lt_one) (by positivity)
    have hδ₁_le1 : δ₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    refine integral_variational_ineq_of_bounded_deriv hab
      (le_max_right _ _) (le_max_right _ _) hC_gr0 hδ₁_pos hδ₁_le1 hU_conv hU_norm hF hL
      hu_star hx_star_cont hx_star_sol hstar_in_box
      (fun t _ dx dw ↦ hfderiv_F_split (x_star t) dx (u_star t) dw)
      (fun t _ dx dw ↦ hfderiv_L_split (x_star t) dx (u_star t) dw)
      hA_meas hB_meas hgL_meas hqL_meas hA_bound hB_bound hgL_bound
      hAnorm_int hgL_int hqL_int hp_cont hpb
      (fun t ht ↦ by rw [hpb]; exact hp_sol t ht) hu (fun ε hε ↦ ?_)
    have hε_lt_δ₀ : ε < δ₀ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_le1 : ε ≤ 1 := hε.2.le.trans hδ₁_le1
    have hε_small : ε < 1 / (2 * (C_gr + 1)) := hε.2.trans_le (min_le_right _ _)
    obtain ⟨x_eps, hx_eps_cont, hx_eps_sol, hL_opt⟩ := hpert ε ⟨hε.1, hε_lt_δ₀⟩
    obtain ⟨hx_diff_le, hx_in_box⟩ :=
      perturbed_sol_norm_sub_le_and_mem_box hab (le_max_right _ _) (le_max_right _ _)
        (le_max_right _ _) hU_conv hU_norm hF.continuous hF_lip_box hu_star hx_star_cont
        (fun t ht ↦ (hR_x t ht).trans (le_max_left _ _)) hx_star_sol hu hε.1 hε_le1 hε_small
        hx_eps_cont hx_eps_sol
    exact ⟨x_eps, hx_eps_cont, hx_eps_sol, hL_opt, hx_diff_le, hx_in_box⟩
  -- Deduce pointwise a.e. variational inequality via measurable switching:
  let q_tot : ℝ → W := fun t ↦ q_L t + (B_op t).adjoint (p t)
  have hq_tot_int : IntegrableOn q_tot (Icc a b) := by
    obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
    have hadj_m : AEStronglyMeasurable (fun t ↦ (B_op t).adjoint (p t)) μ :=
      aestronglyMeasurable_adjoint_apply μ hB_meas
        (hp_cont.aestronglyMeasurable measurableSet_Icc)
    have hadj_int : IntegrableOn (fun t ↦ (B_op t).adjoint (p t)) (Icc a b) := by
      refine (integrableOn_const (C := K_F * max M_p 0) (hs := measure_Icc_lt_top.ne)).mono'
        hadj_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hBpt : ‖(B_op t).adjoint (p t)‖ ≤ ‖B_op t‖ * ‖p t‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using ((B_op t).adjoint).le_opNorm (p t)
      exact hBpt.trans (mul_le_mul (hB_bound t ht)
        ((hM_p t ht).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    exact hqL_int.add hadj_int
  have hswitch_nonneg : ∀ w ∈ U, ∀ s : Set ℝ, MeasurableSet s →
      0 ≤ ∫ t in s ∩ Icc a b, ⟪q_tot t, w - u_star t⟫_ℝ := by
    intro w hw s hs
    classical
    let u_sw : ℝ → W := s.piecewise (fun _ ↦ w) u_star
    have hu_sw : IsAdmissibleControlOn U a b u_sw :=
      hu_star.piecewise_measurableSet hw hs
    have h0 := hvar_int u_sw hu_sw
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h0
    have heq_ind : ∫ t in Icc a b, ⟪q_tot t, u_sw t - u_star t⟫_ℝ =
        ∫ t in s ∩ Icc a b, ⟪q_tot t, w - u_star t⟫_ℝ := by
      rw [inter_comm, ← setIntegral_indicator hs]
      refine setIntegral_congr_ae measurableSet_Icc (Eventually.of_forall fun t _ ↦ ?_)
      by_cases hts : t ∈ s <;> simp [u_sw, hts]
    rwa [← heq_ind]
  have hae_vi := ae_forall_mem_of_forall_measurableSet_integral_nonneg hU_bdd hu_star
    hq_tot_int hswitch_nonneg
  have hae_fderiv : ∀ᵐ t ∂μ, ∀ w ∈ U,
      0 ≤ fderiv ℝ (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
        (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w') (u_star t) (w - u_star t) := by
    filter_upwards [hae_vi] with t ht w hw
    rw [fderiv_pontryaginHamiltonian_control hL_diff hF_diff]
    exact ht w hw
  have hae_min : ∀ᵐ t ∂μ,
      ConvexOn ℝ U (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
        (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w') →
      ∀ w ∈ U, Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
          (fun _ y w ↦ L (y, w)) t (x_star t) (p t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
          (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w := by
    filter_upwards [hae_fderiv, ae_restrict_mem measurableSet_Icc] with t ht htI hconv_H w hw
    have hdH : DifferentiableAt ℝ (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
        (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w') (u_star t) := by
      have hd1 := ((hL_diff (x_star t, u_star t)).hasFDerivAt.comp (u_star t)
        (hasFDerivAt_prodMk_right (x_star t) (u_star t))).differentiableAt
      have hd2 := ((innerSL ℝ (p t)).hasFDerivAt.comp (u_star t)
        ((hF_diff (x_star t, u_star t)).hasFDerivAt.comp (u_star t)
          (hasFDerivAt_prodMk_right (x_star t) (u_star t)))).differentiableAt
      exact hd1.add hd2
    exact le_of_convexOn_of_fderiv_nonneg hconv_H (hu_star.2 t htI) hw hdH (ht w hw)
  exact ⟨p, hp_ac, hpb, hp_sol0, hp_deriv, hp_uniq0, hae_vi, hae_fderiv, hae_min⟩

/-- **Pontryagin's Minimum Principle on Convex Control Sets (Unconditional `C¹` Global Optimality
Form).** When `F` and `L` are `C¹` on finite-dimensional real Hilbert spaces `H` and `W` and
`U ⊆ W` is convex and bounded, any globally optimal admissible pair `(x_star, u_star)` on
`Icc a b` automatically admits unique global trajectories for all sufficiently small convex
control perturbations `u_ε = (1 - ε) • u_star + ε • u`, so Pontryagin's minimum principle holds
**with zero auxiliary perturbation-existence hypotheses**. -/
theorem pontryagin_freeEndpoint_convex_of_contDiff
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b : ℝ} (hab : a ≤ b) {U : Set W} (hU_conv : Convex ℝ U) (hU_bdd : IsBounded U)
    {F : H × W → H} (hF : ContDiff ℝ 1 F) {L : H × W → ℝ} (hL : ContDiff ℝ 1 L)
    {x₀ : H} {x_star : ℝ → H} {u_star : ℝ → W}
    (hu_star : IsAdmissibleControlOn U a b u_star)
    (hx_star_cont : ContinuousOn x_star (Icc a b))
    (hx_star_sol : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, F (x_star s, u_star s))
    (hopt : ∀ (x : ℝ → H) (u : ℝ → W), IsAdmissibleControlOn U a b u →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, F (x s, u s)) →
      (∫ t in a..b, L (x_star t, u_star t)) ≤ ∫ t in a..b, L (x t, u t)) :
    ∃ p : ℝ → H,
      AbsolutelyContinuousOnInterval p a b ∧ p b = 0 ∧
      (∀ t ∈ Icc a b, p t = ∫ s in t..b,
        ((fderiv ℝ (fun x ↦ F (x, u_star s)) (x_star s)).adjoint (p s) +
          gradient (fun x ↦ L (x, u_star s)) (x_star s))) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p
        (-(fderiv ℝ (fun x ↦ F (x, u_star t)) (x_star t)).adjoint (p t) -
          gradient (fun x ↦ L (x, u_star t)) (x_star t)) t) ∧
      (∀ q : ℝ → H, ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b, q t = ∫ s in t..b,
          ((fderiv ℝ (fun x ↦ F (x, u_star s)) (x_star s)).adjoint (q s) +
            gradient (fun x ↦ L (x, u_star s)) (x_star s))) →
        EqOn q p (Icc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ U,
        0 ≤ ⟪gradient (fun w' ↦ L (x_star t, w')) (u_star t) +
          (fderiv ℝ (fun w' ↦ F (x_star t, w')) (u_star t)).adjoint (p t), w - u_star t⟫_ℝ) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ U,
        0 ≤ fderiv ℝ (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
          (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w') (u_star t) (w - u_star t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        ConvexOn ℝ U (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
          (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w') →
        ∀ w ∈ U, Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
            (fun _ y w ↦ L (y, w)) t (x_star t) (p t) (u_star t) ≤
          Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
            (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w) := by
  refine pontryagin_freeEndpoint_convex hab hU_conv hU_bdd hF hL hu_star hx_star_cont
    hx_star_sol ?_
  intro u hu
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hdF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  obtain ⟨R_x, hR_x⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_star_cont
  obtain ⟨R_U, hR_U⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  set R_x1 : ℝ := max R_x 0 + 1
  have hR_x1_pos : 0 < R_x1 := by positivity
  set R_u1 : ℝ := max R_U 0
  have hU_norm : ∀ w ∈ U, ‖w‖ ≤ R_u1 := fun w hw ↦ (hR_U w hw).trans (le_max_left R_U 0)
  let B_box : Set (H × W) := closedBall (0 : H) R_x1 ×ˢ closedBall (0 : W) R_u1
  have hB_comp : IsCompact B_box :=
    (isCompact_closedBall 0 R_x1).prod (isCompact_closedBall 0 R_u1)
  have hB_conv : Convex ℝ B_box := (convex_closedBall 0 R_x1).prod (convex_closedBall 0 R_u1)
  obtain ⟨M_F, hM_F⟩ := hB_comp.exists_bound_of_continuousOn hdF_cont.continuousOn
  set K_F : ℝ := max M_F 0
  let L_F_nn : ℝ≥0 := ⟨K_F, le_max_right M_F 0⟩
  have hF_lip_box : LipschitzOnWith L_F_nn F B_box := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hF_diff z) (fun z hz ↦ ?_) hB_conv
    change ‖fderiv ℝ F z‖ ≤ K_F
    exact (hM_F z hz).trans (le_max_left M_F 0)
  set C_gr : ℝ := 2 * K_F * R_u1 * (b - a) * Real.exp (K_F * (b - a))
  have hC_gr0 : 0 ≤ C_gr := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  set δ : ℝ := min 1 (1 / (2 * (C_gr + 1)))
  refine ⟨δ, lt_min zero_lt_one (by positivity), fun ε hε ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hε_small : ε < 1 / (2 * (C_gr + 1)) := hε.2.trans_le (min_le_right _ _)
  let u_eps : ℝ → W := fun s ↦ (1 - ε) • u_star s + ε • u s
  have hu_eps : IsAdmissibleControlOn U a b u_eps := hu_star.convexComb hU_conv hu hε.1.le hε_le1
  obtain ⟨x_eps, -, hx_eps_cont, -, -, hx_eps_unclamped, -, -⟩ :=
    exists_clamped_forwardSol_norm_sub_le hab (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) hU_conv hU_norm hF.continuous hF_lip_box hu_star hx_star_cont
      (fun t ht ↦ (hR_x t ht).trans (le_max_left _ _)) hx_star_sol hu hε.1 hε_le1 hε_small
  exact ⟨x_eps, hx_eps_cont, hx_eps_unclamped,
    hopt x_eps u_eps hu_eps hx_eps_cont hx_eps_unclamped⟩

/-- **Control-Affine Pontryagin Minimum Principle under Convex Running Cost (Free Terminal
State).**
For control-affine dynamics `F(x, w) = f x + G x w` with `C¹` `f : H → H`, `G : H → W →L[ℝ] H`,
and `L : H × W → ℝ` such that `w ↦ L(x, w)` is convex on `U` for each `x`, any globally optimal
admissible pair `(x_star, u_star)` on `Icc a b` satisfies the backward adjoint equation with
`p b = 0`, the variational inequality
`0 ≤ ⟪∇_u L(x_star t, u_star t) + (G (x_star t)).adjoint (p t), w - u_star t⟫`, and pointwise
minimization of `Dynamics.pontryaginHamiltonian` on `U` a.e. -/
theorem pontryagin_controlAffine_freeEndpoint
    {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a b : ℝ} (hab : a ≤ b) {U : Set W} (hU_conv : Convex ℝ U) (hU_bdd : IsBounded U)
    {f : H → H} (hf : ContDiff ℝ 1 f) {G : H → W →L[ℝ] H} (hG : ContDiff ℝ 1 G)
    {L : H × W → ℝ} (hL : ContDiff ℝ 1 L)
    (hL_conv : ∀ x : H, ConvexOn ℝ U (fun w ↦ L (x, w)))
    {x₀ : H} {x_star : ℝ → H} {u_star : ℝ → W}
    (hu_star : IsAdmissibleControlOn U a b u_star)
    (hx_star_cont : ContinuousOn x_star (Icc a b))
    (hx_star_sol : ∀ t ∈ Icc a b,
      x_star t = x₀ + ∫ s in a..t, (f (x_star s) + G (x_star s) (u_star s)))
    (hopt : ∀ (x : ℝ → H) (u : ℝ → W), IsAdmissibleControlOn U a b u →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, (f (x s) + G (x s) (u s))) →
      (∫ t in a..b, L (x_star t, u_star t)) ≤ ∫ t in a..b, L (x t, u t)) :
    let F : H × W → H := fun z ↦ f z.1 + G z.1 z.2
    ∃ p : ℝ → H,
      AbsolutelyContinuousOnInterval p a b ∧ p b = 0 ∧
      (∀ t ∈ Icc a b, p t = ∫ s in t..b,
        ((fderiv ℝ (fun x ↦ f x + G x (u_star s)) (x_star s)).adjoint (p s) +
          gradient (fun x ↦ L (x, u_star s)) (x_star s))) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p
        (-(fderiv ℝ (fun x ↦ f x + G x (u_star t)) (x_star t)).adjoint (p t) -
          gradient (fun x ↦ L (x, u_star t)) (x_star t)) t) ∧
      (∀ q : ℝ → H, ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b, q t = ∫ s in t..b,
          ((fderiv ℝ (fun x ↦ f x + G x (u_star s)) (x_star s)).adjoint (q s) +
            gradient (fun x ↦ L (x, u_star s)) (x_star s))) →
        EqOn q p (Icc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ U,
        0 ≤ ⟪gradient (fun w' ↦ L (x_star t, w')) (u_star t) +
          (G (x_star t)).adjoint (p t), w - u_star t⟫_ℝ) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ w ∈ U,
        Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
            (fun _ y w ↦ L (y, w)) t (x_star t) (p t) (u_star t) ≤
          Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
            (fun _ y w ↦ L (y, w)) t (x_star t) (p t) w) := by
  intro F
  let evalCLM : (W →L[ℝ] H) →L[ℝ] W →L[ℝ] H := ContinuousLinearMap.id ℝ (W →L[ℝ] H)
  have hF_c1 : ContDiff ℝ 1 F :=
    (hf.comp contDiff_fst).add (evalCLM.isBoundedBilinearMap.contDiff.comp
      ((hG.comp contDiff_fst).prodMk contDiff_snd))
  obtain ⟨p, hp_ac, hpb, hp_sol, hp_deriv, hp_uniq, hae_vi, -, hae_min⟩ :=
    pontryagin_freeEndpoint_convex_of_contDiff hab hU_conv hU_bdd hF_c1 hL hu_star hx_star_cont
      hx_star_sol hopt
  have hfderiv_Fu (x : H) (w : W) : fderiv ℝ (fun w' ↦ F (x, w')) w = G x := by
    dsimp only [F]
    have hd : HasFDerivAt (fun w' ↦ f x + G x w') (0 + G x) w :=
      (hasFDerivAt_const (f x) w).add (G x).hasFDerivAt
    simpa only [zero_add] using hd.fderiv
  have hconv_H (t : ℝ) (x p_vec : H) :
      ConvexOn ℝ U (fun w' ↦ Dynamics.pontryaginHamiltonian (fun _ y w ↦ F (y, w))
        (fun _ y w ↦ L (y, w)) t x p_vec w') := by
    have haff : ConvexOn ℝ U (fun w' ↦ ⟪p_vec, f x + G x w'⟫_ℝ) := by
      refine ⟨hU_conv, fun w₁ _ w₂ _ c d _ _ hcd ↦ ?_⟩
      simp only [smul_eq_mul]
      have hlin : f x + G x (c • w₁ + d • w₂) = c • (f x + G x w₁) + d • (f x + G x w₂) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul,
          hcd, one_smul]
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
    exact (hL_conv x).add haff
  refine ⟨p, hp_ac, hpb, hp_sol, hp_deriv, hp_uniq, ?_, ?_⟩
  · filter_upwards [hae_vi] with t ht w hw
    simpa only [hfderiv_Fu] using ht w hw
  · filter_upwards [hae_min] with t ht w hw
    exact ht (hconv_H t (x_star t) (p t)) w hw

end PontryaginMinimumPrinciple

end ODE

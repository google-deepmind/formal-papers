/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Periodic Traveling Waves for Reversible Second-Order Autonomous Equations

This module proves existence of nontrivial small-amplitude real-analytic periodic solutions to
reversible second-order autonomous ordinary differential equations `w'' = G (w, w')` near a
nondegenerate elliptic equilibrium, supporting periodic traveling-wave existence for nonlinear
dispersive wave equations.

## Main declarations

* `PeriodicDispersive.exists_periodic_secondOrderEvenODE`: existence of a nontrivial `T`-periodic
  real-analytic solution of `w'' = G (w, w')` with arbitrarily small `C¹` amplitude when
  `G (0, 0) = 0`, `G (w, -ψ) = G (w, ψ)`, and `∂_w G (0, 0) = -1`.
* `PeriodicDispersive.exists_periodic_secondOrderEvenODE_of_neg`: rescaled version for general
  negative linearization `∂_w G (0, 0) = -ω²` (`ω ≠ 0`).

## Source correspondence

Classical Lyapunov--Poincaré reflection argument and Banach-space implicit-function analyticity
for reversible second-order autonomous equations `w'' = G (w, w')` near an elliptic equilibrium.

## References

* Qifeng Zhang, Tong Yan, Guang-hua Gao, *The energy method for high-order invariants in shallow
  water wave equations*, arXiv:2301.00990 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal ENNReal

namespace PeriodicDispersive

/-! ### Section 1: Analyticity of ODE solutions and local flows on Banach spaces -/

private lemma analyticAt_postcomp_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV_cont : Continuous V) {x₀ : E}
    (hV_an : AnalyticAt ℝ V x₀) :
    AnalyticAt ℝ
      (fun q : C(Set.Icc (0 : ℝ) 1, E) ↦ (⟨fun t ↦ V (q t), hV_cont.comp q.continuous⟩ :
        C(Set.Icc (0 : ℝ) 1, E)))
      (ContinuousMap.const (Set.Icc (0 : ℝ) 1) x₀) := by
  let K := Set.Icc (0 : ℝ) 1
  let P := C(K, E)
  obtain ⟨p, r, hp⟩ := hV_an
  obtain ⟨s, hs0, hsr⟩ : ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < r := by
    rcases eq_or_ne r ⊤ with rfl | hr
    · exact ⟨1, one_pos, by simp⟩
    · lift r to ℝ≥0 using hr
      have hr0 : 0 < r := ENNReal.coe_pos.mp hp.r_pos
      exact ⟨r / 2, half_pos hr0, by exact_mod_cast half_lt_self hr0⟩
  let Q : FormalMultilinearSeries ℝ P P := fun n ↦
    MultilinearMap.mkContinuous
      { toFun := fun v ↦ ⟨fun t ↦ p n (fun i ↦ v i t),
          (p n).cont.comp (continuous_pi fun i ↦ (v i).continuous)⟩
        map_update_add' := fun v i x y ↦ by
          ext t
          have harg : (fun j ↦ Function.update v i (x + y) j t) =
              Function.update (fun j ↦ v j t) i (x t + y t) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [Function.update_self]
            · simp [hj]
          have hargx : (fun j ↦ Function.update v i x j t) =
              Function.update (fun j ↦ v j t) i (x t) := by
            funext j
            by_cases hj : j = i <;> simp [hj]
          have hargy : (fun j ↦ Function.update v i y j t) =
              Function.update (fun j ↦ v j t) i (y t) := by
            funext j
            by_cases hj : j = i <;> simp [hj]
          change (p n) (fun j ↦ Function.update v i (x + y) j t) =
            (p n) (fun j ↦ Function.update v i x j t) +
              (p n) (fun j ↦ Function.update v i y j t)
          rw [harg, hargx, hargy, (p n).map_update_add]
        map_update_smul' := fun v i c x ↦ by
          ext t
          have harg : (fun j ↦ Function.update v i (c • x) j t) =
              Function.update (fun j ↦ v j t) i (c • x t) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [Function.update_self]
            · simp [hj]
          have hargx : (fun j ↦ Function.update v i x j t) =
              Function.update (fun j ↦ v j t) i (x t) := by
            funext j
            by_cases hj : j = i <;> simp [hj]
          change (p n) (fun j ↦ Function.update v i (c • x) j t) =
            c • (p n) (fun j ↦ Function.update v i x j t)
          rw [harg, hargx, (p n).map_update_smul] }
      ‖p n‖ fun v ↦ by
        refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
        refine ((p n).le_opNorm _).trans ?_
        gcongr with i
        exact (v i).norm_coe_le_norm t
  have hQ_norm : ∀ n, ‖Q n‖ ≤ ‖p n‖ := fun n ↦
    MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hQ_rad : (s : ℝ≥0∞) ≤ Q.radius := by
    obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hsr.trans_le hp.r_le)
    refine Q.le_radius_of_bound C fun n ↦ ?_
    exact (mul_le_mul_of_nonneg_right (hQ_norm n) (by positivity)).trans (hC n)
  refine ⟨Q, s, ⟨hQ_rad, ENNReal.coe_pos.2 hs0, fun {dq} hdq ↦ ?_⟩⟩
  have hdq_norm : ‖dq‖ < s := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hdq
  have hg : ∀ t : K, ‖(ContinuousMap.const K x₀ + dq) t - x₀‖ ≤ s := fun t ↦ by
    simpa using (dq.norm_coe_le_norm t).trans hdq_norm.le
  have hsum := hp.hasSum_compact (ContinuousMap.const K x₀ + dq) hsr hg
  convert hsum using 2 with n
  ext t
  simp [Q]

private lemma exists_analyticOnNhd_flow_around {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} (hV : AnalyticOnNhd ℝ V univ) (x₀ : E) :
    ∃ δ > (0 : ℝ), ∃ Flow : E → ℝ → E,
      AnalyticOnNhd ℝ (Function.uncurry Flow) (Metric.ball x₀ δ ×ˢ Metric.ball (0 : ℝ) δ) ∧
      ∀ {γ : ℝ → E} {t₀ : ℝ}, (∀ t, HasDerivAt γ (V (γ t)) t) →
        γ t₀ ∈ Metric.ball x₀ δ → ∀ h ∈ Metric.ball (0 : ℝ) δ, γ (t₀ + h) = Flow (γ t₀) h := by
  let K := Set.Icc (0 : ℝ) 1
  let P := C(K, E)
  let Θ : P → P := fun q ↦ ⟨fun t ↦ V (q t), hV.continuous.comp q.continuous⟩
  have hΘ : AnalyticAt ℝ Θ (ContinuousMap.const K x₀) :=
    analyticAt_postcomp_const hV.continuous (hV x₀ (mem_univ _))
  let I_vol : P →L[ℝ] P := ContinuousMap.unitIntervalIntegral
  let constCLM : E →L[ℝ] P :=
    LinearMap.mkContinuous
      { toFun := ContinuousMap.const K
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
      1 fun x ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun _ ↦ le_rfl
  let R : (E × ℝ) × P → P := fun p ↦
    p.2 - constCLM p.1.1 - p.1.2 • I_vol (Θ p.2)
  have hR_an : AnalyticAt ℝ R ((x₀, 0), ContinuousMap.const K x₀) := by
    have h1 : AnalyticAt ℝ (fun p : (E × ℝ) × P ↦ p.2) ((x₀, 0), ContinuousMap.const K x₀) :=
      analyticAt_snd
    have h2 : AnalyticAt ℝ (fun p : (E × ℝ) × P ↦ constCLM p.1.1)
        ((x₀, 0), ContinuousMap.const K x₀) :=
      (constCLM.analyticAt x₀).comp (analyticAt_fst.comp analyticAt_fst)
    have h3 : AnalyticAt ℝ (fun p : (E × ℝ) × P ↦ p.1.2 • I_vol (Θ p.2))
        ((x₀, 0), ContinuousMap.const K x₀) :=
      (analyticAt_snd.comp analyticAt_fst).smul
        ((I_vol.analyticAt _).comp (hΘ.comp_of_eq analyticAt_snd rfl))
    exact (h1.sub h2).sub h3
  have hR_strict : HasStrictFDerivAt R (fderiv ℝ R ((x₀, 0), ContinuousMap.const K x₀))
      ((x₀, 0), ContinuousMap.const K x₀) :=
    hR_an.hasStrictFDerivAt
  have hR_inv : (fderiv ℝ R ((x₀, 0), ContinuousMap.const K x₀) ∘L
      ContinuousLinearMap.inr ℝ (E × ℝ) P).IsInvertible := by
    have hslice : HasFDerivAt (fun q : P ↦ R ((x₀, 0), q))
        (ContinuousLinearMap.id ℝ P) (ContinuousMap.const K x₀) := by
      have hid : HasFDerivAt (fun q : P ↦ q - ContinuousMap.const K x₀)
          (ContinuousLinearMap.id ℝ P) (ContinuousMap.const K x₀) :=
        (hasFDerivAt_id (ContinuousMap.const K x₀)).sub_const _
      refine hid.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
      simp [R, constCLM]
    have hcomp : HasFDerivAt (fun q : P ↦ R ((x₀, 0), q))
        (fderiv ℝ R ((x₀, 0), ContinuousMap.const K x₀) ∘L ContinuousLinearMap.inr ℝ (E × ℝ) P)
        (ContinuousMap.const K x₀) :=
      hR_strict.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right (x₀, 0) (ContinuousMap.const K x₀))
    rw [hcomp.unique hslice]
    exact ⟨ContinuousLinearEquiv.refl ℝ P, rfl⟩
  let ψ := hR_strict.implicitFunctionOfProdDomain hR_inv
  have hψ_an : AnalyticAt ℝ ψ (x₀, 0) :=
    hR_strict.analyticAt_implicitFunctionOfProdDomain hR_inv hR_an
  have hψ_zero : ψ (x₀, 0) = ContinuousMap.const K x₀ :=
    eq_of_tendsto_nhds (hR_strict.tendsto_implicitFunctionOfProdDomain hR_inv)
  have hR0_pt : R ((x₀, 0), ContinuousMap.const K x₀) = 0 := by
    change ContinuousMap.const K x₀ - constCLM x₀ -
      (0 : ℝ) • I_vol (Θ (ContinuousMap.const K x₀)) = 0
    rw [zero_smul, sub_zero]
    ext t
    simp [constCLM]
  have hψ_eq : ∀ᶠ p in 𝓝 (x₀, 0), R (p, ψ p) = 0 := by
    simpa only [hR0_pt] using
      hR_strict.eventually_apply_implicitFunctionOfProdDomain hR_inv
  let eval₁ : P →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨1, zero_le_one, le_rfl⟩
  let Flow : E → ℝ → E := fun x h ↦ eval₁ (ψ (x, h))
  have hFlow_an : AnalyticAt ℝ (Function.uncurry Flow) (x₀, 0) :=
    (eval₁.analyticAt _).comp hψ_an
  obtain ⟨K_V, s_lip, hs_lip, hV_lip⟩ := (hV x₀ (mem_univ _)).contDiffAt.exists_lipschitzOnWith
  obtain ⟨a₀, ha₀, ha₀_sub⟩ := Metric.mem_nhds_iff.mp hs_lip
  obtain ⟨M_V, hM_V, hM_V_le⟩ :
      ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ z ∈ Metric.closedBall x₀ (a₀ / 2), ‖V z‖ ≤ M_V := by
    refine ⟨‖V x₀‖ + K_V * (a₀ / 2), by positivity, fun z hz ↦ ?_⟩
    have hz' : z ∈ s_lip := ha₀_sub (Metric.closedBall_subset_ball (half_lt_self ha₀) hz)
    have hx₀' : x₀ ∈ s_lip := ha₀_sub (Metric.mem_ball_self ha₀)
    have hz_norm : ‖z - x₀‖ ≤ a₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    calc ‖V z‖ ≤ ‖V x₀‖ + ‖V z - V x₀‖ := by
          simpa [add_comm] using norm_le_norm_sub_add (V z) (V x₀)
      _ ≤ ‖V x₀‖ + K_V * ‖z - x₀‖ := by
          gcongr
          exact hV_lip.norm_sub_le hz' hx₀'
      _ ≤ ‖V x₀‖ + K_V * (a₀ / 2) := by gcongr
  set a := a₀ / 2
  have ha : 0 < a := half_pos ha₀
  have hV_lip_a : LipschitzOnWith K_V V (Metric.closedBall x₀ a) :=
    hV_lip.mono (Metric.closedBall_subset_ball (half_lt_self ha₀) |>.trans ha₀_sub)
  have hψ_ball : ∀ᶠ p in 𝓝 (x₀, 0), ‖ψ p - ContinuousMap.const K x₀‖ ≤ a := by
    have hcont : ContinuousAt (fun p : E × ℝ ↦ ‖ψ p - ContinuousMap.const K x₀‖) (x₀, 0) :=
      (hψ_an.continuousAt.sub continuousAt_const).norm
    have hlt : ‖ψ (x₀, 0) - ContinuousMap.const K x₀‖ < a := by
      simpa [hψ_zero] using ha
    exact (hcont.eventually (gt_mem_nhds hlt)).mono fun _ hp ↦ hp.le
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ :=
    eventually_nhds_iff.mp (hFlow_an.eventually_analyticAt.and (hψ_eq.and hψ_ball))
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hU_mem)
  have hM_V1 : 0 < M_V + 1 := by linarith
  set δ := min (min δ₀ (a / 2)) (a / (2 * (M_V + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, Flow, fun p hp ↦ ?_, fun {γ t₀} hγ hx h hh ↦ ?_⟩
  · have hpU : p ∈ U := hδ₀_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hp.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        hp.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
    exact (hU_sub p hpU).1
  · set x := γ t₀
    have hpU : (x, h) ∈ U := hδ₀_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
    have hR0 : R ((x, h), ψ (x, h)) = 0 := (hU_sub (x, h) hpU).2.1
    have hψ_a : ‖ψ (x, h) - ContinuousMap.const K x₀‖ ≤ a := (hU_sub (x, h) hpU).2.2
    have hψ_mem : ∀ s : K, ψ (x, h) s ∈ Metric.closedBall x₀ a := fun s ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ((ψ (x, h) - ContinuousMap.const K x₀).norm_coe_le_norm s).trans hψ_a
    have hψ_int : ∀ s : K, (ψ (x, h)) s =
        x + h • ∫ τ in (0 : ℝ)..(s : ℝ), V ((ψ (x, h)) (Set.projIcc 0 1 zero_le_one τ)) := by
      intro s
      have h0 := ContinuousMap.congr_fun hR0 s
      change (ψ (x, h)) s - x -
        h • (ContinuousMap.unitIntervalIntegral (Θ (ψ (x, h)))) s = 0 at h0
      rw [ContinuousMap.unitIntervalIntegral_apply, sub_eq_zero, sub_eq_iff_eq_add'] at h0
      simpa [Θ] using h0
    let φ : ℝ → E := fun s ↦ ψ (x, h) (Set.projIcc 0 1 zero_le_one s)
    have hφ_cont : Continuous φ := (ψ (x, h)).continuous.comp continuous_projIcc
    have hφ_mem : ∀ s : ℝ, φ s ∈ Metric.closedBall x₀ a := fun s ↦ hψ_mem _
    have hφ_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s = x + h • ∫ τ in (0 : ℝ)..s, V (φ τ) := by
      intro s hs
      simpa [φ, Set.projIcc_of_mem zero_le_one hs] using hψ_int ⟨s, hs⟩
    have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (h • V (φ s)) (Set.Icc (0 : ℝ) 1) s := by
      intro s hs
      have hVφ : Continuous (fun τ ↦ V (φ τ)) := hV.continuous.comp hφ_cont
      have hint : HasDerivAt (fun r : ℝ ↦ x + h • ∫ τ in (0 : ℝ)..r, V (φ τ)) (h • V (φ s)) s :=
        ((intervalIntegral.integral_hasDerivAt_right (hVφ.intervalIntegrable _ _)
          (hVφ.stronglyMeasurableAtFilter _ _) hVφ.continuousAt).const_smul h).const_add x
      exact hint.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun r hr ↦ hφ_eq r hr) (hφ_eq s hs)
    let η : ℝ → E := fun s ↦ γ (t₀ + h * s)
    have hη_cont : Continuous η :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt).comp
        (continuous_const.add (continuous_const.mul continuous_id))
    have hη_deriv : ∀ s : ℝ, HasDerivAt η (h • V (η s)) s := fun s ↦ by
      have hinner : HasDerivAt (fun r : ℝ ↦ t₀ + h * r) h s := by
        simpa using (hasDerivAt_id s |>.const_mul h).const_add t₀
      exact (hγ (t₀ + h * s)).scomp s hinner
    let T_stay : Set ℝ :=
      {s ∈ Set.Icc (0 : ℝ) 1 | ∀ τ ∈ Set.Icc (0 : ℝ) s, η τ ∈ Metric.closedBall x₀ a}
    have hT_closed : IsClosed T_stay := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro s hs
      rw [Set.mem_compl_iff] at hs
      by_cases hs_icc : s ∈ Set.Icc (0 : ℝ) 1
      · have hnot : ¬ ∀ τ ∈ Set.Icc (0 : ℝ) s, η τ ∈ Metric.closedBall x₀ a :=
          fun h ↦ hs ⟨hs_icc, h⟩
        push Not at hnot
        obtain ⟨τ, ⟨hτ0, hτs⟩, hητ⟩ := hnot
        obtain ⟨r, hr, hr_ball⟩ :=
          Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl _ hητ
        rcases eq_or_lt_of_le hτs with rfl | hlt
        · obtain ⟨ε, hε, hε_cont⟩ := Metric.continuousAt_iff.mp hη_cont.continuousAt r hr
          refine ⟨Metric.ball τ ε, fun s' hs' hs'_stay ↦ ?_, Metric.isOpen_ball,
            Metric.mem_ball_self hε⟩
          exact hr_ball (hε_cont hs') (hs'_stay.2 s' ⟨hs'_stay.1.1, le_rfl⟩)
        · refine ⟨Set.Ioi τ, fun s' hs' hs'_stay ↦ ?_, isOpen_Ioi, hlt⟩
          exact hr_ball (Metric.mem_ball_self hr) (hs'_stay.2 τ ⟨hτ0, hs'.le⟩)
      · exact ⟨(Set.Icc (0 : ℝ) 1)ᶜ, fun _ hs' hs'_stay ↦ hs' hs'_stay.1,
          isClosed_Icc.isOpen_compl, hs_icc⟩
    have h_ici_deriv : ∀ {b : ℝ}, b ≤ 1 →
        ∀ τ ∈ Set.Ico (0 : ℝ) b, HasDerivWithinAt φ (h • V (φ τ)) (Set.Ici τ) τ := by
      intro b hb τ hτ
      have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici τ] τ := by
        refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici τ) (Iio_mem_nhds hτ.2)) ?_
        intro r hr
        exact ⟨hτ.1.trans hr.1, hr.2.le.trans hb⟩
      exact (hφ_deriv τ ⟨hτ.1, hτ.2.le.trans hb⟩).mono_of_mem_nhdsWithin hmem
    have hT_open : IsOpen (Subtype.val ⁻¹' T_stay : Set (Set.Icc (0 : ℝ) 1)) := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨s, hs_icc⟩ hs
      have h_eqon : Set.EqOn η φ (Set.Icc 0 s) := by
        refine ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ h • V z)
          (K := ‖h‖₊ * K_V) (s := fun _ ↦ Metric.closedBall x₀ a) ?_
          hη_cont.continuousOn (fun τ _ ↦ (hη_deriv τ).hasDerivWithinAt)
          (fun τ hτ ↦ hs.2 τ (Set.Ico_subset_Icc_self hτ))
          hφ_cont.continuousOn (h_ici_deriv hs_icc.2)
          (fun τ _ ↦ hφ_mem τ) ?_
        · refine fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
          rw [dist_smul₀, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mul,
            coe_nnNorm, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hV_lip_a.norm_sub_le hz₁ hz₂) (abs_nonneg h)
        · have h0_eq : φ 0 = x := by simpa using hφ_eq 0 ⟨le_rfl, zero_le_one⟩
          simpa [η] using h0_eq.symm
      have hηs_lt : ‖η s - x₀‖ < a := by
        rw [h_eqon ⟨hs_icc.1, le_rfl⟩]
        have hφs_diff : ‖φ s - x‖ ≤ |h| * M_V := by
          rw [hφ_eq s hs_icc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
          calc ‖∫ τ in (0 : ℝ)..s, V (φ τ)‖
              ≤ M_V * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
                fun τ _ ↦ hM_V_le (φ τ) (hφ_mem τ)
            _ ≤ M_V * 1 := by
                rw [sub_zero, abs_of_nonneg hs_icc.1]
                exact mul_le_mul_of_nonneg_left hs_icc.2 hM_V
            _ = M_V := mul_one M_V
        have hh_bound : |h| * M_V < a / 2 := by
          have hh_abs : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
          have hh_le : |h| < a / (2 * (M_V + 1)) := hh_abs.trans_le (min_le_right _ _)
          calc |h| * M_V ≤ |h| * (M_V + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg h)
            _ < (a / (2 * (M_V + 1))) * (M_V + 1) :=
                mul_lt_mul_of_pos_right hh_le (by positivity)
            _ = a / 2 := by field_simp
        have hx_norm : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hx_bound : ‖x - x₀‖ < a / 2 :=
          hx_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hφs_lt : ‖φ s - x‖ < a / 2 := hφs_diff.trans_lt hh_bound
        calc ‖φ s - x₀‖ ≤ ‖φ s - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < a / 2 + a / 2 := add_lt_add hφs_lt hx_bound
          _ = a := add_halves a
      obtain ⟨ε, hε, hε_cont⟩ := Metric.continuousAt_iff.mp hη_cont.continuousAt
        (a - ‖η s - x₀‖) (sub_pos.mpr hηs_lt)
      refine ⟨Subtype.val ⁻¹' Metric.ball s ε,
        fun ⟨s', hs'_icc⟩ hs'_ball ↦ ⟨hs'_icc, fun τ hτ ↦ ?_⟩,
        continuous_subtypeVal.isOpen_preimage _ Metric.isOpen_ball, Metric.mem_ball_self hε⟩
      rcases le_total τ s with hτs | hsτ
      · exact hs.2 τ ⟨hτ.1, hτs⟩
      · have hτ_ball : τ ∈ Metric.ball s ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsτ)]
          have hs'_lt : s' - s < ε := by
            simpa [Real.dist_eq] using (le_abs_self (s' - s)).trans_lt hs'_ball
          linarith [hτ.2]
        have hdist_le : ‖η τ - η s‖ ≤ a - ‖η s - x₀‖ := by
          simpa [dist_eq_norm] using (hε_cont hτ_ball).le
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖η τ - x₀‖ ≤ ‖η τ - η s‖ + ‖η s - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (a - ‖η s - x₀‖) + ‖η s - x₀‖ := add_le_add hdist_le le_rfl
          _ = a := sub_add_cancel _ _
    have hT_sub_closed : IsClosed (Subtype.val ⁻¹' T_stay : Set (Set.Icc (0 : ℝ) 1)) :=
      hT_closed.preimage continuous_subtypeVal
    have h0_mem : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈
        Subtype.val ⁻¹' T_stay := by
      refine ⟨⟨le_rfl, zero_le_one⟩, fun τ hτ ↦ ?_⟩
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      rw [hτ0, Metric.mem_closedBall, dist_eq_norm]
      have hx_norm : ‖x - x₀‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hx_lt : ‖x - x₀‖ < a :=
        (hx_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (half_lt_self ha)
      simpa [η] using hx_lt.le
    have h_univ : (Subtype.val ⁻¹' T_stay : Set (Set.Icc (0 : ℝ) 1)) = Set.univ :=
      (isClopen_iff.mp ⟨hT_sub_closed, hT_open⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨_, h0_mem⟩)
    have h1_mem : (1 : ℝ) ∈ T_stay := by
      have hmem : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' T_stay := by
        rw [h_univ]
        exact Set.mem_univ _
      exact hmem
    have h_eqon : Set.EqOn η φ (Set.Icc 0 1) := by
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ h • V z)
        (K := ‖h‖₊ * K_V) (s := fun _ ↦ Metric.closedBall x₀ a) ?_
        hη_cont.continuousOn (fun τ _ ↦ (hη_deriv τ).hasDerivWithinAt)
        (fun τ hτ ↦ h1_mem.2 τ (Set.Ico_subset_Icc_self hτ))
        hφ_cont.continuousOn (h_ici_deriv le_rfl) (fun τ _ ↦ hφ_mem τ) ?_
      · refine fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
        rw [dist_smul₀, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mul,
          coe_nnNorm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hV_lip_a.norm_sub_le hz₁ hz₂) (abs_nonneg h)
      · have h0_eq : φ 0 = x := by simpa using hφ_eq 0 ⟨le_rfl, zero_le_one⟩
        simpa [η] using h0_eq.symm
    have h1 : η 1 = φ 1 := h_eqon ⟨zero_le_one, le_rfl⟩
    change γ (t₀ + h * 1) = ψ (x, h) (Set.projIcc 0 1 zero_le_one 1) at h1
    rw [mul_one, Set.projIcc_right zero_le_one] at h1
    rw [h1]
    exact (ContinuousMap.evalCLM_apply ℝ (⟨1, zero_le_one, le_rfl⟩ : K) (ψ (x, h))).symm

private theorem analyticOnNhd_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : AnalyticOnNhd ℝ V univ) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) :
    AnalyticOnNhd ℝ γ univ := by
  intro t₀ _
  obtain ⟨δ, hδ, Flow, hFlow_an, hFlow_eq⟩ := exists_analyticOnNhd_flow_around hV (γ t₀)
  have hFlow_t₀ : AnalyticAt ℝ (fun h ↦ Flow (γ t₀) h) 0 :=
    (hFlow_an (γ t₀, 0) ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have h_ev : (fun h ↦ γ (t₀ + h)) =ᶠ[𝓝 0] (fun h ↦ Flow (γ t₀) h) := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
    exact hFlow_eq hγ (Metric.mem_ball_self hδ) h hh
  have hcomp := (hFlow_t₀.congr h_ev.symm).comp_sub t₀
  rw [zero_add] at hcomp
  exact hcomp.congr (.of_forall fun z ↦ by simp)

private lemma lipschitzWith_of_compact_support_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E → F}
    (hV : ContDiff ℝ 1 V) {R : ℝ} (hsupp : ∀ x, R ≤ ‖x‖ → V x = 0) :
    ∃ K : ℝ≥0, LipschitzWith K V := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    (hV.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hV.continuous.continuousOn
  set L : ℝ := max (max C₁ C₂) 0
  have hL : 0 ≤ L := le_max_right _ _
  have h_ball : ∀ x ∈ Metric.closedBall (0 : E) (R + 1),
      ∀ y ∈ Metric.closedBall (0 : E) (R + 1), ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    refine (convex_closedBall (0 : E) (R + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hV.differentiable_one z) (fun z hz ↦ ?_) hy hx
    exact (hC₁ z hz).trans ((le_max_left C₁ C₂).trans (le_max_left _ 0))
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hx : ‖x‖ ≤ R + 1 <;> by_cases hy : ‖y‖ ≤ R + 1
  · exact h_ball x (by simpa [dist_eq_norm] using hx) y (by simpa [dist_eq_norm] using hy)
  · push Not at hy
    by_cases hxR : R ≤ ‖x‖
    · rw [hsupp x hxR, hsupp y (by linarith), sub_zero, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
    · push Not at hxR
      rw [hsupp y (by linarith), sub_zero]
      have h1 : 1 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [norm_sub_rev] at this
        linarith
      calc ‖V x‖ ≤ C₂ := hC₂ x (by simpa [dist_eq_norm] using hxR.le)
        _ ≤ L := (le_max_right C₁ C₂).trans (le_max_left _ 0)
        _ ≤ L * ‖x - y‖ := le_mul_of_one_le_right hL h1
  · push Not at hx
    by_cases hyR : R ≤ ‖y‖
    · rw [hsupp x (by linarith), hsupp y hyR, sub_zero, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
    · push Not at hyR
      rw [hsupp x (by linarith), zero_sub, norm_neg]
      have h1 : 1 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      calc ‖V y‖ ≤ C₂ := hC₂ y (by simpa [dist_eq_norm] using hyR.le)
        _ ≤ L := (le_max_right C₁ C₂).trans (le_max_left _ 0)
        _ ≤ L * ‖x - y‖ := le_mul_of_one_le_right hL h1
  · push Not at hx hy
    rw [hsupp x (by linarith), hsupp y (by linarith), sub_zero, norm_zero]
    exact mul_nonneg hL (norm_nonneg _)

/-! ### Section 2: Periodic solutions of even second-order autonomous ODEs -/

private lemma quadratic_remainder_bound_of_even_ode {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ 2 G) (hG0 : G (0, 0) = 0)
    (hGeven : ∀ w ψ, G (w, -ψ) = G (w, ψ))
    (hGderiv : HasDerivAt (fun w ↦ G (w, 0)) (-1) 0) :
    ∃ L ≥ (0 : ℝ), ∀ p : ℝ × ℝ, ‖p‖ ≤ 1 → |G p + p.1| ≤ L * ‖p‖ ^ 2 := by
  let H : ℝ × ℝ → ℝ := fun p ↦ G p + p.1
  have hH_cd : ContDiff ℝ 2 H := hG.add contDiff_fst
  have hH1 : ContDiff ℝ 1 H := hH_cd.of_le (by norm_num)
  have hH0 : H (0, 0) = 0 := by simp [H, hG0]
  have hH_deriv_fst : HasDerivAt (fun w : ℝ ↦ H (w, 0)) 0 0 := by
    have hadd : HasDerivAt (fun w : ℝ ↦ G (w, 0) + w) (-1 + 1) 0 :=
      hGderiv.add (hasDerivAt_id (0 : ℝ))
    simpa [H] using hadd
  have hH_deriv_snd : HasDerivAt (fun ψ : ℝ ↦ H (0, ψ)) 0 0 := by
    have hdiff : DifferentiableAt ℝ (fun ψ : ℝ ↦ H (0, ψ)) 0 :=
      (hH1.differentiable_one (0, 0)).comp 0
        ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
    have heven : (fun ψ : ℝ ↦ H (0, -ψ)) = (fun ψ : ℝ ↦ H (0, ψ)) := by
      ext ψ
      simp [H, hGeven]
    have hneg : HasDerivAt (fun ψ : ℝ ↦ H (0, -ψ)) (-deriv (fun ψ : ℝ ↦ H (0, ψ)) 0) 0 := by
      have hsub : HasDerivAt (fun ψ : ℝ ↦ -ψ) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have hd0 : HasDerivAt (fun ψ : ℝ ↦ H (0, ψ)) (deriv (fun ψ : ℝ ↦ H (0, ψ)) 0) (-0) := by
        rw [neg_zero]
        exact hdiff.hasDerivAt
      change HasDerivAt ((fun ψ : ℝ ↦ H (0, ψ)) ∘ fun ψ : ℝ ↦ -ψ)
        (-deriv (fun ψ : ℝ ↦ H (0, ψ)) 0) 0
      exact (hd0.comp (0 : ℝ) hsub).congr_deriv (by ring)
    rw [heven] at hneg
    have h0 : deriv (fun ψ : ℝ ↦ H (0, ψ)) 0 = 0 := by
      have := hdiff.hasDerivAt.unique hneg
      linarith
    simpa [h0] using hdiff.hasDerivAt
  have hH_fderiv0 : fderiv ℝ H (0, 0) = 0 := by
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    have h1 : HasDerivAt (fun w : ℝ ↦ H (w, 0)) (fderiv ℝ H (0, 0) (1, 0)) 0 :=
      (hH1.differentiable_one (0, 0)).hasFDerivAt.comp_hasDerivAt (f := fun w : ℝ ↦ (w, (0 : ℝ)))
        (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have h2 : HasDerivAt (fun ψ : ℝ ↦ H (0, ψ)) (fderiv ℝ H (0, 0) (0, 1)) 0 :=
      (hH1.differentiable_one (0, 0)).hasFDerivAt.comp_hasDerivAt (f := fun ψ : ℝ ↦ ((0 : ℝ), ψ))
        (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    have e1 : fderiv ℝ H (0, 0) (1, 0) = 0 := h1.unique hH_deriv_fst
    have e2 : fderiv ℝ H (0, 0) (0, 1) = 0 := h2.unique hH_deriv_snd
    have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [huv, map_add, map_smul, map_smul, e1, e2]
    simp
  have hDf1 : ContDiff ℝ 1 (fderiv ℝ H) := by
    have h21 : ((1 : ℕ) : ℕ∞ω) + 1 ≤ 2 := by norm_num
    exact (contDiff_succ_iff_fderiv.mp (hH_cd.of_le h21)).2.2
  have hDf_cont : Continuous (fderiv ℝ (fderiv ℝ H)) := hDf1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
    hDf_cont.continuousOn
  set L := max C 0
  have hL : 0 ≤ L := le_max_right _ _
  have hDf_bound : ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ) 1, ‖fderiv ℝ H q‖ ≤ L * ‖q‖ := fun q hq ↦ by
    have h := (convex_closedBall (0 : ℝ × ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDf1.differentiable_one z)
      (fun z hz ↦ (hC z hz).trans (le_max_left _ 0))
      (Metric.mem_closedBall_self zero_le_one) hq
    have h0' : fderiv ℝ H (0 : ℝ × ℝ) = 0 := hH_fderiv0
    rw [h0', sub_zero] at h
    simpa using h
  refine ⟨L, hL, fun p hp ↦ ?_⟩
  have hball_sub : Metric.closedBall (0 : ℝ × ℝ) ‖p‖ ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 :=
    Metric.closedBall_subset_closedBall hp
  have hp_mem : p ∈ Metric.closedBall (0 : ℝ × ℝ) ‖p‖ := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have h := (convex_closedBall (0 : ℝ × ℝ) ‖p‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hH1.differentiable_one z)
    (fun z hz ↦ by
      have hz_norm : ‖z‖ ≤ ‖p‖ := by simpa [dist_eq_norm] using hz
      exact (hDf_bound z (hball_sub hz)).trans (mul_le_mul_of_nonneg_left hz_norm hL))
    (Metric.mem_closedBall_self (norm_nonneg p)) hp_mem
  have h0'' : H (0 : ℝ × ℝ) = 0 := hH0
  rw [h0'', sub_zero] at h
  simpa [H, Real.norm_eq_abs, sq, mul_assoc] using h

private lemma refl_symmetry_of_even_ode {V : ℝ × ℝ → ℝ × ℝ} {K_V : ℝ≥0}
    (hV_lip : LipschitzWith K_V V)
    (hV_sym : ∀ w ψ, V (w, -ψ) = (-(V (w, ψ)).1, (V (w, ψ)).2))
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ y, HasDerivAt γ (V (γ y)) y)
    {y₀ : ℝ} (hψ₀ : (γ y₀).2 = 0) (s : ℝ) :
    γ (y₀ + s) = ((γ (y₀ - s)).1, -(γ (y₀ - s)).2) := by
  let J : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  let η : ℝ → ℝ × ℝ := fun τ ↦ ((γ (y₀ - τ)).1, -(γ (y₀ - τ)).2)
  have hη : ∀ τ, HasDerivAt η (V (η τ)) τ := fun τ ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ y₀ - r) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub y₀
    have hcomp := (hγ (y₀ - τ)).scomp τ hsub
    have hJ : HasDerivAt η (J (-(1 : ℝ) • V (γ (y₀ - τ)))) τ :=
      J.hasFDerivAt.comp_hasDerivAt τ hcomp
    have hsym := hV_sym (γ (y₀ - τ)).1 (γ (y₀ - τ)).2
    have hpair : ((γ (y₀ - τ)).1, (γ (y₀ - τ)).2) = γ (y₀ - τ) := rfl
    rw [hpair] at hsym
    change HasDerivAt η (V ((γ (y₀ - τ)).1, -(γ (y₀ - τ)).2)) τ
    rw [hsym]
    refine hJ.congr_deriv ?_
    ext <;> simp [J]
  let ζ : ℝ → ℝ × ℝ := fun τ ↦ γ (y₀ + τ)
  have hζ : ∀ τ, HasDerivAt ζ (V (ζ τ)) τ := fun τ ↦ by
    have hadd : HasDerivAt (fun r : ℝ ↦ y₀ + r) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add y₀
    have hcomp := (hγ (y₀ + τ)).scomp τ hadd
    exact hcomp.congr_deriv (one_smul ℝ _)
  have h0 : η 0 = ζ 0 := by
    ext <;> simp [η, ζ, hψ₀]
  have heq : η = ζ := by
    rw [ODE.eq_globalSolution V hV_lip hη, ODE.eq_globalSolution V hV_lip hζ, h0]
  exact (congr_fun heq s).symm

/-- Existence of nontrivial small-amplitude periodic real-analytic solutions for an even
second-order autonomous ODE `w'' = G (w, w')` with `G (0, 0) = 0` and `∂_w G (0, 0) = -1`. -/
theorem exists_periodic_secondOrderEvenODE {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ⊤ G) (hG0 : G (0, 0) = 0)
    (hGeven : ∀ w ψ, G (w, -ψ) = G (w, ψ))
    (hGderiv : HasDerivAt (fun w ↦ G (w, 0)) (-1) 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ T > 0, ∃ w : ℝ → ℝ, ContDiff ℝ ⊤ w ∧ Function.Periodic w T ∧
      (∀ y, iteratedDeriv 2 w y = G (w y, deriv w y)) ∧
      (∀ y, |w y| < r ∧ |deriv w y| < r) ∧
      ∃ y₁ y₂, w y₁ ≠ w y₂ := by
  have hG2 : ContDiff ℝ 2 G := hG.of_le le_top
  obtain ⟨L, hL, hquad⟩ := quadratic_remainder_bound_of_even_ode hG2 hG0 hGeven hGderiv
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ (χ p.1 * χ p.2) • (p.2, G p)
  have hV_cd : ContDiff ℝ 1 V :=
    ((χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)).smul
      (contDiff_snd.prodMk (hG.of_le le_top))
  have hV_supp : ∀ p : ℝ × ℝ, 2 ≤ ‖p‖ → V p = 0 := by
    intro p hp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hp
    rcases hp with hp1 | hp2
    · have hχ : χ p.1 = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hp1)
      simp [V, hχ]
    · have hχ : χ p.2 = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hp2)
      simp [V, hχ]
  obtain ⟨K_V, hV_lip⟩ := lipschitzWith_of_compact_support_contDiff hV_cd hV_supp
  have hV_sym : ∀ w ψ, V (w, -ψ) = (-(V (w, ψ)).1, (V (w, ψ)).2) := fun w ψ ↦ by
    simp only [V, χ.neg ψ, hGeven w ψ]
    ext <;> simp [smul_eq_mul, mul_comm]
  have hV_one : ∀ p : ℝ × ℝ, ‖p‖ ≤ 1 → V p = (p.2, G p) := by
    intro p hp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hp
    have h1 : χ p.1 = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hp.1)
    have h2 : χ p.2 = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hp.2)
    simp [V, h1, h2]
  have hV0_eq : V (0, 0) = (0, 0) := by
    rw [hV_one (0, 0) (by simp), hG0]
  have hzero_sol : ODE.globalSolution V hV_lip (0, 0) = fun _ ↦ (0, 0) := by
    have hconst_all : ∀ y : ℝ, HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (V (0, 0)) y :=
      fun y ↦ by rw [hV0_eq]; exact hasDerivAt_const y ((0 : ℝ), (0 : ℝ))
    exact (ODE.eq_globalSolution V hV_lip hconst_all).symm
  let V₀ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -p.1)
  have hV₀_lip : LipschitzWith 1 V₀ := LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      V₀, sub_neg_eq_add, Real.norm_eq_abs]
    have habs : |-p.1 + q.1| = |p.1 - q.1| := by
      rw [← abs_neg (-p.1 + q.1)]
      congr 1
      ring
    rw [max_comm, habs]
  set C₁ : ℝ := Real.exp ((K_V : ℝ) * 4)
  have hC₁_pos : 0 < C₁ := Real.exp_pos _
  set C₂ : ℝ := L * C₁ ^ 2 * Real.exp 4
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hsin4_neg : Real.sin 4 < 0 := by
    have h1 : Real.sin 4 = -Real.sin (4 - Real.pi) := by
      have := Real.sin_add (4 - Real.pi) Real.pi
      simp only [sub_add_cancel, Real.sin_pi, mul_zero, Real.cos_pi, mul_neg, mul_one,
        add_zero] at this
      linarith
    have hpos : 0 < Real.sin (4 - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_lt_d4])
        (by linarith [Real.pi_gt_three])
    linarith
  set c₄ : ℝ := -Real.sin 4
  have hc₄_pos : 0 < c₄ := neg_pos.mpr hsin4_neg
  set r₁ : ℝ := min r 1
  have hr₁_pos : 0 < r₁ := lt_min hr zero_lt_one
  have hC₂1_pos : 0 < C₂ + 1 := by linarith
  set δ : ℝ :=
    min (1 / C₁) (min (r₁ / (2 * (C₂ + 1))) (min (1 / (3 * (C₂ + 1))) (c₄ / (2 * (C₂ + 1)))))
  have hδ_pos : 0 < δ := by positivity
  have hδC₁ : δ * C₁ ≤ 1 := by
    calc δ * C₁ ≤ (1 / C₁) * C₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hC₁_pos.le
      _ = 1 := one_div_mul_cancel hC₁_pos.ne'
  have hC₂δ_lt1 : C₂ * δ < 1 := by
    have h1 : δ ≤ 1 / (3 * (C₂ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C₂ * δ ≤ C₂ * (1 / (3 * (C₂ + 1))) := mul_le_mul_of_nonneg_left h1 hC₂_nn
      _ < (C₂ + 1) * (1 / (3 * (C₂ + 1))) := by gcongr; linarith
      _ = 1 / 3 := by field_simp
      _ < 1 := by norm_num
  have hC₂δ_lt23 : C₂ * δ < 2 / 3 := by
    have h1 : δ ≤ 1 / (3 * (C₂ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C₂ * δ ≤ C₂ * (1 / (3 * (C₂ + 1))) := mul_le_mul_of_nonneg_left h1 hC₂_nn
      _ < (C₂ + 1) * (1 / (3 * (C₂ + 1))) := by gcongr; linarith
      _ = 1 / 3 := by field_simp
      _ < 2 / 3 := by norm_num
  have hC₂δ_ltc₄ : C₂ * δ < c₄ := by
    have h1 : δ ≤ c₄ / (2 * (C₂ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc C₂ * δ ≤ C₂ * (c₄ / (2 * (C₂ + 1))) := mul_le_mul_of_nonneg_left h1 hC₂_nn
      _ < (C₂ + 1) * (c₄ / (2 * (C₂ + 1))) := by gcongr; linarith
      _ = c₄ / 2 := by field_simp
      _ < c₄ := half_lt_self hc₄_pos
  have hδ_r₁ : δ + C₂ * δ ^ 2 < r₁ := by
    have h1 : δ ≤ r₁ / (2 * (C₂ + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le : δ ≤ r₁ / 2 := calc
      δ ≤ r₁ / (2 * (C₂ + 1)) := h1
      _ ≤ r₁ / (2 * 1) := by gcongr; linarith
      _ = r₁ / 2 := by ring
    have hsq_lt : C₂ * δ ^ 2 < r₁ / 2 := by
      rw [sq, ← mul_assoc]
      calc (C₂ * δ) * δ < 1 * (r₁ / 2) :=
            mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hC₂δ_lt1 hδ_le
              (mul_nonneg hC₂_nn hδ_pos.le) (half_pos hr₁_pos)
        _ = r₁ / 2 := one_mul _
    linarith
  let γ : ℝ → ℝ × ℝ := ODE.globalSolution V hV_lip (δ, 0)
  have hγ_deriv : ∀ y, HasDerivAt γ (V (γ y)) y := ODE.hasDerivAt_globalSolution V hV_lip (δ, 0)
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hV_lip (δ, 0)
  have hγ0 : γ 0 = (δ, 0) := ODE.globalSolution_zero V hV_lip (δ, 0)
  have hγ_norm04 : ∀ y ∈ Set.Icc (0 : ℝ) 4, ‖γ y‖ ≤ δ * C₁ := by
    intro y hy
    have hdist := ODE.dist_globalSolution_le V hV_lip (δ, 0) (0, 0) y
    rw [hzero_sol, dist_eq_norm, dist_eq_norm] at hdist
    have h0eq : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [h0eq, sub_zero, sub_zero] at hdist
    change ‖γ y‖ ≤ ‖((δ, 0) : ℝ × ℝ)‖ * Real.exp ((K_V : ℝ) * |y|) at hdist
    have h0_norm : ‖((δ, 0) : ℝ × ℝ)‖ = δ := by
      simp [Prod.norm_def, abs_of_pos hδ_pos, hδ_pos.le]
    have habs : |y| ≤ 4 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    calc ‖γ y‖ ≤ ‖((δ, 0) : ℝ × ℝ)‖ * Real.exp ((K_V : ℝ) * |y|) := hdist
      _ ≤ δ * Real.exp ((K_V : ℝ) * 4) := by
          rw [h0_norm]
          gcongr
  let z : ℝ → ℝ × ℝ := fun y ↦ (δ * Real.cos y, -δ * Real.sin y)
  have hz_deriv : ∀ y, HasDerivAt z (V₀ (z y)) y := fun y ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ δ * Real.cos τ) (-δ * Real.sin y) y := by
      simpa [mul_neg] using (Real.hasDerivAt_cos y).const_mul δ
    have h2 : HasDerivAt (fun τ : ℝ ↦ -δ * Real.sin τ) (-(δ * Real.cos y)) y := by
      convert ((Real.hasDerivAt_sin y).const_mul δ).neg using 1
      ext τ
      simp
    exact h1.prodMk h2
  have hgron : ∀ y ∈ Set.Icc (0 : ℝ) 4, ‖γ y - z y‖ ≤ C₂ * δ ^ 2 := by
    have h := dist_le_of_approx_trajectories_ODE (v := fun _ ↦ V₀) (K := 1) (a := 0) (b := 4)
      (f := γ) (f' := fun y ↦ V (γ y)) (εf := L * C₁ ^ 2 * δ ^ 2)
      (g := z) (g' := fun y ↦ V₀ (z y)) (εg := 0) (δ := 0)
      (fun _ ↦ hV₀_lip) hγ_cont.continuousOn (fun y _ ↦ (hγ_deriv y).hasDerivWithinAt)
      (fun y hy ↦ ?_) (by fun_prop) (fun y _ ↦ (hz_deriv y).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (by simp [hγ0, z])
    · intro y hy
      have hy' := h y hy
      rw [dist_eq_norm, sub_zero, add_zero] at hy'
      rw [gronwallBound_of_K_ne_0 (by norm_num)] at hy'
      simp only [NNReal.coe_one, zero_mul, zero_add, div_one, one_mul] at hy'
      have hexp : Real.exp y - 1 ≤ Real.exp 4 := by
        linarith [Real.exp_le_exp.mpr hy.2]
      calc ‖γ y - z y‖ ≤ L * C₁ ^ 2 * δ ^ 2 * (Real.exp y - 1) := hy'
        _ ≤ L * C₁ ^ 2 * δ ^ 2 * Real.exp 4 := by gcongr
        _ = C₂ * δ ^ 2 := by ring
    · have hy_icc : y ∈ Set.Icc (0 : ℝ) 4 := Set.Ico_subset_Icc_self hy
      have hγ_le1 : ‖γ y‖ ≤ 1 := (hγ_norm04 y hy_icc).trans hδC₁
      rw [dist_eq_norm, hV_one (γ y) hγ_le1]
      have hdiff_eq : ((γ y).2, G (γ y)) - V₀ (γ y) = (0, G (γ y) + (γ y).1) := by
        ext <;> simp [V₀, sub_neg_eq_add]
      rw [hdiff_eq, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
      calc |G (γ y) + (γ y).1| ≤ L * ‖γ y‖ ^ 2 := hquad (γ y) hγ_le1
        _ ≤ L * (δ * C₁) ^ 2 := by gcongr; exact hγ_norm04 y hy_icc
        _ = L * C₁ ^ 2 * δ ^ 2 := by ring
  have hψ2_neg : (γ 2).2 < 0 := by
    have h2 := hgron 2 ⟨by norm_num, by norm_num⟩
    have h2_snd : |(γ 2).2 - (-δ * Real.sin 2)| ≤ C₂ * δ ^ 2 :=
      (norm_snd_le (γ 2 - z 2)).trans h2
    have hsin2 : 2 / 3 < Real.sin 2 := by
      have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 2)
      linarith
    have hupper : (γ 2).2 ≤ C₂ * δ ^ 2 - δ * Real.sin 2 := by
      linarith [(abs_le.mp h2_snd).2]
    nlinarith [hδ_pos, hC₂δ_lt23]
  have hψ4_pos : 0 < (γ 4).2 := by
    have h4 := hgron 4 ⟨by norm_num, le_rfl⟩
    have h4_snd : |(γ 4).2 - (-δ * Real.sin 4)| ≤ C₂ * δ ^ 2 :=
      (norm_snd_le (γ 4 - z 4)).trans h4
    have hc4_eq : -δ * Real.sin 4 = δ * c₄ := by simp [c₄]
    have hlower : δ * c₄ - C₂ * δ ^ 2 ≤ (γ 4).2 := by
      linarith [(abs_le.mp h4_snd).1, hc4_eq]
    nlinarith [hδ_pos, hC₂δ_ltc₄, hlower]
  obtain ⟨y₁, hy₁_icc, hy₁_zero⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 4)
    (continuous_snd.comp hγ_cont).continuousOn ⟨hψ2_neg.le, hψ4_pos.le⟩
  have hγ_even0 : ∀ s, γ (-s) = ((γ s).1, -(γ s).2) := fun s ↦ by
    have h0' : (γ 0).2 = 0 := by simp [hγ0]
    have h := refl_symmetry_of_even_ode hV_lip hV_sym hγ_deriv h0' (-s)
    simp only [zero_add, zero_sub, neg_neg] at h
    exact h
  have hγ_refl1 : ∀ s, γ (y₁ + s) = ((γ (y₁ - s)).1, -(γ (y₁ - s)).2) :=
    refl_symmetry_of_even_ode hV_lip hV_sym hγ_deriv hy₁_zero
  set T : ℝ := 2 * y₁
  have hT_pos : 0 < T := by linarith [hy₁_icc.1]
  have hγ_per : Function.Periodic γ T := fun y ↦ by
    have h1 : y + T = y₁ + (y₁ + y) := by ring
    have h2 : y₁ - (y₁ + y) = -y := by ring
    rw [h1, hγ_refl1 (y₁ + y), h2, hγ_even0 y]
    simp
  have hγ_bound : ∀ y, ‖γ y‖ < r₁ := by
    intro y
    obtain ⟨y', hy'_ico, hy'_eq⟩ := hγ_per.exists_mem_Ico hT_pos y (-y₁)
    rw [hy'_eq]
    have hy'_abs : |y'| ≤ y₁ := abs_le.mpr ⟨hy'_ico.1, by linarith [hy'_ico.2]⟩
    have hy'_04 : |y'| ∈ Set.Icc (0 : ℝ) 4 := ⟨abs_nonneg y', hy'_abs.trans hy₁_icc.2⟩
    have hnorm_abs : ‖γ y'‖ = ‖γ |y'|‖ := by
      rcases le_total 0 y' with hy'0 | hy'0
      · rw [abs_of_nonneg hy'0]
      · rw [abs_of_nonpos hy'0, hγ_even0 y']
        simp [Prod.norm_def]
    rw [hnorm_abs]
    have hz_norm : ‖z |y'|‖ ≤ δ := by
      simp only [z, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hδ_pos]
      exact max_le (mul_le_of_le_one_right hδ_pos.le (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right hδ_pos.le (Real.abs_sin_le_one _))
    calc ‖γ |y'|‖ ≤ ‖z |y'|‖ + ‖γ |y'| - z |y'|‖ := by
          simpa [add_comm] using norm_le_norm_sub_add (γ |y'|) (z |y'|)
      _ ≤ δ + C₂ * δ ^ 2 := add_le_add hz_norm (hgron |y'| hy'_04)
      _ < r₁ := hδ_r₁
  have hγ_eq_exact : ∀ y, HasDerivAt γ ((γ y).2, G (γ y)) y := fun y ↦ by
    have hlt1 : ‖γ y‖ ≤ 1 := (hγ_bound y).le.trans (min_le_right _ _)
    simpa [hV_one (γ y) hlt1] using hγ_deriv y
  have hV_exact_an : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ (p.2, G p)) univ :=
    analyticOnNhd_snd.prod (contDiff_omega_iff_analyticOnNhd.mp hG)
  have hγ_an : AnalyticOnNhd ℝ γ univ := analyticOnNhd_of_hasDerivAt hV_exact_an hγ_eq_exact
  let w : ℝ → ℝ := fun y ↦ (γ y).1
  refine ⟨T, hT_pos, w, contDiff_omega_iff_analyticOnNhd.mpr (analyticOnNhd_fst.comp hγ_an
    (mapsTo_univ _ _)), fun y ↦ congrArg Prod.fst (hγ_per y), fun y ↦ ?_, fun y ↦ ?_,
    0, 2, ?_⟩
  · have hw_deriv : ∀ τ, HasDerivAt w (γ τ).2 τ := fun τ ↦ (hγ_eq_exact τ).fst
    have hderiv_eq : deriv w = fun τ ↦ (γ τ).2 := funext fun τ ↦ (hw_deriv τ).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
    exact HasDerivAt.deriv (hγ_eq_exact y).snd
  · have hw_deriv : HasDerivAt w (γ y).2 y := (hγ_eq_exact y).fst
    rw [hw_deriv.deriv]
    have hlt : ‖γ y‖ < r := (hγ_bound y).trans_le (min_le_left _ _)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hlt
    exact hlt
  · have hw0 : w 0 = δ := by simp [w, hγ0]
    have h2 := hgron 2 ⟨by norm_num, by norm_num⟩
    have h2_fst : |w 2 - δ * Real.cos 2| ≤ C₂ * δ ^ 2 :=
      (norm_fst_le (γ 2 - z 2)).trans h2
    have hcos2_neg : Real.cos 2 < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_d4])
        (by linarith [Real.pi_gt_three])
    have hw2_lt : w 2 < δ := by
      have h1 : w 2 ≤ δ * Real.cos 2 + C₂ * δ ^ 2 := by linarith [(abs_le.mp h2_fst).2]
      have h2 : δ * Real.cos 2 < 0 := mul_neg_of_pos_of_neg hδ_pos hcos2_neg
      nlinarith [hδ_pos, hC₂δ_lt1]
    linarith

/-- Rescaled version of `exists_periodic_secondOrderEvenODE` for general negative
linearization `∂_w G (0, 0) = -ω²` (`ω ≠ 0`). -/
theorem exists_periodic_secondOrderEvenODE_of_neg {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ⊤ G) (hG0 : G (0, 0) = 0)
    (hGeven : ∀ w ψ, G (w, -ψ) = G (w, ψ))
    {«ω» : ℝ} (hω : «ω» ≠ 0) (hGderiv : HasDerivAt (fun w ↦ G (w, 0)) (-(«ω» ^ 2)) 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ T > 0, ∃ w : ℝ → ℝ, ContDiff ℝ ⊤ w ∧ Function.Periodic w T ∧
      (∀ y, iteratedDeriv 2 w y = G (w y, deriv w y)) ∧
      (∀ y, |w y| < r ∧ |deriv w y| < r) ∧
      ∃ y₁ y₂, w y₁ ≠ w y₂ := by
  set ω' : ℝ := |«ω»|
  have hω'_pos : 0 < ω' := abs_pos.mpr hω
  have hω'_sq : ω' ^ 2 = «ω» ^ 2 := sq_abs «ω»
  let G' : ℝ × ℝ → ℝ := fun p ↦ (ω' ^ 2)⁻¹ * G (p.1, ω' * p.2)
  have hG'_an : AnalyticOnNhd ℝ G' univ := by
    have hG_an : AnalyticOnNhd ℝ G univ := contDiff_omega_iff_analyticOnNhd.mp hG
    have hmap : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ (p.1, ω' * p.2)) univ :=
      analyticOnNhd_fst.prod (analyticOnNhd_const.mul analyticOnNhd_snd)
    exact analyticOnNhd_const.mul (hG_an.comp hmap (mapsTo_univ _ _))
  have hG'_cd : ContDiff ℝ ⊤ G' := contDiff_omega_iff_analyticOnNhd.mpr hG'_an
  have hG'0 : G' (0, 0) = 0 := by simp [G', hG0]
  have hG'even : ∀ w ψ, G' (w, -ψ) = G' (w, ψ) := fun w ψ ↦ by
    simp only [G', mul_neg, hGeven]
  have hG'deriv : HasDerivAt (fun w ↦ G' (w, 0)) (-1) 0 := by
    have h := hGderiv.const_mul (ω' ^ 2)⁻¹
    have hval : (ω' ^ 2)⁻¹ * -(«ω» ^ 2) = -1 := by
      rw [hω'_sq]
      field_simp [hω]
    simpa [G', hval] using h
  set r' : ℝ := min r (r / ω')
  have hr' : 0 < r' := lt_min hr (div_pos hr hω'_pos)
  obtain ⟨T', hT', u, hu_cd, hu_per, hu_ode, hu_bound, z₁, z₂, huz⟩ :=
    exists_periodic_secondOrderEvenODE hG'_cd hG'0 hG'even hG'deriv hr'
  set T : ℝ := T' / ω'
  have hT_pos : 0 < T := div_pos hT' hω'_pos
  let w : ℝ → ℝ := fun y ↦ u (ω' * y)
  have hw_an : AnalyticOnNhd ℝ w univ :=
    (contDiff_omega_iff_analyticOnNhd.mp hu_cd).comp
      (analyticOnNhd_const.mul analyticOnNhd_id) (mapsTo_univ _ _)
  have hw_cd : ContDiff ℝ ⊤ w := contDiff_omega_iff_analyticOnNhd.mpr hw_an
  have hw_per : Function.Periodic w T := fun y ↦ by
    simp only [w, T]
    have harg : ω' * (y + T' / ω') = ω' * y + T' := by
      field_simp [hω'_pos.ne']
    rw [harg, hu_per]
  have hw_deriv : ∀ y, deriv w y = ω' * deriv u (ω' * y) := fun y ↦ by
    have h1 : HasDerivAt (fun τ ↦ ω' * τ) ω' y := by
      simpa using (hasDerivAt_id y).const_mul ω'
    have h2 : HasDerivAt u (deriv u (ω' * y)) (ω' * y) :=
      ((hu_cd.of_le le_top : ContDiff ℝ 1 u).differentiable_one (ω' * y)).hasDerivAt
    have hcomp : HasDerivAt (fun τ ↦ u (ω' * τ)) (deriv u (ω' * y) * ω') y := h2.comp y h1
    simpa [w, mul_comm] using hcomp.deriv
  have hw_it2 : ∀ y, iteratedDeriv 2 w y = ω' ^ 2 * iteratedDeriv 2 u (ω' * y) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h_eq : deriv w = fun τ ↦ ω' * deriv u (ω' * τ) := funext hw_deriv
    rw [h_eq]
    have h1 : HasDerivAt (fun τ ↦ ω' * τ) ω' y := by
      simpa using (hasDerivAt_id y).const_mul ω'
    have h2 : HasDerivAt (fun τ ↦ deriv u τ) (iteratedDeriv 2 u (ω' * y)) (ω' * y) := by
      have hd := ((hu_cd.of_le le_top : ContDiff ℝ 2 u).differentiable_iteratedDeriv 1
        (by norm_num) (ω' * y)).hasDerivAt
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd
    have hcomp : HasDerivAt (fun τ ↦ deriv u (ω' * τ)) (iteratedDeriv 2 u (ω' * y) * ω') y :=
      h2.comp y h1
    simpa [mul_assoc, sq, mul_comm ω'] using hcomp.const_mul ω' |>.deriv
  refine ⟨T, hT_pos, w, hw_cd, hw_per, fun y ↦ ?_, fun y ↦ ?_, z₁ / ω', z₂ / ω', ?_⟩
  · rw [hw_it2 y, hu_ode (ω' * y), hw_deriv y]
    simp only [G', w]
    field_simp [hω'_pos.ne']
  · refine ⟨(hu_bound (ω' * y)).1.trans_le (min_le_left _ _), ?_⟩
    rw [hw_deriv y, abs_mul, abs_of_pos hω'_pos]
    calc ω' * |deriv u (ω' * y)| < ω' * r' :=
          mul_lt_mul_of_pos_left (hu_bound (ω' * y)).2 hω'_pos
      _ ≤ ω' * (r / ω') := mul_le_mul_of_nonneg_left (min_le_right _ _) hω'_pos.le
      _ = r := mul_div_cancel₀ r hω'_pos.ne'
  · simp only [w]
    have h1 : ω' * (z₁ / ω') = z₁ := mul_div_cancel₀ z₁ hω'_pos.ne'
    have h2 : ω' * (z₂ / ω') = z₂ := mul_div_cancel₀ z₂ hω'_pos.ne'
    rwa [h1, h2]

end PeriodicDispersive

end

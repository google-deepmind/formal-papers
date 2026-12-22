/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import TauCeti.Analysis.GradientFlow.MaximalSlope.Basic
import TauCeti.Analysis.GradientFlow.Slope
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real-Analytic Gradient-Flow Convergence

This module combines the real-analytic Kurdyka–Łojasiewicz theorem
(`PaperLib.Optimization.VariationalAnalysis.AnalyticKL`) with metric maximal-slope trajectory
convergence (`PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence`) and precompact
ω-limit set geometry (`PaperLib.Analysis.ODE.OmegaLimitCompact`) to prove finite-length
convergence of real-analytic gradient flows $u'(t) = -\nabla f(u(t))$ on finite-dimensional real
inner product spaces, under standard Lean axioms.

## Main declarations

- `VariationalAnalysis.hasLocalMetricKLAt_of_analyticAt`: every real-analytic function `f : E → ℝ`
  on a finite-dimensional real inner product space satisfies `TauCeti.HasLocalMetricKLAt` at each
  point of analyticity.
- `VariationalAnalysis.tendsto_of_hasDerivWithinAt_neg_gradient_of_isCompact_closure`: any
  gradient-flow trajectory `u` of a real-analytic function `f` on an open set `U` whose tail
  closure `closure (u '' Set.Ici t₀)` is compact and contained in `U` has finite total metric
  length on `Set.Ioi t₀` and converges as `t → ∞` to a critical point `x_lim ∈ U` with
  `gradient f x_lim = 0`.
- `VariationalAnalysis.tendsto_of_hasDerivWithinAt_neg_gradient_of_isBounded`: bounded-trajectory
  corollary using `ProperSpace E`.
- `VariationalAnalysis.tendsto_of_hasDerivWithinAt_neg_gradient_univ_of_isBounded`: global
  real-analytic corollary on `Set.univ`.
- Active and sharpness witnesses:
  `VariationalAnalysis.analyticGradientFlow_cos_active_witness`,
  `VariationalAnalysis.analyticGradientFlow_nontrivial_active_witness`,
  `VariationalAnalysis.analyticGradientFlow_exp_unbounded_witness`,
  `VariationalAnalysis.analyticGradientFlow_boundary_escape_witness`.

## References

* Ashok Vardhan Makkuva, Marco Bondaschi, Chanakya Ekbote, Adway Girish, Alliot Nagle, et al.,
  *Local to Global: Learning Dynamics and Effect of Initialization for Transformers*,
  arXiv:2406.03072 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Interval

namespace VariationalAnalysis

/-! ### Local Metric KL Regularity for Real-Analytic Potentials -/

section LocalMetricKL

/-- Every real-analytic function `f : E → ℝ` at `x₀` on a finite-dimensional real inner product
space satisfies the local metric Kurdyka–Łojasiewicz property `TauCeti.HasLocalMetricKLAt` at
`x₀`. -/
theorem hasLocalMetricKLAt_of_analyticAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    TauCeti.HasLocalMetricKLAt (fun x ↦ (f x : EReal)) x₀ := by
  obtain ⟨_, _, U₁, hU₁, η, ψ, hψ, hkl⟩ := hasLocalSubdiffKLAt_of_analyticAt hf
  obtain ⟨V, hV, hfV⟩ := hf.exists_mem_nhds_analyticOnNhd
  refine TauCeti.hasLocalMetricKLAt_iff.2 ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _,
    U₁ ∩ V, Filter.inter_mem hU₁ hV, η, ψ, hψ, fun y hy _ _ hmem ↦ ?_⟩
  have hy_an : AnalyticAt ℝ f y := hfV y hy.2
  have hfd : HasFDerivAt f (fderiv ℝ f y) y := hy_an.differentiableAt.hasFDerivAt
  have hξ : fderiv ℝ f y ∈ limitingSubdiff (fun z ↦ (f z : EReal)) y := by
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hy_an.contDiffAt, Set.mem_singleton_iff]
  have h1 := hkl y hy.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hmem (fderiv ℝ f y) hξ
  have hd_pos : 0 < deriv ψ ((f y : EReal).toReal - (f x₀ : EReal).toReal) :=
    hψ.deriv_pos ⟨sub_pos.2 hmem.1, by linarith [hmem.2]⟩
  rw [hfd.descendingSlope_eq, ← ofReal_norm, ← ENNReal.ofReal_mul hd_pos.le, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h1

end LocalMetricKL

/-! ### Tubular Cutoff, Antitonicity, and Gradient-Flow Convergence -/

section GradientFlowConvergence

private lemma exists_pos_tubular_subset_of_isCompact {E : Type*} [MetricSpace E]
    {K U : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r₀ > (0 : ℝ), ∀ x, Metric.infDist x K ≤ r₀ → x ∈ U := by
  have hex : ∀ x : K, ∃ r > (0 : ℝ), Metric.ball x.val r ⊆ U := fun x ↦
    Metric.isOpen_iff.1 hU x.val (hKU x.property)
  choose r hr_pos hr_sub using hex
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.val (r x / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover
    (fun x : K ↦ Metric.ball x.val (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hK_ne
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hs hw)
    exact ⟨x, hx⟩
  let ε : ℝ := s.inf' hs_ne fun x ↦ r x / 2
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr_pos x)
  refine ⟨ε / 2, half_pos hε_pos, fun y hy ↦ ?_⟩
  have hy_lt : Metric.infDist y K < ε := hy.trans_lt (half_lt_self hε_pos)
  obtain ⟨w, hwK, hyw⟩ := (Metric.infDist_lt_iff hK_ne).1 hy_lt
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs hwK)
  have hε_le : ε ≤ r x / 2 := Finset.inf'_le (f := fun z ↦ r z / 2) hxs
  rw [Metric.mem_ball] at hwx
  exact hr_sub x (Metric.mem_ball.2 ((dist_triangle y w x.val).trans_lt (by linarith)))

private lemma descendingSlope_congr_of_eventuallyEq {X : Type*} [EMetricSpace X]
    {φ₁ φ₂ : X → EReal} {x : X} (hx : φ₁ x = φ₂ x) (h : φ₁ =ᶠ[𝓝[≠] x] φ₂) :
    TauCeti.descendingSlope φ₁ x = TauCeti.descendingSlope φ₂ x := by
  simp only [TauCeti.descendingSlope_def]
  refine limsup_congr (h.mono fun y hy ↦ ?_)
  rw [hx, hy]

private lemma lowerSemicontinuous_cutoff_ereal {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {r₀ : ℝ} {f : E → ℝ}
    (hf_cont : ContinuousOn f {x : E | Metric.infDist x K ≤ r₀}) :
    LowerSemicontinuous (fun x ↦ if Metric.infDist x K ≤ r₀ then (f x : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  have hF : IsClosed {x : E | Metric.infDist x K ≤ r₀} :=
    isClosed_Iic.preimage (Metric.continuous_infDist_pt K)
  induction c with
  | bot =>
    have hempty : ((fun x ↦ if Metric.infDist x K ≤ r₀ then (f x : EReal) else ⊤) ⁻¹'
        Set.Iic (⊥ : EReal)) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      split_ifs
      · exact (EReal.bot_lt_coe _).not_ge
      · exact not_le.2 bot_lt_top
    rw [hempty]
    exact isClosed_empty
  | top =>
    simp
  | coe r =>
    have heq : ((fun x ↦ if Metric.infDist x K ≤ r₀ then (f x : EReal) else ⊤) ⁻¹'
        Set.Iic (r : EReal)) = {x : E | Metric.infDist x K ≤ r₀} ∩ f ⁻¹' Set.Iic r := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    rw [heq]
    exact hf_cont.preimage_isClosed_of_isClosed hF isClosed_Iic

private lemma tendsto_of_antitoneOn_of_tendsto_seq {H : ℝ → ℝ} {a L : ℝ}
    (hH : AntitoneOn H (Set.Ici a)) {t : ℕ → ℝ} (ht_ge : ∀ k, a ≤ t k)
    (ht_top : Tendsto t atTop atTop) (hlim : Tendsto (H ∘ t) atTop (𝓝 L)) :
    Tendsto H atTop (𝓝 L) := by
  have hge : ∀ s ≥ a, L ≤ H s := fun s hs ↦ by
    refine le_of_tendsto hlim ?_
    filter_upwards [ht_top.eventually (eventually_ge_atTop s)] with k hk
    exact hH hs (ht_ge k) hk
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right L hε))).exists
  dsimp only [Function.comp_apply] at hk
  refine ⟨t k, fun s hs ↦ ?_⟩
  have hsa : a ≤ s := (ht_ge k).trans hs
  have h1 : L ≤ H s := hge s hsa
  have h2 : H s ≤ H (t k) := hH (ht_ge k) hsa hs
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Real-Analytic Gradient-Flow Finite-Length Convergence**: if `f : E → ℝ` is real-analytic on
an open set `U` in a finite-dimensional real inner product space `E`, and `u : ℝ → E` solves
`HasDerivWithinAt u (-gradient f (u t)) (Set.Ici t₀) t` for all `t ≥ t₀` with compact tail
closure `closure (u '' Set.Ici t₀) ⊆ U`, then there exists `x_lim ∈ U` such that `u t → x_lim` as
`t → ∞`, `gradient f x_lim = 0`, and `∫⁻ t in Set.Ioi t₀, metricDerivative u t < ⊤`. -/
theorem tendsto_of_hasDerivWithinAt_neg_gradient_of_isCompact_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {U : Set E} {u : ℝ → E} {t₀ : ℝ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hu : ∀ t ≥ t₀, HasDerivWithinAt u (-gradient f (u t)) (Set.Ici t₀) t)
    (hcomp : IsCompact (closure (u '' Set.Ici t₀)))
    (hsub : closure (u '' Set.Ici t₀) ⊆ U) :
    ∃ x_lim ∈ U, Filter.Tendsto u Filter.atTop (𝓝 x_lim) ∧ gradient f x_lim = 0 ∧
      ∫⁻ t in Set.Ioi t₀, TauCeti.metricDerivative u t < ⊤ := by
  let K : Set E := closure (u '' Set.Ici t₀)
  have hK_ne : K.Nonempty := ⟨u t₀, subset_closure ⟨t₀, le_rfl, rfl⟩⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := exists_pos_tubular_subset_of_isCompact hcomp hK_ne hU hsub
  let F : Set E := {x : E | Metric.infDist x K ≤ r₀}
  let O : Set E := {x : E | Metric.infDist x K < r₀}
  have hO_open : IsOpen O := isOpen_lt (Metric.continuous_infDist_pt K) continuous_const
  have hOF : O ⊆ F := fun _ hx ↦ le_of_lt (by simpa [O] using hx)
  have hKO : K ⊆ O := fun x hx ↦ by simpa [O, Metric.infDist_zero_of_mem hx] using hr₀_pos
  have hFU : F ⊆ U := fun x hx ↦ hr₀_sub x hx
  have hgrad_cont : ContinuousOn (gradient f) U :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hf.fderiv.continuousOn
  let φ₀ : E → EReal := fun x ↦ if Metric.infDist x K ≤ r₀ then (f x : EReal) else ⊤
  have hφ₀_lsc : LowerSemicontinuous φ₀ :=
    lowerSemicontinuous_cutoff_ereal (hf.continuousOn.mono hFU)
  have hφ₀_eq_O : ∀ x ∈ O, φ₀ x = (f x : EReal) := fun x hx ↦
    ite_eq_left_iff.2 fun h ↦ absurd (hOF hx) h
  have hslope_eq_O : ∀ x ∈ O,
      TauCeti.descendingSlope φ₀ x = TauCeti.descendingSlope (fun y ↦ (f y : EReal)) x := by
    intro x hx
    refine descendingSlope_congr_of_eventuallyEq (hφ₀_eq_O x hx) ?_
    filter_upwards [nhdsWithin_le_nhds (hO_open.mem_nhds hx)] with y hy
    exact hφ₀_eq_O y hy
  have hu_at : ∀ t ≥ t₀ + 1, HasDerivAt u (-gradient f (u t)) t := fun t ht ↦
    (hu t (by linarith)).hasDerivAt (Ici_mem_nhds (by linarith))
  have hu_cont : ContinuousOn u (Set.Ici (t₀ + 1)) := fun t ht ↦
    (hu_at t ht).continuousAt.continuousWithinAt
  have hu_O : ∀ t ≥ t₀ + 1, u t ∈ O := fun t ht ↦
    hKO (subset_closure ⟨t, show t₀ ≤ t by linarith, rfl⟩)
  have hu_U : ∀ t ≥ t₀ + 1, u t ∈ U := fun t ht ↦ hFU (hOF (hu_O t ht))
  have hu_f : TauCeti.IsCurveOfMaximalSlope 2 2 (fun x ↦ (f x : EReal))
      (TauCeti.descendingSlope fun x ↦ (f x : EReal)) u (Set.Ici (t₀ + 1)) := by
    refine TauCeti.isCurveOfMaximalSlope_of_hasGradientAt
      (fun t ht ↦ (hf (u t) (hu_U t ht)).differentiableAt.hasGradientAt)
      (fun t ht ↦ hu_at t ht) ?_
    exact hgrad_cont.comp hu_cont (fun t ht ↦ hu_U t ht)
  have hu_φ : TauCeti.IsCurveOfMaximalSlope 2 2 φ₀ (TauCeti.descendingSlope φ₀) u
      (Set.Ici (t₀ + 1)) := by
    refine TauCeti.isCurveOfMaximalSlope_iff.2 ⟨fun s hs ↦ ?_, fun s hs t ht hst ↦ ?_⟩
    · rw [hφ₀_eq_O (u s) (hu_O s hs)]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · refine ⟨hu_f.absolutelyContinuousOnInterval hs ht, ?_⟩
      have hdiss_eq :
          TauCeti.dissipation 2 2 (TauCeti.descendingSlope φ₀) u s t =
            TauCeti.dissipation 2 2 (TauCeti.descendingSlope fun x ↦ (f x : EReal)) u s t := by
        simp only [TauCeti.dissipation_def]
        congr 2
        refine setLIntegral_congr_fun measurableSet_uIoc fun r hr ↦ ?_
        rw [uIoc_of_le hst] at hr
        have hr1 : r ∈ Set.Ici (t₀ + 1) := (hs.trans hr.1.le)
        rw [hslope_eq_O (u r) (hu_O r hr1)]
      rw [hdiss_eq, hφ₀_eq_O (u t) (hu_O t ht), hφ₀_eq_O (u s) (hu_O s hs)]
      exact hu_f.apply_add_dissipation_le hs ht hst
  obtain ⟨x_star, hx_star_Ω⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp
  have hx_star_K : x_star ∈ K := by
    rw [ODE.omegaLimitSet_eq_iInter_closure] at hx_star_Ω
    exact Set.mem_iInter.mp hx_star_Ω t₀
  have hx_star_U : x_star ∈ U := hsub hx_star_K
  have hx_star_O : x_star ∈ O := hKO hx_star_K
  have hkl_star : TauCeti.HasLocalMetricKLAt φ₀ x_star := by
    obtain ⟨_, _, W, hW, η, ψ, hsat⟩ := hasLocalMetricKLAt_of_analyticAt (hf x_star hx_star_U)
    refine TauCeti.hasLocalMetricKLAt_iff.2 ⟨?_, ?_, W ∩ O,
      Filter.inter_mem hW (hO_open.mem_nhds hx_star_O), η, ψ, hsat.1, fun y hy htop hbot hmem ↦ ?_⟩
    · rw [hφ₀_eq_O x_star hx_star_O]; exact EReal.coe_ne_top _
    · rw [hφ₀_eq_O x_star hx_star_O]; exact EReal.coe_ne_bot _
    · rw [hφ₀_eq_O x_star hx_star_O]
      rw [hφ₀_eq_O x_star hx_star_O] at hmem
      rw [hφ₀_eq_O y hy.2] at htop hbot hmem ⊢
      rw [hslope_eq_O y hy.2]
      exact hsat.2 y hy.1 htop hbot hmem
  have hlim_φ : Tendsto (fun t ↦ φ₀ (u t)) atTop (𝓝 (φ₀ x_star)) := by
    obtain ⟨s, hs_ge, hs_top, hs_lim⟩ :=
      (ODE.mem_omegaLimitSet_iff_exists_seq_ge (t₀ + 1)).1 hx_star_Ω
    have hf_anti : AntitoneOn (fun t ↦ f (u t)) (Set.Ici (t₀ + 1)) := fun a ha b hb hab ↦
      EReal.coe_le_coe_iff.1 (hu_f.antitoneOn ha hb hab)
    have hf_seq : Tendsto ((fun t ↦ f (u t)) ∘ s) atTop (𝓝 (f x_star)) :=
      (hf x_star hx_star_U).continuousAt.tendsto.comp hs_lim
    have hf_lim : Tendsto (fun t ↦ f (u t)) atTop (𝓝 (f x_star)) :=
      tendsto_of_antitoneOn_of_tendsto_seq hf_anti hs_ge hs_top hf_seq
    have hcoe_lim : Tendsto (fun t ↦ (f (u t) : EReal)) atTop (𝓝 (f x_star : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hf_lim
    rw [hφ₀_eq_O x_star hx_star_O]
    exact hcoe_lim.congr'
      ((eventually_ge_atTop (t₀ + 1)).mono fun t ht ↦ (hφ₀_eq_O (u t) (hu_O t ht)).symm)
  obtain ⟨hlen_tail, hlim_u⟩ :=
    hu_φ.lintegral_lt_top_and_tendsto_of_mapClusterPt_of_hasLocalMetricKLAt
      hφ₀_lsc (fun _ _ _ ↦ le_rfl) hx_star_Ω hlim_φ hkl_star
  have hgrad_at : ContinuousAt (gradient f) x_star :=
    (hgrad_cont.continuousWithinAt hx_star_U).continuousAt (hU.mem_nhds hx_star_U)
  have hneg_grad_lim : Tendsto (fun s ↦ -gradient f (u s)) atTop (𝓝 (-gradient f x_star)) :=
    (hgrad_at.tendsto.comp hlim_u).neg
  have hdiff_lim : Tendsto (fun t ↦ u (t + 1) - u t) atTop (𝓝 (-gradient f x_star)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hneg_grad_lim (ε / 2) (half_pos hε)
    refine ⟨max T (t₀ + 1), fun t ht ↦ ?_⟩
    have ht1 : t₀ + 1 ≤ t := (le_max_right _ _).trans ht
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have hcont_seg : ContinuousOn (fun s ↦ -gradient f (u s)) (uIcc t (t + 1)) := by
      rw [uIcc_of_le (by linarith)]
      exact (hgrad_cont.neg.comp hu_cont (fun s hs ↦ hu_U s hs)).mono
        (fun s hs ↦ ht1.trans hs.1)
    have hint_eq : ∫ s in t..(t + 1), (-gradient f (u s)) = u (t + 1) - u t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
        hcont_seg.intervalIntegrable
      rw [uIcc_of_le (by linarith)] at hs
      exact hu_at s (ht1.trans hs.1)
    have hconst_eq : ∫ _ in t..(t + 1), (-gradient f x_star) = -gradient f x_star := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    have hsub_eq : u (t + 1) - u t - (-gradient f x_star) =
        ∫ s in t..(t + 1), (-gradient f (u s) - (-gradient f x_star)) := by
      rw [intervalIntegral.integral_sub hcont_seg.intervalIntegrable
        _root_.intervalIntegrable_const, hint_eq, hconst_eq]
    rw [dist_eq_norm, hsub_eq]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + 1)
      (C := ε / 2) (f := fun s ↦ -gradient f (u s) - (-gradient f x_star)) fun s hs ↦ by
        rw [uIoc_of_le (by linarith)] at hs
        have hst := hT s (htT.trans hs.1.le)
        rw [dist_eq_norm] at hst
        exact hst.le
    rw [add_sub_cancel_left, abs_one, mul_one] at hnorm_le
    exact hnorm_le.trans_lt (half_lt_self hε)
  have hzero_lim : Tendsto (fun t ↦ u (t + 1) - u t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ u (t + 1)) atTop (𝓝 x_star) :=
      hlim_u.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    simpa only [sub_self] using h1.sub hlim_u
  have hgrad0 : gradient f x_star = 0 :=
    neg_eq_zero.1 (tendsto_nhds_unique hdiff_lim hzero_lim)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hgrad_cont.mono hsub)
  have hlip : LipschitzOnWith C.toNNReal u (Set.Icc t₀ (t₀ + 1)) := by
    refine (convex_Icc t₀ (t₀ + 1)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (hu t ht.1).mono Set.Icc_subset_Ici_self) fun t ht ↦ ?_
    rw [nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hC (u t) (subset_closure ⟨t, ht.1, rfl⟩)).trans (le_max_left _ _)
  have hhead_lt : ∫⁻ t in Set.Ioc t₀ (t₀ + 1), TauCeti.metricDerivative u t < ⊤ := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    calc ∫⁻ t in Set.Ioo t₀ (t₀ + 1), TauCeti.metricDerivative u t
        ≤ ∫⁻ _ in Set.Ioo t₀ (t₀ + 1), (C.toNNReal : ℝ≥0∞) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
              hlip.metricDerivative_le (Icc_mem_nhds ht.1 ht.2))
      _ = (C.toNNReal : ℝ≥0∞) * volume (Set.Ioo t₀ (t₀ + 1)) :=
          MeasureTheory.setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp [Real.volume_Ioo])
  have hsplit : ∫⁻ t in Set.Ioi t₀, TauCeti.metricDerivative u t =
      (∫⁻ t in Set.Ioc t₀ (t₀ + 1), TauCeti.metricDerivative u t) +
        ∫⁻ t in Set.Ioi (t₀ + 1), TauCeti.metricDerivative u t := by
    rw [← MeasureTheory.lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  exact ⟨x_star, hx_star_U, hlim_u, hgrad0,
    hsplit ▸ ENNReal.add_lt_top.2 ⟨hhead_lt, hlen_tail⟩⟩

/-- **Bounded Real-Analytic Gradient-Flow Convergence**: on a finite-dimensional real inner
product space `E` (hence proper), any bounded trajectory of `u' = -gradient f (u t)` on
`Set.Ici t₀` whose tail closure stays in an open analyticity domain `U` converges with finite
length to a critical point `x_lim ∈ U`. -/
theorem tendsto_of_hasDerivWithinAt_neg_gradient_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {U : Set E} {u : ℝ → E} {t₀ : ℝ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hu : ∀ t ≥ t₀, HasDerivWithinAt u (-gradient f (u t)) (Set.Ici t₀) t)
    (hbdd : Bornology.IsBounded (u '' Set.Ici t₀))
    (hsub : closure (u '' Set.Ici t₀) ⊆ U) :
    ∃ x_lim ∈ U, Filter.Tendsto u Filter.atTop (𝓝 x_lim) ∧ gradient f x_lim = 0 ∧
      ∫⁻ t in Set.Ioi t₀, TauCeti.metricDerivative u t < ⊤ :=
  tendsto_of_hasDerivWithinAt_neg_gradient_of_isCompact_closure hU hf hu
    hbdd.isCompact_closure hsub

/-- **Global Real-Analytic Gradient-Flow Convergence**: if `f : E → ℝ` is globally real-analytic on
a finite-dimensional real inner product space `E`, every bounded trajectory of
`u' = -gradient f (u t)` on `Set.Ici t₀` has finite length on `Set.Ioi t₀` and converges as
`t → ∞` to a critical point `x_lim : E`. -/
theorem tendsto_of_hasDerivWithinAt_neg_gradient_univ_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {u : ℝ → E} {t₀ : ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ)
    (hu : ∀ t ≥ t₀, HasDerivWithinAt u (-gradient f (u t)) (Set.Ici t₀) t)
    (hbdd : Bornology.IsBounded (u '' Set.Ici t₀)) :
    ∃ x_lim : E, Filter.Tendsto u Filter.atTop (𝓝 x_lim) ∧ gradient f x_lim = 0 ∧
      ∫⁻ t in Set.Ioi t₀, TauCeti.metricDerivative u t < ⊤ := by
  obtain ⟨x_lim, _, hlim, hgrad, hlen⟩ :=
    tendsto_of_hasDerivWithinAt_neg_gradient_of_isBounded isOpen_univ hf hu hbdd
      (Set.subset_univ _)
  exact ⟨x_lim, hlim, hgrad, hlen⟩

end GradientFlowConvergence

/-! ### Active Convergence and Sharpness Witnesses -/

section Witnesses

private lemma sin_two_mul_arctan (y : ℝ) :
    Real.sin (2 * Real.arctan y) = 2 * y / (1 + y ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : √(1 + y ^ 2) * √(1 + y ^ 2) = 1 + y ^ 2 := Real.mul_self_sqrt (by positivity)
  calc 2 * (y / √(1 + y ^ 2)) * (1 / √(1 + y ^ 2))
      = 2 * y / (√(1 + y ^ 2) * √(1 + y ^ 2)) := by ring
    _ = 2 * y / (1 + y ^ 2) := by rw [hsq]

private lemma hasDerivAt_two_mul_arctan_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.arctan (Real.exp (-s)))
      (-Real.sin (2 * Real.arctan (Real.exp (-t)))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hcomp : HasDerivAt (fun s : ℝ ↦ 2 * Real.arctan (Real.exp (-s)))
      (2 * (1 / (1 + Real.exp (-t) ^ 2) * (-Real.exp (-t)))) t := hexp.arctan.const_mul 2
  refine hcomp.congr_deriv ?_
  rw [sin_two_mul_arctan]
  ring

/-- Active non-polynomial bounded real-analytic gradient-flow convergence witness on `ℝ`:
`f x = 1 - Real.cos x` is globally real-analytic on `ℝ`, `u t = 2 * Real.arctan (Real.exp (-t))`
solves `u' t = -gradient f (u t)` on `Set.Ici 0`, has bounded image on `Set.Ici 0`, converges to
the critical point `0` (`gradient f 0 = 0`), and has finite total metric length on `Set.Ioi 0`. -/
theorem analyticGradientFlow_cos_active_witness :
    let f : ℝ → ℝ := fun x ↦ 1 - Real.cos x
    let u : ℝ → ℝ := fun t ↦ 2 * Real.arctan (Real.exp (-t))
    AnalyticOnNhd ℝ f Set.univ ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t) ∧
      Bornology.IsBounded (u '' Set.Ici 0) ∧
      Filter.Tendsto u Filter.atTop (𝓝 0) ∧
      gradient f 0 = 0 ∧
      ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative u t < ⊤ := by
  intro f u
  have hf : AnalyticOnNhd ℝ f Set.univ := fun _ _ ↦ analyticAt_const.sub Real.analyticAt_cos
  have hgrad : ∀ x : ℝ, gradient f x = Real.sin x := fun x ↦ by
    have hd : HasDerivAt f (Real.sin x) x := by
      simpa [f] using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
    rw [gradient_eq_deriv', hd.deriv]
  have hu : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t := fun t _ ↦ by
    rw [hgrad]
    simpa [u] using (hasDerivAt_two_mul_arctan_exp_neg t).hasDerivWithinAt
  have hbdd : Bornology.IsBounded (u '' Set.Ici 0) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.pi, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    have hmem := Real.arctan_mem_Ioo (Real.exp (-t))
    change -(Real.pi) ≤ 2 * Real.arctan (Real.exp (-t)) ∧
      2 * Real.arctan (Real.exp (-t)) ≤ Real.pi
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim_u : Tendsto u atTop (𝓝 0) := by
    simpa [u, Real.arctan_zero] using
      ((Real.continuous_arctan.continuousAt.tendsto.comp hlim_exp).const_mul 2)
  obtain ⟨_, _, _, hlen⟩ :=
    tendsto_of_hasDerivWithinAt_neg_gradient_univ_of_isBounded hf hu hbdd
  refine ⟨hf, hu, hbdd, hlim_u, by rw [hgrad, Real.sin_zero], hlen⟩

/-- Active non-polynomial bounded real-analytic gradient-flow convergence witness on an arbitrary
nontrivial finite-dimensional real inner product space `E`: choosing a unit vector `v : E`,
`f x = 1 - Real.cos ⟪x, v⟫` and `u t = (2 * Real.arctan (Real.exp (-t))) • v` satisfy the
global analytic gradient-flow equation on `Set.Ici 0` with bounded image, convergence to `0`,
and finite total length. -/
theorem analyticGradientFlow_nontrivial_active_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] :
    ∃ (f : E → ℝ) (u : ℝ → E),
      AnalyticOnNhd ℝ f Set.univ ∧
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t) ∧
        Bornology.IsBounded (u '' Set.Ici 0) ∧
        Filter.Tendsto u Filter.atTop (𝓝 0) ∧
        gradient f 0 = 0 ∧
        ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative u t < ⊤ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  let f : E → ℝ := fun x ↦ 1 - Real.cos ⟪x, v⟫
  let u : ℝ → E := fun t ↦ (2 * Real.arctan (Real.exp (-t))) • v
  have hinner_an : AnalyticOnNhd ℝ (fun x : E ↦ ⟪x, v⟫) Set.univ := fun x _ ↦ by
    have heq : (fun y : E ↦ ⟪y, v⟫) = innerSL ℝ v := funext fun y ↦ real_inner_comm v y
    rw [heq]
    exact (innerSL ℝ v).analyticAt x
  have hf : AnalyticOnNhd ℝ f Set.univ := fun x hx ↦
    analyticAt_const.sub (Real.analyticAt_cos.comp (hinner_an x hx))
  have hgrad : ∀ x : E, gradient f x = Real.sin ⟪x, v⟫ • v := fun x ↦ by
    have hfd_inner : HasFDerivAt (fun y : E ↦ ⟪y, v⟫) (innerSL ℝ v) x := by
      have heq : (fun y : E ↦ ⟪y, v⟫) = innerSL ℝ v := funext fun y ↦ real_inner_comm v y
      rw [heq]
      exact (innerSL ℝ v).hasFDerivAt
    have hfd_cos :
        HasFDerivAt (fun y : E ↦ Real.cos ⟪y, v⟫) (-Real.sin ⟪x, v⟫ • innerSL ℝ v) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ⟪x, v⟫).comp_hasFDerivAt x hfd_inner
    have hfd_f : HasFDerivAt f (Real.sin ⟪x, v⟫ • innerSL ℝ v) x := by
      simpa [f] using hfd_cos.const_sub (1 : ℝ)
    have hdual : InnerProductSpace.toDual ℝ E (Real.sin ⟪x, v⟫ • v) =
        Real.sin ⟪x, v⟫ • innerSL ℝ v := by
      ext y
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ hfd_f)).gradient
  have hu : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t := fun t _ ↦ by
    have huv : ⟪u t, v⟫ = 2 * Real.arctan (Real.exp (-t)) := by
      dsimp [u]
      rw [real_inner_smul_left, hvv, mul_one]
    rw [hgrad, huv, ← neg_smul]
    simpa [u] using ((hasDerivAt_two_mul_arctan_exp_neg t).smul_const v).hasDerivWithinAt
  have hbdd : Bornology.IsBounded (u '' Set.Ici 0) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.pi, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
      abs_le]
    have hmem := Real.arctan_mem_Ioo (Real.exp (-t))
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim_scalar : Tendsto (fun t : ℝ ↦ 2 * Real.arctan (Real.exp (-t))) atTop (𝓝 0) := by
    simpa [Real.arctan_zero] using
      ((Real.continuous_arctan.continuousAt.tendsto.comp hlim_exp).const_mul 2)
  have hlim_u : Tendsto u atTop (𝓝 0) := by
    simpa only [zero_smul] using hlim_scalar.smul_const v
  obtain ⟨_, _, _, hlen⟩ := tendsto_of_hasDerivWithinAt_neg_gradient_univ_of_isBounded hf hu hbdd
  exact ⟨f, u, hf, hu, hbdd, hlim_u, by simp [hgrad], hlen⟩

/-- Sharpness witness showing that boundedness of the trajectory cannot be omitted even for a
globally real-analytic convex objective on `ℝ`: `f x = Real.exp (-x)` is `AnalyticOnNhd` on
`Set.univ`, and `u t = Real.log (t + 1)` solves `u' t = -gradient f (u t)` on `Set.Ici 0`, yet
`u` has no limit in `ℝ` as `t → ∞` (and has infinite metric length on `Set.Ioi 0`). -/
theorem analyticGradientFlow_exp_unbounded_witness :
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let u : ℝ → ℝ := fun t ↦ Real.log (t + 1)
    AnalyticOnNhd ℝ f Set.univ ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t) ∧
      (¬ ∃ x_lim : ℝ, Filter.Tendsto u Filter.atTop (𝓝 x_lim)) ∧
      ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative u t = ⊤ := by
  intro f u
  have hf : AnalyticOnNhd ℝ f Set.univ := fun _ _ ↦ analyticAt_rexp.comp analyticAt_id.neg
  have hgrad : ∀ x : ℝ, gradient f x = -Real.exp (-x) := fun x ↦ by
    have hd : HasDerivAt f (-Real.exp (-x)) x := by
      simpa [f, Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    rw [gradient_eq_deriv', hd.deriv]
  have hu_at : ∀ t ≥ (0 : ℝ), HasDerivAt u (-gradient f (u t)) t := fun t ht ↦ by
    have ht1 : 0 < t + 1 := by linarith
    have hd_log : HasDerivAt u ((t + 1)⁻¹) t := by
      simpa [u, Function.comp_def] using
        (Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id t).add_const 1)
    have hrhs : -gradient f (u t) = (t + 1)⁻¹ := by
      rw [hgrad, neg_neg, show u t = Real.log (t + 1) from rfl, Real.exp_neg, Real.exp_log ht1]
    rwa [hrhs]
  have hu : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t := fun t ht ↦
    (hu_at t ht).hasDerivWithinAt
  have hu_top : Tendsto u atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hnot_lim : ¬ ∃ x_lim : ℝ, Tendsto u atTop (𝓝 x_lim) := by
    rintro ⟨x_lim, hx_lim⟩
    exact not_tendsto_nhds_of_tendsto_atTop hu_top x_lim hx_lim
  have hlen_top : ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative u t = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨T, hT_pos, hT_log⟩ : ∃ T > (0 : ℝ), r < ENNReal.ofReal (Real.log (T + 1)) := by
      obtain ⟨t, ht_ge, ht_gt⟩ :=
        ((hu_top.eventually (eventually_gt_atTop r.toReal)).and
          (eventually_gt_atTop (0 : ℝ))).exists
      refine ⟨t, ht_gt, ?_⟩
      rw [← ENNReal.ofReal_toReal hr.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by linarith))).2 ht_ge
    have hlip : LipschitzOnWith 1 u (Set.Icc 0 T) := by
      refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ (hu t ht.1).mono Set.Icc_subset_Ici_self) fun t ht ↦ ?_
      have ht1 : 0 < t + 1 := by linarith [ht.1]
      rw [hgrad, neg_neg, show u t = Real.log (t + 1) from rfl, Real.exp_neg, Real.exp_log ht1,
        ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg (inv_nonneg.2 ht1.le)]
      exact inv_le_one_of_one_le₀ (by linarith [ht.1])
    have hAC := (uIcc_of_le hT_pos.le ▸ hlip).absolutelyContinuousOnInterval
    have hed : ENNReal.ofReal (Real.log (T + 1)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative u t := by
      calc ENNReal.ofReal (Real.log (T + 1))
          = edist (u 0) (u T) := by
            rw [edist_dist, Real.dist_eq, show u 0 = 0 by simp [u], zero_sub, abs_neg,
              abs_of_nonneg (Real.log_nonneg (by linarith))]
        _ ≤ ∫⁻ t in Ι 0 T, TauCeti.metricDerivative u t :=
            hAC.edist_le_lintegral_metricDerivative left_mem_uIcc right_mem_uIcc
        _ = ∫⁻ t in Set.Ioc 0 T, TauCeti.metricDerivative u t := by rw [uIoc_of_le hT_pos.le]
        _ ≤ ∫⁻ t in Set.Ioi 0, TauCeti.metricDerivative u t :=
            MeasureTheory.lintegral_mono_set Set.Ioc_subset_Ioi_self
    exact hT_log.le.trans hed
  exact ⟨hf, hu, hnot_lim, hlen_top⟩

/-- Sharpness witness showing that the tail-closure inclusion `closure (u '' Set.Ici t₀) ⊆ U`
cannot be weakened to `u '' Set.Ici t₀ ⊆ U`: for `U = Set.Ioi (0 : ℝ)`, `f x = x ^ 2 / 2`, and
`u t = Real.exp (-t)`, `f` is analytic on the open set `U`, `u` solves `u' = -gradient f (u t)` on
`Set.Ici 0`, `u '' Set.Ici 0 ⊆ U`, and `u '' Set.Ici 0` is bounded, yet `u` converges to
`0 ∉ U`, so there is no limit `x_lim ∈ U`. -/
theorem analyticGradientFlow_boundary_escape_witness :
    let U : Set ℝ := Set.Ioi 0
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let u : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsOpen U ∧
      AnalyticOnNhd ℝ f U ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t) ∧
      u '' Set.Ici 0 ⊆ U ∧
      Bornology.IsBounded (u '' Set.Ici 0) ∧
      ¬ ∃ x_lim ∈ U, Filter.Tendsto u Filter.atTop (𝓝 x_lim) := by
  intro U f u
  have hf : AnalyticOnNhd ℝ f U := fun _ _ ↦ (analyticAt_id.pow 2).mul analyticAt_const
  have hgrad : ∀ x : ℝ, gradient f x = x := fun x ↦ by
    have hd : HasDerivAt f x x := by
      have hd0 := ((hasDerivAt_pow 2 x).mul_const (2 : ℝ)⁻¹).congr_deriv (by norm_num; ring)
      simpa [f, div_eq_mul_inv] using hd0
    rw [gradient_eq_deriv', hd.deriv]
  have hu : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f (u t)) (Set.Ici 0) t := fun t _ ↦ by
    rw [hgrad]
    simpa [u, Function.comp_def] using
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt
  have himg : u '' Set.Ici 0 ⊆ U := by
    rintro _ ⟨t, _, rfl⟩
    exact Real.exp_pos (-t)
  have hbdd : Bornology.IsBounded (u '' Set.Ici 0) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ t from ht])
  have hlim0 : Tendsto u atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hno_lim : ¬ ∃ x_lim ∈ U, Tendsto u atTop (𝓝 x_lim) := by
    rintro ⟨x_lim, hx_lim, hlim⟩
    have h0 : x_lim = 0 := tendsto_nhds_unique hlim hlim0
    exact (h0 ▸ hx_lim).false
  exact ⟨isOpen_Ioi, hf, hu, himg, hbdd, hno_lim⟩

end Witnesses

end VariationalAnalysis

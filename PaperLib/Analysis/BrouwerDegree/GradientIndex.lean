/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.BrouwerDegree.CriticalGroup
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Amann's Isolated-Local-Minimum Gradient Degree Theorem and Riesz-Pairing Generalization

This module proves Amann's topological degree theorem (1982) for the gradient of a $C^2$ functional
at an isolated, possibly degenerate local minimum on a finite-dimensional real Hilbert space,
transports it to Riesz-gradient operators induced by symmetric positive-definite bilinear pairings
on arbitrary finite-dimensional real normed spaces, and establishes the planar degenerate quartic
benchmark on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

- `TauCeti.brouwerDegree_gradient_eq_one_of_contDiffOn_of_isLocalMin`,
  `TauCeti.brouwerDegree_gradient_eq_one_of_isLocalMin`,
  `TauCeti.brouwerDegree_gradient_ball_eq_one_of_unique_zero_isLocalMin`,
  `TauCeti.limUnder_brouwerDegree_gradient_ball_eq_one_of_unique_zero_isLocalMin`:
  Amann's theorem showing `brouwerDegree (gradient J) Ω 0 = 1` at an isolated local minimum `u₀` of
  a $C^2$ functional `J : H → ℝ` on a finite-dimensional real Hilbert space `H`, together with open
  ball and asymptotic limit specializations.
- `TauCeti.brouwerDegree_of_fderiv_eq_bilin_of_contDiffOn_of_isLocalMin`,
  `TauCeti.brouwerDegree_of_fderiv_eq_bilin_of_isLocalMin`,
  `TauCeti.brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin`,
  `TauCeti.tendsto_brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin`,
  `TauCeti.limUnder_brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin`:
  Riesz-gradient degree theorem `brouwerDegree G Ω 0 = 1` when `fderiv ℝ J u v = B (G u) v` for a
  symmetric positive-definite bilinear form `B` on a finite-dimensional real normed space `E`.
- `TauCeti.planarQuartic`, `TauCeti.planarQuartic_def`, `TauCeti.planarQuartic_apply`,
  `TauCeti.contDiff_planarQuartic`, `TauCeti.hasGradientAt_planarQuartic`,
  `TauCeti.gradient_planarQuartic`, `TauCeti.gradient_planarQuartic_eq_zero_iff`,
  `TauCeti.isLocalMin_planarQuartic_zero`, `TauCeti.hasFDerivAt_gradient_planarQuartic_zero`,
  `TauCeti.fderiv_gradient_planarQuartic_zero`, `TauCeti.det_fderiv_gradient_planarQuartic_zero`,
  `TauCeti.brouwerDegree_gradient_planarQuartic_ball`:
  degenerate planar quartic benchmark `J(x₀, x₁) = (x₀⁴ + x₁⁴) / 4` whose Hessian at `0` vanishes
  identically while `brouwerDegree (gradient planarQuartic) (Metric.ball 0 1) 0 = 1`.

## References

* Kaizhe Chen, Heng Zhang, *Existence results for Tzitzéica equation via topological degree
  method on graphs*, arXiv:2505.19704 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient NNReal

namespace TauCeti

/-! ### Radial ball retraction for globally Lipschitz vector-field truncation -/

section RadialRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radialRetractZero (r : ℝ) (z : E) : E :=
  min 1 (r / ‖z‖) • z

private lemma radialRetractZero_of_norm_le {r : ℝ} {z : E} (hz : ‖z‖ ≤ r) :
    radialRetractZero r z = z := by
  by_cases hz0 : z = 0
  · simp [radialRetractZero, hz0]
  · simp [radialRetractZero, min_eq_left ((one_le_div (norm_pos_iff.2 hz0)).2 hz)]

private lemma radialRetractZero_of_le_norm {r : ℝ} {z : E} (hz : r ≤ ‖z‖) :
    radialRetractZero r z = (r / ‖z‖) • z := by
  by_cases hz0 : ‖z‖ = 0
  · simp [radialRetractZero, norm_eq_zero.1 hz0]
  · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    simp [radialRetractZero, min_eq_right ((div_le_one hpos).2 hz)]

private lemma norm_radialRetractZero_sub_le {r : ℝ} (hr : 0 < r) (x y : E) :
    ‖radialRetractZero r x - radialRetractZero r y‖ ≤ 2 * ‖x - y‖ := by
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact this y x (le_of_not_ge hxy)
  by_cases hy : ‖y‖ ≤ r
  · rw [radialRetractZero_of_norm_le (hxy.trans hy), radialRetractZero_of_norm_le hy]
    linarith [norm_nonneg (x - y)]
  · push Not at hy
    have hy_pos : 0 < ‖y‖ := hr.trans hy
    rw [radialRetractZero_of_le_norm hy.le]
    by_cases hx : ‖x‖ ≤ r
    · rw [radialRetractZero_of_norm_le hx]
      have hdecomp : x - (r / ‖y‖) • y = (x - y) + (1 - r / ‖y‖) • y := by module
      have hcoef : 0 ≤ 1 - r / ‖y‖ := sub_nonneg.2 ((div_le_one hy_pos).2 hy.le)
      have hrem : ‖(1 - r / ‖y‖) • y‖ = ‖y‖ - r := by
        rw [norm_smul, Real.norm_of_nonneg hcoef]
        have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
        field_simp
      have h1 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by simpa [norm_sub_rev] using norm_sub_norm_le y x
      calc
        ‖x - (r / ‖y‖) • y‖ ≤ ‖x - y‖ + ‖(1 - r / ‖y‖) • y‖ := hdecomp ▸ norm_add_le _ _
        _ = ‖x - y‖ + (‖y‖ - r) := by rw [hrem]
        _ ≤ 2 * ‖x - y‖ := by linarith
    · push Not at hx
      have hx_pos : 0 < ‖x‖ := hr.trans hx
      rw [radialRetractZero_of_le_norm hx.le]
      have hdecomp :
          (r / ‖x‖) • x - (r / ‖y‖) • y = (r / ‖x‖) • (x - y) + (r / ‖x‖ - r / ‖y‖) • y := by
        module
      have hrx_nonneg : 0 ≤ r / ‖x‖ := div_nonneg hr.le hx_pos.le
      have hrx_le : r / ‖x‖ ≤ 1 := (div_le_one hx_pos).2 hx.le
      have hdiff_nonneg : 0 ≤ r / ‖x‖ - r / ‖y‖ :=
        sub_nonneg.2 (div_le_div_of_nonneg_left hr.le hx_pos hxy)
      have hterm1 : ‖(r / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hrx_nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) hrx_le
      have hterm2 : ‖(r / ‖x‖ - r / ‖y‖) • y‖ ≤ ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hdiff_nonneg]
        have hmul : (r / ‖x‖ - r / ‖y‖) * ‖y‖ = (r / ‖x‖) * (‖y‖ - ‖x‖) := by
          have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
          have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
          field_simp
        rw [hmul]
        have hsub_le : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by simpa [norm_sub_rev] using norm_sub_norm_le y x
        calc
          (r / ‖x‖) * (‖y‖ - ‖x‖) ≤ 1 * (‖y‖ - ‖x‖) :=
            mul_le_mul_of_nonneg_right hrx_le (sub_nonneg.2 hxy)
          _ ≤ ‖x - y‖ := by linarith
      calc
        ‖(r / ‖x‖) • x - (r / ‖y‖) • y‖
            ≤ ‖(r / ‖x‖) • (x - y)‖ + ‖(r / ‖x‖ - r / ‖y‖) • y‖ := hdecomp ▸ norm_add_le _ _
        _ ≤ 2 * ‖x - y‖ := by linarith

private def radialRetract (u₀ : E) (r : ℝ) (u : E) : E :=
  u₀ + radialRetractZero r (u - u₀)

private lemma radialRetract_eq_self {u₀ : E} {r : ℝ} {u : E} (hu : u ∈ closedBall u₀ r) :
    radialRetract u₀ r u = u := by
  rw [radialRetract, radialRetractZero_of_norm_le (mem_closedBall_iff_norm.1 hu), add_sub_cancel]

private lemma radialRetract_mem_closedBall {u₀ : E} {r : ℝ} (hr : 0 < r) (u : E) :
    radialRetract u₀ r u ∈ closedBall u₀ r := by
  rw [mem_closedBall_iff_norm, radialRetract, add_sub_cancel_left, radialRetractZero, norm_smul]
  have hnonneg : 0 ≤ min 1 (r / ‖u - u₀‖) := le_min zero_le_one (div_nonneg hr.le (norm_nonneg _))
  rw [Real.norm_of_nonneg hnonneg]
  by_cases hu : ‖u - u₀‖ = 0
  · simp [hu, hr.le]
  · have hpos : 0 < ‖u - u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq (div_mul_cancel₀ r hu)

private lemma lipschitzWith_radialRetract (u₀ : E) {r : ℝ} (hr : 0 < r) :
    LipschitzWith 2 (radialRetract u₀ r) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [NNReal.coe_ofNat, dist_eq_norm, radialRetract]
  have h1 : (u₀ + radialRetractZero r (u - u₀)) - (u₀ + radialRetractZero r (v - u₀)) =
      radialRetractZero r (u - u₀) - radialRetractZero r (v - u₀) := by abel
  have h2 : (u - u₀) - (v - u₀) = u - v := by abel
  rw [h1, ← h2]
  exact norm_radialRetractZero_sub_le hr (u - u₀) (v - u₀)

end RadialRetraction

/-! ### Amann's isolated-local-minimum degree theorem on Hilbert spaces -/

section AmannHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Positive invariance and strict Lyapunov descent of a truncated negative-gradient flow on a
sublevel neighborhood `W = {u ∈ ball u₀ r₁ | J u < c}` separated from `sphere u₀ r₁` by `c < μ`. -/
private lemma flowOfLipschitz_trapping_on_sublevel
    {J : H → ℝ} {V : H → H} {L : ℝ≥0} (hV_lip : LipschitzWith L V)
    {u₀ : H} {r₁ c μ : ℝ} (hc_lt : c < μ)
    (hsph_min : ∀ u ∈ sphere u₀ r₁, μ ≤ J u)
    (hJ_diff : ∀ u ∈ closedBall u₀ r₁, DifferentiableAt ℝ J u)
    (hV_eq : ∀ u ∈ closedBall u₀ r₁, V u = -gradient J u)
    (hVu₀ : V u₀ = 0)
    (hgrad_ne : ∀ u ∈ closedBall u₀ r₁, u ≠ u₀ → gradient J u ≠ 0)
    {W : Set H} (hW_def : W = {u ∈ ball u₀ r₁ | J u < c}) (hu₀W : u₀ ∈ W)
    (hclW_ball : closure W ⊆ ball u₀ r₁) (hclW_le : ∀ u ∈ closure W, J u ≤ c) :
    let φ := flowOfLipschitz V hV_lip
    (∀ u ∈ closure W, ∀ t ≥ (0 : ℝ), φ t u ∈ ball u₀ r₁) ∧
      (∀ u ∈ closure W,
        IsIntegralCurveOn (fun τ ↦ φ τ u) (fun _ w ↦ -gradient J w) (Ici 0)) ∧
      (∀ u ∈ closure W, ∀ t > (0 : ℝ), φ t u ∈ W) := by
  let φ := flowOfLipschitz V hV_lip
  have hφ_ball : ∀ u ∈ closure W, ∀ t ≥ (0 : ℝ), φ t u ∈ ball u₀ r₁ := by
    intro u hu t ht
    by_contra hnot
    rw [mem_ball, not_lt] at hnot
    let S : Set ℝ := {s ∈ Icc 0 t | r₁ ≤ dist (φ s u) u₀}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const
        ((φ.continuous continuous_id continuous_const).dist continuous_const))
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun h0 ↦
      (mem_ball.1 (hclW_ball hu)).not_ge (by simpa [← h0, φ] using hs₀_mem.2)
    have hs₀_lt_before : ∀ τ ∈ Ico 0 s₀, dist (φ τ u) u₀ < r₁ := fun τ hτ ↦ by
      by_contra hge
      exact hτ.2.not_ge (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩
        ⟨⟨hτ.1, hτ.2.le.trans hs₀_mem.1.2⟩, le_of_not_gt hge⟩)
    have hs₀_le : dist (φ s₀ u) u₀ ≤ r₁ := by
      by_contra! hgt
      have hcont : ContinuousAt (fun τ ↦ dist (φ τ u) u₀) s₀ :=
        ((φ.continuous continuous_id continuous_const).dist continuous_const).continuousAt
      obtain ⟨δ, hδ, hδ_gt⟩ := Metric.eventually_nhds_iff.1 (hcont (Ioi_mem_nhds hgt))
      let τ : ℝ := max (s₀ / 2) (s₀ - δ / 2)
      have hτ_Ico : τ ∈ Ico 0 s₀ := ⟨by positivity, max_lt (half_lt_self hs₀_pos) (by linarith)⟩
      have hτ_dist : dist τ s₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hτ_Ico.2)]
        linarith [le_max_right (s₀ / 2) (s₀ - δ / 2)]
      exact (hs₀_lt_before τ hτ_Ico).not_gt (hδ_gt hτ_dist)
    have hτ_cb : ∀ τ ∈ Icc 0 s₀, φ τ u ∈ closedBall u₀ r₁ := fun τ hτ ↦ mem_closedBall.2 <| by
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact hs₀_le
      · exact (hs₀_lt_before τ ⟨hτ.1, hlt⟩).le
    have hcurve_s₀ : IsIntegralCurveOn (fun τ ↦ φ τ u) (fun _ w ↦ -gradient J w) (Icc 0 s₀) := by
      intro τ hτ
      beta_reduce
      rw [← hV_eq (φ τ u) (hτ_cb τ hτ)]
      exact (hasDerivAt_flowOfLipschitz hV_lip u τ).hasDerivWithinAt
    have hanti_s₀ : AntitoneOn (J ∘ fun τ ↦ φ τ u) (Icc 0 s₀) :=
      hcurve_s₀.antitoneOn_comp_neg_gradient (convex_Icc 0 s₀) fun τ hτ ↦
        hJ_diff (φ τ u) (hτ_cb τ hτ)
    have hJ_s₀_le : J (φ s₀ u) ≤ J u := by
      simpa [φ] using hanti_s₀ ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩ hs₀_pos.le
    have hμ_le : μ ≤ J (φ s₀ u) := hsph_min _ (mem_sphere.2 (le_antisymm hs₀_le hs₀_mem.2))
    linarith [hclW_le u hu]
  have hφ_curve : ∀ u ∈ closure W,
      IsIntegralCurveOn (fun τ ↦ φ τ u) (fun _ w ↦ -gradient J w) (Ici 0) := by
    intro u hu τ hτ
    beta_reduce
    rw [← hV_eq (φ τ u) (ball_subset_closedBall (hφ_ball u hu τ hτ))]
    exact (hasDerivAt_flowOfLipschitz hV_lip u τ).hasDerivWithinAt
  refine ⟨hφ_ball, hφ_curve, fun u hu t ht ↦ ?_⟩
  by_cases hu0 : u = u₀
  · subst hu0
    rwa [(forall_flowOfLipschitz_eq_self_iff hV_lip u).2 hVu₀ t]
  · have hcrit_ne : ∀ τ ∈ Ici (0 : ℝ), gradient J (φ τ u) ≠ 0 := fun τ hτ hg0 ↦ by
      have hV0 : V (φ τ u) = 0 := by
        rw [hV_eq (φ τ u) (ball_subset_closedBall (hφ_ball u hu τ hτ)), hg0, neg_zero]
      have hVu : V u = 0 := (forall_flowOfLipschitz_eq_self_iff hV_lip u).1
        (flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero hV_lip hV0)
      rw [hV_eq u (ball_subset_closedBall (hclW_ball hu)), neg_eq_zero] at hVu
      exact hgrad_ne u (ball_subset_closedBall (hclW_ball hu)) hu0 hVu
    have hstrict : StrictAntiOn (J ∘ fun τ ↦ φ τ u) (Ici 0) :=
      (hφ_curve u hu).strictAntiOn_comp_neg_gradient (convex_Ici 0)
        (fun τ hτ ↦ hJ_diff (φ τ u) (ball_subset_closedBall (hφ_ball u hu τ hτ)))
        (fun τ hτ ↦ hcrit_ne τ (interior_subset hτ))
    have hlt : J (φ t u) < J u := by simpa [φ] using hstrict (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht
    rw [hW_def]
    exact ⟨hφ_ball u hu t ht.le, hlt.trans_le (hclW_le u hu)⟩

/-- Difference-quotient integral homotopy equating `brouwerDegree (fun u ↦ -V u) W 0` with
`brouwerDegree (fun u ↦ u - φ T u) W 0` when `φ` maps `frontier W` into `W` for positive times. -/
private lemma brouwerDegree_neg_eq_brouwerDegree_sub_flowOfLipschitz
    {V : H → H} {L : ℝ≥0} (hV_lip : LipschitzWith L V)
    {W : Set H} (hWo : IsOpen W) (hWb : Bornology.IsBounded W)
    {T : ℝ} (hT_pos : 0 < T)
    (hV_ne : ∀ u ∈ frontier W, V u ≠ 0)
    (hφ_fr : ∀ u ∈ frontier W, ∀ t > (0 : ℝ), flowOfLipschitz V hV_lip t u ∈ W) :
    brouwerDegree (fun u ↦ -V u) W 0 =
      brouwerDegree (fun u ↦ u - flowOfLipschitz V hV_lip T u) W 0 := by
  let φ := flowOfLipschitz V hV_lip
  let H_hom : ℝ × H → H := fun su ↦ ∫ θ in (0 : ℝ)..1, -V (φ (su.1 * T * θ) su.2)
  have hH_cont : Continuous H_hom := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact hV_lip.continuous.neg.comp
      (φ.continuous
        (((continuous_fst.comp continuous_fst).mul continuous_const).mul continuous_snd)
        (continuous_snd.comp continuous_fst))
  have hH_ftc : ∀ (s : ℝ) (u : H), (s * T) • H_hom (s, u) = u - φ (s * T) u := by
    intro s u
    dsimp [H_hom]
    rw [← intervalIntegral.integral_smul]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun θ ↦ u - φ (s * T * θ) u) ((s * T) • (-V (φ (s * T * θ) u))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun θ : ℝ ↦ s * T * θ) (s * T) θ := by
        simpa using (hasDerivAt_id θ).const_mul (s * T)
      have horb : HasDerivAt (fun θ ↦ φ (s * T * θ) u) ((s * T) • V (φ (s * T * θ) u)) θ :=
        (hasDerivAt_flowOfLipschitz hV_lip u (s * T * θ)).scomp θ hlin
      have hsub := (hasDerivAt_const θ u).sub horb
      rwa [zero_sub, ← smul_neg] at hsub
    have hint : IntervalIntegrable (fun θ ↦ (s * T) • (-V (φ (s * T * θ) u))) volume 0 1 :=
      (continuous_const.smul
        (hV_lip.continuous.neg.comp
          (φ.continuous (continuous_const.mul continuous_id) continuous_const))).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [φ]
  have hH_zero : ∀ u, -V u = H_hom (0, u) := fun u ↦ by
    simp [H_hom, φ]
  have hH_one : ∀ u, H_hom (1, u) = T⁻¹ • (u - φ T u) := fun u ↦ by
    have h1 := hH_ftc 1 u
    rw [one_mul] at h1
    rw [← h1, inv_smul_smul₀ hT_pos.ne']
  have hH_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier W, H_hom (s, u) ≠ 0 := by
    intro s hs u hu h0
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hV_ne u hu (neg_eq_zero.1 ((hH_zero u).trans h0))
    · have h1 := hH_ftc s u
      rw [h0, smul_zero] at h1
      have hfix : φ (s * T) u = u := (sub_eq_zero.1 h1.symm).symm
      exact (hWo.frontier_eq ▸ hu).2 (hfix ▸ hφ_fr u hu (s * T) (mul_pos hs_pos hT_pos))
  have hφT_cont : Continuous (φ T) := φ.continuous continuous_const continuous_id
  rw [brouwerDegree_congr_on (fun u _ ↦ hH_zero u),
    brouwerDegree_eq_of_homotopyOn hWo hWb hH_cont.continuousOn hH_ne,
    brouwerDegree_congr_on (g := fun u ↦ T⁻¹ • (u - φ T u)) fun u _ ↦ hH_one u]
  refine brouwerDegree_eq_of_segment_ne hWo hWb
    (continuous_const.smul (continuous_id.sub hφT_cont)).continuousOn
    (continuous_id.sub hφT_cont).continuousOn fun t ht u hu heq ↦ ?_
  have hcomb : (1 - t) • (T⁻¹ • (u - φ T u)) + t • (u - φ T u) =
      ((1 - t) * T⁻¹ + t) • (u - φ T u) := by module
  rw [hcomb, smul_eq_zero] at heq
  rcases heq with hcoef | hsub0
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · norm_num at hcoef
    · linarith [ht.1, mul_pos (sub_pos.2 hlt) (inv_pos.2 hT_pos)]
  · exact (hWo.frontier_eq ▸ hu).2 ((sub_eq_zero.1 hsub0) ▸ hφ_fr u hu T hT_pos)

/-- Energy-drop trapping time: given positive invariance of `closure W` under the negative-gradient
flow `φ`, there exists `T > 0` mapping `closure W` into `ball u₀ ρ`. -/
private lemma exists_time_flowOfLipschitz_mem_ball
    {J : H → ℝ} {V : H → H} {L : ℝ≥0} (hV_lip : LipschitzWith L V)
    {u₀ : H} {r₁ ρ c : ℝ} (hρ : 0 < ρ) (hc_gt : J u₀ < c)
    (hJ_cont : ContinuousOn J (closedBall u₀ r₁))
    (hgrad_cont : ContinuousOn (gradient J) (closedBall u₀ r₁))
    (hJ_diff : ∀ u ∈ closedBall u₀ r₁, DifferentiableAt ℝ J u)
    (hstrict : ∀ u ∈ closedBall u₀ r₁, u ≠ u₀ → J u₀ < J u)
    (hge : ∀ u ∈ closedBall u₀ r₁, J u₀ ≤ J u)
    (hgrad_ne : ∀ u ∈ closedBall u₀ r₁, u ≠ u₀ → gradient J u ≠ 0)
    {W : Set H} (hclW_cb : closure W ⊆ closedBall u₀ r₁) (hclW_le : ∀ u ∈ closure W, J u ≤ c)
    (hφ_ball : ∀ u ∈ closure W, ∀ t ≥ (0 : ℝ), flowOfLipschitz V hV_lip t u ∈ ball u₀ r₁)
    (hφ_clW : ∀ u ∈ closure W, ∀ t ≥ (0 : ℝ), flowOfLipschitz V hV_lip t u ∈ closure W)
    (hφ_curve : ∀ u ∈ closure W,
      IsIntegralCurveOn (fun τ ↦ flowOfLipschitz V hV_lip τ u)
        (fun _ w ↦ -gradient J w) (Ici 0)) :
    ∃ T > (0 : ℝ), ∀ u ∈ closure W, flowOfLipschitz V hV_lip T u ∈ ball u₀ ρ := by
  let φ := flowOfLipschitz V hV_lip
  have hclW_compact : IsCompact (closure W) :=
    (isCompact_closedBall u₀ r₁).of_isClosed_subset isClosed_closure hclW_cb
  let C_ann : Set H := closure W \ ball u₀ ρ
  have hδ_exists : ∃ δ > (0 : ℝ), ∀ y ∈ closure W, J y < J u₀ + δ → y ∈ ball u₀ ρ := by
    by_cases hne : C_ann.Nonempty
    · have hcomp : IsCompact C_ann := hclW_compact.of_isClosed_subset
        (isClosed_closure.sdiff isOpen_ball) Set.sdiff_subset
      obtain ⟨y₀, hy₀, hy₀_min⟩ := hcomp.exists_isMinOn hne
        (hJ_cont.mono (Set.sdiff_subset.trans hclW_cb))
      have hy₀_gt : J u₀ < J y₀ := hstrict y₀ (hclW_cb hy₀.1) fun h ↦ hy₀.2 (h ▸ mem_ball_self hρ)
      refine ⟨J y₀ - J u₀, sub_pos.2 hy₀_gt, fun y hy hlt ↦ ?_⟩
      by_contra hy_not
      have hmin_y : J y₀ ≤ J y := hy₀_min ⟨hy, hy_not⟩
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun y hy _ ↦ by_contra fun hn ↦ Set.notMem_empty y (hne ▸ ⟨hy, hn⟩)⟩
  obtain ⟨δ, hδ, hδ_ball⟩ := hδ_exists
  let K_super : Set H := closure W ∩ J ⁻¹' Ici (J u₀ + δ / 2)
  have hα_exists : ∃ α > (0 : ℝ), ∀ y ∈ K_super, α ≤ ‖gradient J y‖ := by
    by_cases hne : K_super.Nonempty
    · have hclosed : IsClosed K_super :=
        (hJ_cont.mono hclW_cb).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
      obtain ⟨y₁, hy₁, hy₁_min⟩ :=
        (hclW_compact.of_isClosed_subset hclosed inter_subset_left).exists_isMinOn hne
          (hgrad_cont.mono (inter_subset_left.trans hclW_cb)).norm
      have hy₁_ne : y₁ ≠ u₀ := fun h ↦ by linarith [show J u₀ + δ / 2 ≤ J u₀ from h ▸ hy₁.2]
      exact ⟨‖gradient J y₁‖, norm_pos_iff.2 (hgrad_ne y₁ (hclW_cb hy₁.1) hy₁_ne),
        fun _ hy ↦ hy₁_min hy⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun y hy ↦ False.elim (Set.notMem_empty y (hne ▸ hy))⟩
  obtain ⟨α, hα, hα_le⟩ := hα_exists
  let T : ℝ := (c - J u₀) / α ^ 2 + 1
  have hT_pos : 0 < T := add_pos_of_pos_of_nonneg
    (div_pos (sub_pos.2 hc_gt) (sq_pos_of_pos hα)) zero_le_one
  refine ⟨T, hT_pos, fun u hu ↦ hδ_ball (φ T u) (hφ_clW u hu T hT_pos.le) ?_⟩
  suffices hlt : J (φ T u) < J u₀ + δ / 2 by linarith
  by_contra! hge_T
  have hanti : AntitoneOn (J ∘ fun τ ↦ φ τ u) (Ici 0) :=
    (hφ_curve u hu).antitoneOn_comp_neg_gradient (convex_Ici 0) fun τ hτ ↦
      hJ_diff (φ τ u) (ball_subset_closedBall (hφ_ball u hu τ hτ))
  have hsq_ge : ∀ t ∈ Icc 0 T, α ^ 2 ≤ ‖gradient J (φ t u)‖ ^ 2 := fun t ht ↦
    pow_le_pow_left₀ hα.le
      (hα_le (φ t u) ⟨hφ_clW u hu t ht.1, hge_T.trans (hanti ht.1 hT_pos.le ht.2)⟩) 2
  have h_uIcc : uIcc 0 T = Icc 0 T := uIcc_of_le hT_pos.le
  have hdiff_on : ∀ t ∈ uIcc 0 T, DifferentiableAt ℝ J (φ t u) := by
    rw [h_uIcc]
    exact fun t ht ↦ hJ_diff (φ t u) (ball_subset_closedBall (hφ_ball u hu t ht.1))
  have hint := ((hφ_curve u hu).mono
    (h_uIcc ▸ Icc_subset_Ici_self)).intervalIntegrable_norm_gradient_sq 0 T hdiff_on
  have henergy := (hφ_curve u hu).integral_norm_gradient_sq_eq_sub
    (h_uIcc ▸ Icc_subset_Ici_self) hdiff_on
  have hint_ge : T * α ^ 2 ≤ ∫ t in (0 : ℝ)..T, ‖gradient J (φ t u)‖ ^ 2 := by
    have hm := intervalIntegral.integral_mono_on hT_pos.le intervalIntegrable_const hint hsq_ge
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have hJ0 : J (φ 0 u) = J u := by simp [φ]
  have hJT_ge := hge (φ T u) (ball_subset_closedBall (hφ_ball u hu T hT_pos.le))
  have hT_mul : T * α ^ 2 = c - J u₀ + α ^ 2 := by
    dsimp [T]
    have hα_ne : α ^ 2 ≠ 0 := (sq_pos_of_pos hα).ne'
    field_simp
  linarith [hclW_le u hu, sq_pos_of_pos hα]

/-- **Amann's gradient degree theorem (local $C^2$ form)**: if `J : H → ℝ` is $C^2$ on an open
neighborhood `U` of `closure Ω` for a bounded open set `Ω` in a finite-dimensional real Hilbert
space `H`, and `u₀ ∈ Ω` is a local minimum of `J` that is the unique zero of `gradient J` in
`closure Ω`, then `brouwerDegree (gradient J) Ω 0 = 1`. -/
theorem brouwerDegree_gradient_eq_one_of_contDiffOn_of_isLocalMin
    {J : H → ℝ} {U Ω : Set H} {u₀ : H}
    (hUo : IsOpen U) (hU : closure Ω ⊆ U) (hJ : ContDiffOn ℝ 2 J U)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu₀ : u₀ ∈ Ω)
    (hmin : IsLocalMin J u₀) (huniq : ∀ u ∈ closure Ω, gradient J u = 0 → u = u₀) :
    brouwerDegree (gradient J) Ω 0 = 1 := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [brouwerDegree_congr_on (g := id) fun x _ ↦ Subsingleton.elim _ _]
    exact brouwerDegree_id_of_mem hΩo (Subsingleton.elim (0 : H) u₀ ▸ hu₀)
  have hJ_at : ∀ u ∈ U, ContDiffAt ℝ 2 J u := fun u hu ↦ hJ.contDiffAt (hUo.mem_nhds hu)
  have hJ_diff : ∀ u ∈ U, DifferentiableAt ℝ J u :=
    fun u hu ↦ (hJ_at u hu).differentiableAt (by norm_num)
  have hgrad_at : ∀ u ∈ U, ContDiffAt ℝ 1 (gradient J) u :=
    fun u hu ↦ (hJ_at u hu).gradient_right (m := 1) le_rfl
  have hJ_cont : ContinuousOn J U := fun u hu ↦ (hJ_diff u hu).continuousAt.continuousWithinAt
  have hgrad_cont : ContinuousOn (gradient J) U :=
    fun u hu ↦ (hgrad_at u hu).continuousAt.continuousWithinAt
  have hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hΩo.mem_nhds hu₀] with u huΩ hne hf0
    exact hne (huniq u (subset_closure huΩ) (gradient_eq_zero_iff.2 hf0))
  obtain ⟨V₀, hV₀o, hu₀V₀, hV₀_strict⟩ :=
    exists_isOpen_strict_min_of_isLocalMin_of_isolated hmin hiso
  obtain ⟨r_raw, hr_raw, hball_raw⟩ := Metric.isOpen_iff.1 (hV₀o.inter hΩo) u₀ ⟨hu₀V₀, hu₀⟩
  let r₀ : ℝ := r_raw / 2
  have hr₀ : 0 < r₀ := half_pos hr_raw
  have hcb_r₀_sub : closedBall u₀ r₀ ⊆ V₀ ∩ Ω :=
    (closedBall_subset_ball (half_lt_self hr_raw)).trans hball_raw
  have hcb_r₀_Ω : closedBall u₀ r₀ ⊆ Ω := fun u hu ↦ (hcb_r₀_sub hu).2
  have hcb_r₀_U : closedBall u₀ r₀ ⊆ U := fun u hu ↦ hU (subset_closure (hcb_r₀_Ω hu))
  have hcb_strict : ∀ u ∈ closedBall u₀ r₀, u ≠ u₀ → J u₀ < J u :=
    fun u hu hne ↦ hV₀_strict u (hcb_r₀_sub hu).1 hne
  have hcb_grad_ne : ∀ u ∈ closedBall u₀ r₀, u ≠ u₀ → gradient J u ≠ 0 :=
    fun u hu hne hg0 ↦ hne (huniq u (subset_closure (hcb_r₀_Ω hu)) hg0)
  have hcb_ge : ∀ u ∈ closedBall u₀ r₀, J u₀ ≤ J u := fun u hu ↦ by
    by_cases h : u = u₀ <;> [rw [h]; exact (hcb_strict u hu h).le]
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hcb_r₁_r₀ : closedBall u₀ r₁ ⊆ closedBall u₀ r₀ :=
    closedBall_subset_closedBall (half_lt_self hr₀).le
  obtain ⟨u_sph, hu_sph, hu_sph_min⟩ :=
    (isCompact_sphere u₀ r₁).exists_isMinOn (NormedSpace.sphere_nonempty.2 hr₁.le)
      (hJ_cont.mono (sphere_subset_closedBall.trans (hcb_r₁_r₀.trans hcb_r₀_U)))
  let μ : ℝ := J u_sph
  have hu_sph_ne : u_sph ≠ u₀ := fun h ↦ hr₁.ne (by simpa [h] using mem_sphere.1 hu_sph)
  have hμ_gt : J u₀ < μ := hcb_strict u_sph (hcb_r₁_r₀ (sphere_subset_closedBall hu_sph)) hu_sph_ne
  let c : ℝ := (J u₀ + μ) / 2
  have hc_gt : J u₀ < c := by dsimp [c]; linarith
  have hc_lt : c < μ := by dsimp [c]; linarith
  let W : Set H := ball u₀ r₁ ∩ J ⁻¹' Iio c
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (isOpen_ball.mem_nhds hu.1)
      ((hJ_diff u (hcb_r₀_U (hcb_r₁_r₀ (ball_subset_closedBall hu.1)))).continuousAt
        |>.preimage_mem_nhds (Iio_mem_nhds hu.2))
  have hWb : Bornology.IsBounded W := isBounded_ball.subset inter_subset_left
  have hu₀W : u₀ ∈ W := ⟨mem_ball_self hr₁, hc_gt⟩
  have hclW_cb : closure W ⊆ closedBall u₀ r₁ :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have hclW_le : ∀ u ∈ closure W, J u ≤ c := by
    intro u hu
    let S_cl : Set H := closedBall u₀ r₁ ∩ J ⁻¹' Iic c
    have hclosed : IsClosed S_cl :=
      (hJ_cont.mono (hcb_r₁_r₀.trans hcb_r₀_U)).preimage_isClosed_of_isClosed
        isClosed_closedBall isClosed_Iic
    have hsub : closure W ⊆ S_cl :=
      closure_minimal (fun _ hw ↦ ⟨ball_subset_closedBall hw.1, hw.2.le⟩) hclosed
    exact (hsub hu).2
  have hclW_ball : closure W ⊆ ball u₀ r₁ := by
    intro u hu
    refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 (hclW_cb hu)) fun heq ↦ ?_)
    have hμ_le : μ ≤ J u := hu_sph_min (mem_sphere.2 heq)
    linarith [hclW_le u hu]
  rw [← brouwerDegree_subset_of_zeros_subset hWo hΩo
    (inter_subset_left.trans ((ball_subset_closedBall.trans hcb_r₁_r₀).trans hcb_r₀_Ω))
    hΩb (hgrad_cont.mono hU) fun u hucl hg0 ↦ huniq u hucl hg0 ▸ hu₀W]
  have hfderiv_cont : ContinuousOn (fun u ↦ ‖fderiv ℝ (gradient J) u‖) (closedBall u₀ r₀) :=
    fun u hu ↦
      ((hgrad_at u (hcb_r₀_U hu)).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall u₀ r₀).exists_bound_of_continuousOn hfderiv_cont
  let K_nn : ℝ≥0 := Real.toNNReal K
  have hgrad_lipOn : LipschitzOnWith K_nn (gradient J) (closedBall u₀ r₀) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun u hu ↦ (hgrad_at u (hcb_r₀_U hu)).differentiableAt one_ne_zero) (fun u hu ↦ ?_)
      (convex_closedBall u₀ r₀)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact le_max_of_le_left ((le_abs_self _).trans (hK u hu))
  let V : H → H := fun u ↦ -gradient J (radialRetract u₀ r₀ u)
  have hV_lip : LipschitzWith (K_nn * 2) V := fun x y ↦ by
    rw [ENNReal.coe_mul, mul_assoc]
    refine (hgrad_lipOn.neg (radialRetract_mem_closedBall hr₀ x)
      (radialRetract_mem_closedBall hr₀ y)).trans ?_
    gcongr
    exact lipschitzWith_radialRetract u₀ hr₀ x y
  have hV_eq : ∀ u ∈ closedBall u₀ r₀, V u = -gradient J u :=
    fun u hu ↦ by simp [V, radialRetract_eq_self hu]
  have hVu₀ : V u₀ = 0 := by
    rw [hV_eq u₀ (mem_closedBall_self hr₀.le), neg_eq_zero]
    exact gradient_eq_zero_iff.2 hmin.fderiv_eq_zero
  let φ := flowOfLipschitz V hV_lip
  obtain ⟨hφ_ball, hφ_curve, hφ_mem_W⟩ := flowOfLipschitz_trapping_on_sublevel hV_lip hc_lt
    (fun _ hu ↦ hu_sph_min hu)
    (fun u hu ↦ hJ_diff u (hcb_r₀_U (hcb_r₁_r₀ hu)))
    (fun u hu ↦ hV_eq u (hcb_r₁_r₀ hu)) hVu₀
    (fun u hu ↦ hcb_grad_ne u (hcb_r₁_r₀ hu)) rfl hu₀W hclW_ball hclW_le
  have hφ_mem_clW : ∀ u ∈ closure W, ∀ t ≥ (0 : ℝ), φ t u ∈ closure W := fun u hu t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simpa [φ] using hu
    · exact subset_closure (hφ_mem_W u hu t hpos)
  obtain ⟨ρ_raw, hρ_raw, hball_ρ_raw⟩ := Metric.isOpen_iff.1 hWo u₀ hu₀W
  let ρ : ℝ := ρ_raw / 2
  have hρ : 0 < ρ := half_pos hρ_raw
  have hcb_ρ_W : closedBall u₀ ρ ⊆ W :=
    (closedBall_subset_ball (half_lt_self hρ_raw)).trans hball_ρ_raw
  obtain ⟨T, hT_pos, hφT_ball⟩ := exists_time_flowOfLipschitz_mem_ball hV_lip hρ hc_gt
    (hJ_cont.mono (hcb_r₁_r₀.trans hcb_r₀_U)) (hgrad_cont.mono (hcb_r₁_r₀.trans hcb_r₀_U))
    (fun u hu ↦ hJ_diff u (hcb_r₀_U (hcb_r₁_r₀ hu)))
    (fun u hu ↦ hcb_strict u (hcb_r₁_r₀ hu)) (fun u hu ↦ hcb_ge u (hcb_r₁_r₀ hu))
    (fun u hu ↦ hcb_grad_ne u (hcb_r₁_r₀ hu)) hclW_cb hclW_le hφ_ball hφ_mem_clW hφ_curve
  have hfr_V_ne : ∀ u ∈ frontier W, V u ≠ 0 := by
    intro u hu hV0
    have hucl : u ∈ closure W := (hWo.frontier_eq ▸ hu).1
    have hu_not_W : u ∉ W := (hWo.frontier_eq ▸ hu).2
    rw [hV_eq u (hcb_r₁_r₀ (hclW_cb hucl)), neg_eq_zero] at hV0
    exact hcb_grad_ne u (hcb_r₁_r₀ (hclW_cb hucl)) (fun h ↦ hu_not_W (h ▸ hu₀W)) hV0
  rw [brouwerDegree_congr_on (g := fun u ↦ -V u)
    (fun u hu ↦ by simp [hV_eq u (hcb_r₁_r₀ (ball_subset_closedBall hu.1))]),
    brouwerDegree_neg_eq_brouwerDegree_sub_flowOfLipschitz hV_lip hWo hWb hT_pos hfr_V_ne
      (fun u hu t ht ↦ hφ_mem_W u (hWo.frontier_eq ▸ hu).1 t ht)]
  have hφT_cont : Continuous (φ T) := φ.continuous continuous_const continuous_id
  rw [← brouwerDegree_subset_of_zeros_subset (f := fun u ↦ u - φ T u) isOpen_ball hWo
    (ball_subset_closedBall.trans hcb_ρ_W) hWb (continuous_id.sub hφT_cont).continuousOn
    (fun u hucl h0 ↦ by
      have hu' : u = φ T u := sub_eq_zero.1 h0
      rw [hu']
      exact hφT_ball u hucl)]
  exact brouwerDegree_sub_eq_one_of_norm_lt hρ hφT_cont.continuousOn fun u hu ↦
    mem_ball_iff_norm.1 (hφT_ball u (subset_closure (hcb_ρ_W (sphere_subset_closedBall hu))))

/-- **Amann's gradient degree theorem**: if `J : H → ℝ` is $C^2$ on a finite-dimensional real
Hilbert space `H`, `Ω ⊆ H` is bounded and open, and `u₀ ∈ Ω` is a local minimum of `J` that is the
unique critical point of `J` in `closure Ω`, then `brouwerDegree (gradient J) Ω 0 = 1`. -/
theorem brouwerDegree_gradient_eq_one_of_isLocalMin
    {J : H → ℝ} {Ω : Set H} {u₀ : H}
    (hJ : ContDiff ℝ 2 J) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hu₀ : u₀ ∈ Ω) (hmin : IsLocalMin J u₀)
    (huniq : ∀ u ∈ closure Ω, gradient J u = 0 → u = u₀) :
    brouwerDegree (gradient J) Ω 0 = 1 :=
  brouwerDegree_gradient_eq_one_of_contDiffOn_of_isLocalMin isOpen_univ (subset_univ _)
    hJ.contDiffOn hΩo hΩb hu₀ hmin huniq

/-- If `u₀` is a local minimum and the unique global critical point of a $C^2$ functional
`J : H → ℝ` on a finite-dimensional real Hilbert space `H`, then
`brouwerDegree (gradient J) (Metric.ball 0 R) 0 = 1` for every `R > ‖u₀‖`. -/
theorem brouwerDegree_gradient_ball_eq_one_of_unique_zero_isLocalMin
    {J : H → ℝ} {u₀ : H} {R : ℝ}
    (hJ : ContDiff ℝ 2 J) (hmin : IsLocalMin J u₀)
    (huniq : ∀ u, gradient J u = 0 → u = u₀) (hR : ‖u₀‖ < R) :
    brouwerDegree (gradient J) (ball 0 R) 0 = 1 :=
  brouwerDegree_gradient_eq_one_of_isLocalMin hJ isOpen_ball isBounded_ball
    (by simpa using hR) hmin fun u _ hu ↦ huniq u hu

/-- If `u₀` is a local minimum and the unique global critical point of a $C^2$ functional
`J : H → ℝ` on a finite-dimensional real Hilbert space `H`, then
`lim_{R → +∞} brouwerDegree (gradient J) (Metric.ball 0 R) 0 = 1`. -/
theorem limUnder_brouwerDegree_gradient_ball_eq_one_of_unique_zero_isLocalMin
    {J : H → ℝ} {u₀ : H}
    (hJ : ContDiff ℝ 2 J) (hmin : IsLocalMin J u₀)
    (huniq : ∀ u, gradient J u = 0 → u = u₀) :
    limUnder atTop (fun R : ℝ ↦ brouwerDegree (gradient J) (ball 0 R) 0) = 1 := by
  rw [limUnder_brouwerDegree_ball_eq (K := ‖u₀‖) (R := ‖u₀‖ + 1)
    (hJ.continuous_gradient (by norm_num)) (fun u hu ↦ by rw [huniq u hu]) (by linarith)]
  exact brouwerDegree_gradient_ball_eq_one_of_unique_zero_isLocalMin hJ hmin huniq (by linarith)

end AmannHilbert

/-! ### Riesz-gradient generalization under symmetric positive-definite pairings -/

section RieszPairing

section BilinSpaceAux

@[ext]
private structure BilinSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hBsymm : ∀ u v, B u v = B v u)
    (hBpos : ∀ u, u ≠ 0 → 0 < B u u) where
  ofVal ::
  val : E

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)

private instance : AddCommGroup (BilinSpace B hBsymm hBpos) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := BilinSpace.ext (add_assoc _ _ _)
  zero_add _ := BilinSpace.ext (zero_add _)
  add_zero _ := BilinSpace.ext (add_zero _)
  nsmul_zero _ := BilinSpace.ext (zero_smul _ _)
  nsmul_succ _ _ := BilinSpace.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := BilinSpace.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := BilinSpace.ext (zero_smul _ _)
  zsmul_succ' _ _ := BilinSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := BilinSpace.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := BilinSpace.ext (neg_add_cancel _)
  add_comm _ _ := BilinSpace.ext (add_comm _ _)

private instance : Module ℝ (BilinSpace B hBsymm hBpos) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := BilinSpace.ext (one_smul _ _)
  mul_smul _ _ _ := BilinSpace.ext (mul_smul _ _ _)
  smul_zero _ := BilinSpace.ext (smul_zero _)
  smul_add _ _ _ := BilinSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := BilinSpace.ext (add_smul _ _ _)
  zero_smul _ := BilinSpace.ext (zero_smul _ _)

private def toBilinSpaceLinearEquiv : E ≃ₗ[ℝ] BilinSpace B hBsymm hBpos where
  toFun u := ⟨u⟩
  invFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private instance bilinCore : InnerProductSpace.Core ℝ (BilinSpace B hBsymm hBpos) where
  inner x y := B x.val y.val
  conj_inner_symm x y := by simp [hBsymm y.val x.val]
  re_inner_nonneg x := by
    change 0 ≤ B x.val x.val
    by_cases hx : x.val = 0 <;> [simp [hx]; exact (hBpos x.val hx).le]
  add_left x y z := by change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val; simp
  smul_left x y r := by change B (r • x.val) y.val = starRingEnd ℝ r * B x.val y.val; simp
  definite x hx := by
    ext
    change x.val = 0
    change B x.val x.val = 0 at hx
    exact by_contra fun hne ↦ (hBpos x.val hne).ne' hx

private instance : NormedAddCommGroup (BilinSpace B hBsymm hBpos) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

private instance : InnerProductSpace ℝ (BilinSpace B hBsymm hBpos) :=
  InnerProductSpace.ofCore _

private instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (BilinSpace B hBsymm hBpos) :=
  Module.Finite.equiv (toBilinSpaceLinearEquiv B hBsymm hBpos)

end BilinSpaceAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Riesz-gradient degree theorem (local $C^2$ form)**: if `B` is a symmetric positive-definite
bilinear form on a finite-dimensional real normed space `E`, `J : E → ℝ` is $C^2$ on an open
neighborhood `U` of `closure Ω` for a bounded open set `Ω ⊆ E`, `G : E → E` represents `fderiv ℝ J`
with respect to `B` on `U`, and `u₀ ∈ Ω` is a local minimum of `J` that is the unique zero of `G`
in `closure Ω`, then `brouwerDegree G Ω 0 = 1`. -/
theorem brouwerDegree_of_fderiv_eq_bilin_of_contDiffOn_of_isLocalMin
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J : E → ℝ} {G : E → E} {U Ω : Set E} {u₀ : E}
    (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hUo : IsOpen U) (hU : closure Ω ⊆ U) (hJ : ContDiffOn ℝ 2 J U)
    (hG : ∀ u ∈ U, ∀ v, fderiv ℝ J u v = B (G u) v)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu₀ : u₀ ∈ Ω)
    (hmin : IsLocalMin J u₀) (huniq : ∀ u ∈ closure Ω, G u = 0 → u = u₀) :
    brouwerDegree G Ω 0 = 1 := by
  let Φ : E ≃L[ℝ] BilinSpace B hBsymm hBpos :=
    (toBilinSpaceLinearEquiv B hBsymm hBpos).toContinuousLinearEquiv
  let J' : BilinSpace B hBsymm hBpos → ℝ := J ∘ Φ.symm
  have hU'o : IsOpen (Φ '' U) := Φ.toHomeomorph.isOpen_image.2 hUo
  have hΩ'o : IsOpen (Φ '' Ω) := Φ.toHomeomorph.isOpen_image.2 hΩo
  have hΩ'b : Bornology.IsBounded (Φ '' Ω) :=
    (hΩb.isCompact_closure.image Φ.continuous).isBounded.subset (image_mono subset_closure)
  have hclΩ' : closure (Φ '' Ω) = Φ '' closure Ω := (Φ.toHomeomorph.image_closure Ω).symm
  have hU' : closure (Φ '' Ω) ⊆ Φ '' U := hclΩ' ▸ image_mono hU
  have hJ' : ContDiffOn ℝ 2 J' (Φ '' U) := by
    refine hJ.comp (Φ.symm.contDiff (n := 2)).contDiffOn fun x hx ↦ ?_
    rcases hx with ⟨u, hu, rfl⟩
    simpa using hu
  have hgrad_eq : ∀ x ∈ Φ '' U, gradient J' x = (Φ ∘ G ∘ Φ.symm) x := by
    rintro _ ⟨u, hu, rfl⟩
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left]
    change fderiv ℝ (J ∘ Φ.symm) (Φ u) y = B (G (Φ.symm (Φ u))) y.val
    rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      Φ.symm_apply_apply, ContinuousLinearEquiv.coe_coe, hG u hu (Φ.symm y)]
    rfl
  have hmin' : IsLocalMin J' (Φ u₀) :=
    (Φ.symm_apply_apply u₀ ▸ hmin).comp_continuous Φ.symm.continuous.continuousAt
  have huniq' : ∀ x ∈ closure (Φ '' Ω), gradient J' x = 0 → x = Φ u₀ := by
    intro x hx hg0
    rw [hclΩ'] at hx
    rcases hx with ⟨u, hucl, rfl⟩
    rw [hgrad_eq (Φ u) ⟨u, hU hucl, rfl⟩, Function.comp_apply, Function.comp_apply,
      Φ.symm_apply_apply, Φ.map_eq_zero_iff] at hg0
    exact congrArg Φ (huniq u hucl hg0)
  have hdeg := brouwerDegree_gradient_eq_one_of_contDiffOn_of_isLocalMin hU'o hU' hJ' hΩ'o hΩ'b
    ⟨u₀, hu₀, rfl⟩ hmin' huniq'
  rw [brouwerDegree_congr_on (fun x hx ↦ hgrad_eq x (hU' (subset_closure hx)))] at hdeg
  have h0 : (0 : BilinSpace B hBsymm hBpos) = Φ 0 := (map_zero Φ).symm
  rw [h0, brouwerDegree_conj_continuousLinearEquiv] at hdeg
  exact hdeg

/-- **Riesz-gradient degree theorem**: if `B` is a symmetric positive-definite bilinear form on a
finite-dimensional real normed space `E`, `J : E → ℝ` is $C^2$, `G : E → E` satisfies
`fderiv ℝ J u v = B (G u) v` for all `u, v`, and `u₀ ∈ Ω` is a local minimum of `J` that is the
unique zero of `G` in `closure Ω` for a bounded open set `Ω ⊆ E`, then
`brouwerDegree G Ω 0 = 1`. -/
theorem brouwerDegree_of_fderiv_eq_bilin_of_isLocalMin
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J : E → ℝ} {G : E → E} {Ω : Set E} {u₀ : E}
    (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hJ : ContDiff ℝ 2 J) (hG : ∀ u v, fderiv ℝ J u v = B (G u) v)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu₀ : u₀ ∈ Ω)
    (hmin : IsLocalMin J u₀) (huniq : ∀ u ∈ closure Ω, G u = 0 → u = u₀) :
    brouwerDegree G Ω 0 = 1 :=
  brouwerDegree_of_fderiv_eq_bilin_of_contDiffOn_of_isLocalMin hBsymm hBpos isOpen_univ
    (subset_univ _) hJ.contDiffOn (fun u _ v ↦ hG u v) hΩo hΩb hu₀ hmin huniq

private lemma continuous_of_fderiv_eq_bilin
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J : E → ℝ} {G : E → E}
    (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hJ : ContDiff ℝ 2 J) (hG : ∀ u v, fderiv ℝ J u v = B (G u) v) :
    Continuous G := by
  let Φ : E ≃L[ℝ] BilinSpace B hBsymm hBpos :=
    (toBilinSpaceLinearEquiv B hBsymm hBpos).toContinuousLinearEquiv
  let J' : BilinSpace B hBsymm hBpos → ℝ := J ∘ Φ.symm
  have hJ' : ContDiff ℝ 2 J' := hJ.comp (Φ.symm.contDiff (n := 2))
  have hG_eq : G = Φ.symm ∘ gradient J' ∘ Φ := by
    ext u
    suffices h : Φ (G u) = gradient J' (Φ u) by simpa using congrArg Φ.symm h
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left]
    change B (G u) y.val = fderiv ℝ (J ∘ Φ.symm) (Φ u) y
    rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      Φ.symm_apply_apply, ContinuousLinearEquiv.coe_coe, hG u (Φ.symm y)]
    rfl
  rw [hG_eq]
  exact Φ.symm.continuous.comp ((hJ'.continuous_gradient (by norm_num)).comp Φ.continuous)

/-- **Riesz-gradient degree on large balls**: if `B` is symmetric positive-definite on `E`,
`J : E → ℝ` is $C^2$ with `fderiv ℝ J u v = B (G u) v`, and `u₀` is a local minimum of `J` and the
unique zero of `G` on `E`, then `brouwerDegree G (Metric.ball 0 R) 0 = 1` for every `R > ‖u₀‖`. -/
theorem brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J : E → ℝ} {G : E → E} {u₀ : E} {R : ℝ}
    (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hJ : ContDiff ℝ 2 J) (hG : ∀ u v, fderiv ℝ J u v = B (G u) v)
    (hmin : IsLocalMin J u₀) (huniq : ∀ u, G u = 0 → u = u₀) (hR : ‖u₀‖ < R) :
    brouwerDegree G (ball 0 R) 0 = 1 :=
  brouwerDegree_of_fderiv_eq_bilin_of_isLocalMin hBsymm hBpos hJ hG isOpen_ball isBounded_ball
    (by simpa using hR) hmin fun u _ hu ↦ huniq u hu

/-- Under the hypotheses of `TauCeti.brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin`, the ball
degree `R ↦ brouwerDegree G (Metric.ball 0 R) 0` tends to `1` along `Filter.atTop`. -/
theorem tendsto_brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J : E → ℝ} {G : E → E} {u₀ : E}
    (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hJ : ContDiff ℝ 2 J) (hG : ∀ u v, fderiv ℝ J u v = B (G u) v)
    (hmin : IsLocalMin J u₀) (huniq : ∀ u, G u = 0 → u = u₀) :
    Tendsto (fun R : ℝ ↦ brouwerDegree G (ball 0 R) 0) atTop (𝓝 1) := by
  have h1 := brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin hBsymm hBpos hJ hG hmin huniq
    (R := ‖u₀‖ + 1) (by linarith)
  rw [← h1]
  exact tendsto_brouwerDegree_ball_atTop (K := ‖u₀‖)
    (continuous_of_fderiv_eq_bilin hBsymm hBpos hJ hG)
    (fun u hu ↦ by rw [huniq u hu]) (by linarith)

/-- **Asymptotic Riesz-gradient degree at infinity**: if `B` is symmetric positive-definite on `E`,
`J : E → ℝ` is $C^2$ with `fderiv ℝ J u v = B (G u) v`, and `u₀` is a local minimum of `J` and the
unique zero of `G` on `E`, then
`limUnder Filter.atTop (fun R : ℝ ↦ brouwerDegree G (Metric.ball 0 R) 0) = 1`. -/
theorem limUnder_brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J : E → ℝ} {G : E → E} {u₀ : E}
    (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hJ : ContDiff ℝ 2 J) (hG : ∀ u v, fderiv ℝ J u v = B (G u) v)
    (hmin : IsLocalMin J u₀) (huniq : ∀ u, G u = 0 → u = u₀) :
    limUnder atTop (fun R : ℝ ↦ brouwerDegree G (ball 0 R) 0) = 1 :=
  (tendsto_brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin hBsymm hBpos hJ hG hmin
    huniq).limUnder_eq

end RieszPairing

/-! ### Degenerate planar quartic benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarQuarticBenchmark

/-- The degenerate planar quartic functional `J(x₀, x₁) = (1 / 4) * (x₀ ^ 4 + x₁ ^ 4)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def planarQuartic (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4) * (x 0 ^ 4 + x 1 ^ 4)

/-- Definitional expansion of `TauCeti.planarQuartic`. -/
theorem planarQuartic_def :
    planarQuartic = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4) * (x 0 ^ 4 + x 1 ^ 4) :=
  rfl

@[simp, grind =]
theorem planarQuartic_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuartic x = (1 / 4) * (x 0 ^ 4 + x 1 ^ 4) :=
  rfl

/-- `TauCeti.planarQuartic` is smooth (in particular $C^2$) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarQuartic {n : WithTop ℕ∞} : ContDiff ℝ n planarQuartic := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have heq : planarQuartic = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 4 : ℝ) * ((p₀ x) ^ 4 + (p₁ x) ^ 4) := rfl
  rw [heq]
  fun_prop

/-- Explicit gradient `HasGradientAt planarQuartic (x₀³, x₁³) x` at every point
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_planarQuartic (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt planarQuartic (WithLp.toLp 2 ![x 0 ^ 3, x 1 ^ 3]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfd := (((p₀.hasFDerivAt (x := x)).pow 4).add
    ((p₁.hasFDerivAt (x := x)).pow 4)).const_mul (1 / 4 : ℝ)
  refine hfd.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, p₀, p₁, PiLp.proj_apply, toDual_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Coordinate formula for `gradient planarQuartic`. -/
@[simp, grind =]
theorem gradient_planarQuartic (x : EuclideanSpace ℝ (Fin 2)) :
    gradient planarQuartic x = WithLp.toLp 2 ![x 0 ^ 3, x 1 ^ 3] :=
  (hasGradientAt_planarQuartic x).gradient

/-- The origin `0` is the unique critical point of `TauCeti.planarQuartic` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem gradient_planarQuartic_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradient planarQuartic x = 0 ↔ x = 0 := by
  rw [gradient_planarQuartic]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) h
  fin_cases i <;> simpa using hi

/-- `TauCeti.planarQuartic` attains a global (hence local) minimum at `0`. -/
theorem isLocalMin_planarQuartic_zero : IsLocalMin planarQuartic 0 :=
  Filter.Eventually.of_forall fun x ↦ by
    simp only [planarQuartic_apply, PiLp.zero_apply]
    have h0 : 0 ≤ x 0 ^ 4 := by positivity
    have h1 : 0 ≤ x 1 ^ 4 := by positivity
    linarith

/-- At the origin `0`, the gradient of `TauCeti.planarQuartic` has zero Fréchet derivative. -/
theorem hasFDerivAt_gradient_planarQuartic_zero :
    HasFDerivAt (gradient planarQuartic)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hfun : gradient planarQuartic = fun x ↦ (p₀ x ^ 3) • e₀ + (p₁ x ^ 3) • e₁ := by
    ext x i
    rw [gradient_planarQuartic]
    fin_cases i <;> simp [p₀, p₁, e₀, e₁]
  rw [hfun]
  have hd0 := ((p₀.hasFDerivAt (x := 0)).pow 3).smul_const e₀
  have hd1 := ((p₁.hasFDerivAt (x := 0)).pow 3).smul_const e₁
  refine (hd0.add hd1).congr_fderiv ?_
  ext v
  simp [p₀, p₁]

/-- The Hessian endomorphism `fderiv ℝ (gradient planarQuartic) 0` vanishes at `0`. -/
@[simp, grind =]
theorem fderiv_gradient_planarQuartic_zero :
    fderiv ℝ (gradient planarQuartic) 0 = 0 :=
  HasFDerivAt.fderiv hasFDerivAt_gradient_planarQuartic_zero

/-- The Jacobian determinant of `gradient planarQuartic` at `0` vanishes, confirming that `0` is a
degenerate critical point to which `TauCeti.brouwerDegree_eq_sign_det_of_unique` does not apply. -/
theorem det_fderiv_gradient_planarQuartic_zero :
    (fderiv ℝ (gradient planarQuartic) 0).det = 0 := by
  rw [fderiv_gradient_planarQuartic_zero, ContinuousLinearMap.det]
  exact LinearMap.det_zero' (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- **Degenerate planar quartic benchmark**: despite
`(fderiv ℝ (gradient planarQuartic) 0).det = 0`, Amann's theorem yields
`brouwerDegree (gradient planarQuartic) (Metric.ball 0 1) 0 = 1`. -/
theorem brouwerDegree_gradient_planarQuartic_ball :
    brouwerDegree (gradient planarQuartic) (ball 0 1) 0 = 1 :=
  brouwerDegree_gradient_eq_one_of_isLocalMin contDiff_planarQuartic isOpen_ball isBounded_ball
    (mem_ball_self zero_lt_one) isLocalMin_planarQuartic_zero
    fun x _ hx ↦ (gradient_planarQuartic_eq_zero_iff x).1 hx

end PlanarQuarticBenchmark

end TauCeti

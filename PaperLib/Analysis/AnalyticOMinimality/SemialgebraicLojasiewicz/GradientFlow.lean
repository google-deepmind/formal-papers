module

public import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczExponent
public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
public import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient-Flow Convergence and Local-Minimum Stability via the Semialgebraic Łojasiewicz Inequality

Establishes finite-arc-length convergence of bounded gradient-flow trajectories and Lyapunov
ball-trapping stability near local minima for `C^1` potentials satisfying the local Łojasiewicz
gradient inequality, together with specializations to semialgebraic and multivariate polynomial
potentials, linear-isometry transfers to arbitrary finite-dimensional real inner product spaces
(such as `PiLp 2` product spaces), and concrete non-vacuity and sharpness witnesses.

## Main declarations

- `EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow`: finite arc length and
  convergence to a critical point for bounded `C^1` gradient-flow trajectories under pointwise
  `HasLocalLojasiewiczGradientAt`.
- `EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_semialgebraic_gradientFlow`,
  `EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_mvPolynomial_gradientFlow`:
  semialgebraic and multivariate polynomial specializations via
  `EuclideanSpace.hasLocalLojasiewiczGradientAt_of_isSemialgebraic` and
  `EuclideanSpace.hasLocalLojasiewiczGradientAt_mvPolynomial`.
- `EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow_isometry`,
  `EuclideanSpace.integrableOn_Ioi_norm_deriv_and_tendsto_of_mvPolynomial_isometry_gradientFlow`:
  linear-isometry transfers to arbitrary complete real inner product spaces `F ≃ₗᵢ[ℝ] ℝ^n`.
- `EuclideanSpace.exists_open_ball_trapped_of_gradientFlow_localMin`,
  `EuclideanSpace.exists_open_ball_trapped_of_mvPolynomial_isometry_gradientFlow_localMin`:
  open-ball trapping stability of gradient-flow trajectories near any local minimum satisfying
  `HasLocalLojasiewiczGradientAt` (in particular, any local minimum of a polynomial pullback).
- `EuclideanSpace.hasLocalLojasiewiczGradientAt_quarticSplit_zero`,
  `EuclideanSpace.not_hasLocalLojasiewiczGradientAt_quarticSplit_zero_of_lt`: sharp exponent
  `θ = 3 / 4` for `x 0 ^ 2 + x 1 ^ 4` at `0`.
- `EuclideanSpace.anisotropicQuadFlow_gradientFlow_convergence_witness`: explicit finite-arc-length
  gradient-flow trajectory convergence for `(1 / 2) * (x 0 ^ 2 + 2 * x 1 ^ 2)`.
- `Real.not_hasLocalLojasiewiczGradientAt_cauchyFlatExp_zero_pi`: failure of the multivariate local
  Łojasiewicz gradient inequality at `0` for `Real.cauchyFlatExp (x 0)`.
- `FirstOrder.Language.not_isOMinimal_realOrderSinZero_witness`: definability of `ℤ` via
  `sin (π * x) = 0` in `realExpansion Real.sinFunctionFamily` and failure of o-minimality.

## References

* Dohyun Kim, Hansol Park, Woojoo Shim, *Higher-order interaction model from geometric
  measurements*, arXiv:2211.13001 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped Gradient RealInnerProductSpace Interval

namespace EuclideanSpace

/-! ### Bounded Gradient-Flow Convergence under Local Łojasiewicz Slope Estimates -/

section GradientFlowConvergence

private lemma hasDerivAt_comp_gradientFlow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f)
    {u : ℝ → E} {t₀ : ℝ} (hu : ∀ t ≥ t₀, HasDerivAt u (-∇ f (u t)) t)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt (fun s ↦ f (u s)) (-‖∇ f (u t)‖ ^ 2) t := by
  have hcomp := (hf (u t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hu t ht)
  simpa only [InnerProductSpace.toDual_apply_apply, inner_neg_right,
    real_inner_self_eq_norm_sq, Function.comp_def] using hcomp

private lemma integrableOn_deriv_of_intervalIntegral_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {t₀ : ℝ}
    (hdu_cont : ContinuousOn (deriv u) (Set.Ici t₀))
    {I : ℝ} (hbd : ∀ᶠ T in atTop, ∫ t in t₀..T, ‖deriv u t‖ ≤ I) :
    IntegrableOn (deriv u) (Set.Ioi t₀) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded I t₀ (fun T ↦ ?_) tendsto_id hbd
  change IntegrableOn (deriv u) (Set.Ioc t₀ T)
  by_cases hle : t₀ ≤ T
  · exact ((hdu_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · rw [Ioc_eq_empty (not_le.mp hle).not_gt]
    exact integrableOn_empty

private lemma grad_eq_zero_of_tendsto_gradientFlow {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hgrad_cont : Continuous (∇ f))
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hu : ∀ t ≥ t₀, HasDerivAt u (-∇ f (u t)) t)
    {x_star : EuclideanSpace ℝ (Fin n)} (hu_lim : Tendsto u atTop (𝓝 x_star)) :
    ∇ f x_star = 0 := by
  have hdu_cont : ContinuousOn (deriv u) (Set.Ici t₀) := by
    have hu_cont : ContinuousOn u (Set.Ici t₀) := fun t ht ↦
      (hu t ht).continuousAt.continuousWithinAt
    exact (hgrad_cont.neg.comp_continuousOn hu_cont).congr fun t ht ↦ (hu t ht).deriv
  have hdu_lim : Tendsto (deriv u) atTop (𝓝 (-∇ f x_star)) := by
    have hgrad_lim : Tendsto (fun t ↦ -∇ f (u t)) atTop (𝓝 (-∇ f x_star)) :=
      (hgrad_cont.neg.tendsto x_star).comp hu_lim
    refine hgrad_lim.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (hu t ht).deriv.symm
  have hstep_lim : Tendsto (fun t ↦ u (t + 1) - u t) atTop (𝓝 (-∇ f x_star)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hdu_lim (ε / 2) (half_pos hε)
    refine ⟨max t₀ T₁, fun t ht ↦ ?_⟩
    have ht₀ : t₀ ≤ t := (le_max_left _ _).trans ht
    have htT : T₁ ≤ t := (le_max_right _ _).trans ht
    have hle : t ≤ t + 1 := le_add_of_nonneg_right zero_le_one
    have hint_du : IntervalIntegrable (deriv u) volume t (t + 1) :=
      (hdu_cont.mono (by rw [uIcc_of_le hle]
                         exact Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₀))).intervalIntegrable
    have hftc : ∫ s in t..(t + 1), deriv u s = u (t + 1) - u t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hint_du
      rw [uIcc_of_le hle] at hs
      have hs₀ : t₀ ≤ s := ht₀.trans hs.1
      rw [(hu s hs₀).deriv]
      exact hu s hs₀
    have hconst : ∫ _ in t..(t + 1), (-∇ f x_star) = -∇ f x_star := by
      simp [intervalIntegral.integral_const]
    have hint_diff :
        u (t + 1) - u t - (-∇ f x_star) = ∫ s in t..(t + 1), (deriv u s - (-∇ f x_star)) := by
      rw [intervalIntegral.integral_sub hint_du intervalIntegrable_const, hftc, hconst]
    rw [dist_eq_norm, hint_diff]
    have hnorm_le : ‖∫ s in t..(t + 1), (deriv u s - (-∇ f x_star))‖ ≤
        ∫ s in t..(t + 1), ‖deriv u s - (-∇ f x_star)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    have hmono : ∫ s in t..(t + 1), ‖deriv u s - (-∇ f x_star)‖ ≤
        ∫ _ in t..(t + 1), (ε / 2) := by
      refine intervalIntegral.integral_mono_on hle
        (hint_du.sub intervalIntegrable_const).norm intervalIntegrable_const fun s hs ↦ ?_
      rw [← dist_eq_norm]
      exact (hT₁ s (htT.trans hs.1)).le
    have hconst_eps : ∫ _ in t..(t + 1), (ε / 2) = ε / 2 := by
      simp [intervalIntegral.integral_const]
    linarith [hnorm_le.trans (hmono.trans_eq hconst_eps)]
  have hzero_lim : Tendsto (fun t ↦ u (t + 1) - u t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    simpa only [Function.comp_def, sub_self] using (hu_lim.comp h1).sub hu_lim
  have hneg_eq : -∇ f x_star = 0 := tendsto_nhds_unique hstep_lim hzero_lim
  exact neg_eq_zero.mp hneg_eq

/-- **Finite-arc-length convergence of bounded `C^1` gradient-flow trajectories.** If `f` is `C^1`
on `EuclideanSpace ℝ (Fin n)`, satisfies the local Łojasiewicz gradient inequality at every point,
and `u` is a bounded trajectory on `[t₀, ∞)` solving `u'(t) = -∇ f(u(t))`, then `‖u'‖` is
integrable on `(t₀, ∞)` and `u(t)` converges as `t → ∞` to a critical point `x_star` with
`∇ f x_star = 0`. -/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hkl : ∀ x, ∃ θ : ℝ, HasLocalLojasiewiczGradientAt f x θ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hu : ∀ t ≥ t₀, HasDerivAt u (-∇ f (u t)) t)
    (hbdd : ∃ R : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ R) :
    IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) ∧
      ∃ x_star : EuclideanSpace ℝ (Fin n),
        ∇ f x_star = 0 ∧ Tendsto u atTop (𝓝 x_star) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable_one
  have hf_cont : Continuous f := hf_diff.continuous
  have hgrad_cont : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hu_cont : ContinuousOn u (Set.Ici t₀) := fun t ht ↦
    (hu t ht).continuousAt.continuousWithinAt
  have hdu_cont : ContinuousOn (deriv u) (Set.Ici t₀) :=
    (hgrad_cont.neg.comp_continuousOn hu_cont).congr fun t ht ↦ (hu t ht).deriv
  let E₀ : ℝ → ℝ := fun t ↦ f (u t)
  have hE₀_deriv : ∀ t ≥ t₀, HasDerivAt E₀ (-‖∇ f (u t)‖ ^ 2) t := fun t ht ↦
    hasDerivAt_comp_gradientFlow hf_diff hu ht
  have hE₀_anti : AntitoneOn E₀ (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -‖∇ f (u t)‖ ^ 2)
      (convex_Ici t₀) (hf_cont.comp_continuousOn hu_cont) (fun t ht ↦ ?_)
      (fun t _ ↦ neg_nonpos.2 (sq_nonneg _))
    rw [interior_Ici] at ht
    exact (hE₀_deriv t ht.le).hasDerivWithinAt
  obtain ⟨R, hR⟩ := hbdd
  let R₀ : ℝ := max R 0
  have hsubseq_mem : ∀ k : ℕ, u (t₀ + k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
    fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR (t₀ + k) (le_add_of_nonneg_right (Nat.cast_nonneg k))).trans (le_max_left R 0)
  obtain ⟨x_star, _, φ, hφ_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).tendsto_subseq hsubseq_mem
  have hφ_top : Tendsto (fun k : ℕ ↦ t₀ + (φ k : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
  have hE₀_subseq : Tendsto (fun k : ℕ ↦ E₀ (t₀ + φ k)) atTop (𝓝 (f x_star)) :=
    (hf_cont.tendsto x_star).comp hx_lim
  have hfx_le : ∀ t ≥ t₀, f x_star ≤ E₀ t := fun t ht ↦ by
    have hev : ∀ᶠ k in atTop, t ≤ t₀ + (φ k : ℝ) := hφ_top.eventually_ge_atTop t
    refine le_of_tendsto hE₀_subseq ?_
    filter_upwards [hev] with k hk
    exact hE₀_anti ht (le_add_of_nonneg_right (Nat.cast_nonneg _)) hk
  have hE₀_lim : Tendsto E₀ atTop (𝓝 (f x_star)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hE₀_subseq ε hε
    refine ⟨t₀ + (φ K : ℝ), fun t ht ↦ ?_⟩
    have hK_le : f x_star ≤ E₀ t := hfx_le t ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht)
    have ht_le : E₀ t ≤ E₀ (t₀ + φ K) :=
      hE₀_anti (le_add_of_nonneg_right (Nat.cast_nonneg _))
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht) ht
    have hK_dist := hK K le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hfx_le _ (le_add_of_nonneg_right
      (Nat.cast_nonneg _))))] at hK_dist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hK_le)]
    linarith
  let E : ℝ → ℝ := fun t ↦ E₀ t - f x_star
  have hE_nonneg : ∀ t ≥ t₀, 0 ≤ E t := fun t ht ↦ sub_nonneg.2 (hfx_le t ht)
  have hE_anti : AntitoneOn E (Set.Ici t₀) := fun s hs t ht hst ↦
    sub_le_sub_right (hE₀_anti hs ht hst) _
  have hE_lim : Tendsto E atTop (𝓝 0) := by simpa using hE₀_lim.sub_const (f x_star)
  by_cases hzero : ∃ t₁ ≥ t₀, E t₁ = 0
  · obtain ⟨t₁, ht₁, hEt₁⟩ := hzero
    have hE_eq0 : ∀ t ≥ t₁, E t = 0 := fun t ht ↦
      le_antisymm (hEt₁ ▸ hE_anti ht₁ (ht₁.trans ht) ht) (hE_nonneg t (ht₁.trans ht))
    have hgrad_gt : ∀ t > t₁, ∇ f (u t) = 0 := fun t ht ↦ by
      have hev : E =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
        hE_eq0 s hs.le
      have h0 : HasDerivAt E 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      have h1 : HasDerivAt E (-‖∇ f (u t)‖ ^ 2) t := by
        simpa only [E, E₀] using (hE₀_deriv t (ht₁.trans ht.le)).sub_const (f x_star)
      have heq := h1.unique h0
      have hnorm : ‖∇ f (u t)‖ = 0 := by
        nlinarith [sq_nonneg ‖∇ f (u t)‖]
      exact norm_eq_zero.mp hnorm
    have hgrad_ge : ∀ t ≥ t₁, ∇ f (u t) = 0 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · have hlim1 : Tendsto (fun s ↦ ∇ f (u s)) (𝓝[>] t₁) (𝓝 (∇ f (u t₁))) :=
          ((hgrad_cont.continuousAt.comp (hu t₁ ht₁).continuousAt).tendsto).mono_left
            nhdsWithin_le_nhds
        have hlim0 : Tendsto (fun s ↦ ∇ f (u s)) (𝓝[>] t₁) (𝓝 0) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
            (hgrad_gt s hs).symm)
        exact tendsto_nhds_unique hlim1 hlim0
      · exact hgrad_gt t hlt
    have hu_const : ∀ t ≥ t₁, u t = u t₁ := fun t ht ↦ by
      have hdu_eq0 : ∀ s ∈ uIcc t₁ t, deriv u s = 0 := fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rw [(hu s (ht₁.trans hs.1)).deriv, hgrad_ge s hs.1, neg_zero]
      have hint0 : IntervalIntegrable (deriv u) volume t₁ t :=
        (hdu_cont.mono (by
          rw [uIcc_of_le ht]
          exact Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₁))).intervalIntegrable
      have hftc : ∫ s in t₁..t, deriv u s = u t - u t₁ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hint0
        rw [uIcc_of_le ht] at hs
        have hs' := ht₁.trans hs.1
        rw [(hu s hs').deriv]
        exact hu s hs'
      have h0 : ∫ s in t₁..t, deriv u s = 0 := by
        rw [intervalIntegral.integral_congr fun s hs ↦ hdu_eq0 s hs]
        simp
      exact sub_eq_zero.mp (hftc.symm.trans h0)
    have hx_eq : x_star = u t₁ := by
      have hev : ∀ᶠ k in atTop, u (t₀ + φ k) = u t₁ :=
        (hφ_top.eventually_ge_atTop t₁).mono fun k hk ↦ hu_const _ hk
      exact tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm))
    have hu_lim : Tendsto u atTop (𝓝 x_star) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t₁] with t ht
      rw [hu_const t ht, hx_eq]
    have hint_oc : IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioc t₀ t₁) :=
      ((hdu_cont.norm.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_oi : IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₁) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi t₁)).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioi
      have ht' : t ≥ t₁ := le_of_lt ht
      rw [(hu t (ht₁.trans ht')).deriv, hgrad_ge t ht', neg_zero, norm_zero]
    have hint : IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) := by
      rw [← Ioc_union_Ioi_eq_Ioi ht₁]
      exact hint_oc.union hint_oi
    exact ⟨hint, x_star, hx_eq ▸ hgrad_ge t₁ le_rfl, hu_lim⟩
  · push Not at hzero
    have hE_pos : ∀ t ≥ t₀, 0 < E t := fun t ht ↦
      lt_of_le_of_ne (hE_nonneg t ht) (Ne.symm (hzero t ht))
    obtain ⟨θ, hθ_Ico, c, hc_pos, r, hr_pos, hbd⟩ := hkl x_star
    have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_Ico.2
    let ψ : ℝ → ℝ := fun s ↦ (c / (1 - θ)) * s ^ (1 - θ)
    have hψ_lim : Tendsto ψ (𝓝 0) (𝓝 0) := by
      have hpow : Tendsto (fun s : ℝ ↦ s ^ (1 - θ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 - θ))) :=
        (Real.continuousAt_rpow_const 0 (1 - θ) (Or.inr h1θ_pos.le)).tendsto
      rw [Real.zero_rpow h1θ_pos.ne'] at hpow
      simpa [ψ] using hpow.const_mul (c / (1 - θ))
    have hψE_lim : Tendsto (fun k : ℕ ↦ ψ (E (t₀ + φ k))) atTop (𝓝 0) :=
      hψ_lim.comp (hE_lim.comp hφ_top)
    have hev_small : ∀ᶠ k : ℕ in atTop,
        dist (u (t₀ + φ k)) x_star < r / 4 ∧ ψ (E (t₀ + φ k)) < r / 4 :=
      (hx_lim.eventually (Metric.ball_mem_nhds x_star (by positivity : 0 < r / 4))).and
        (hψE_lim.eventually (Iio_mem_nhds (by positivity : 0 < r / 4)))
    obtain ⟨k, hk_ball, hk_ψ⟩ := hev_small.exists
    let t₁ : ℝ := t₀ + (φ k : ℝ)
    have ht₁ : t₀ ≤ t₁ := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hut₁_ball : dist (u t₁) x_star < r / 4 := hk_ball
    have hψEt₁ : ψ (E t₁) < r / 4 := hk_ψ
    have hstep_est : ∀ {T : ℝ}, t₁ ≤ T →
        (∀ s ∈ Set.Icc t₁ T, u s ∈ Metric.ball x_star r) →
        ∫ s in t₁..T, ‖deriv u s‖ ≤ ψ (E t₁) - ψ (E T) := by
      intro T hT hball
      have hψE_deriv : ∀ s ∈ Set.Icc t₁ T,
          HasDerivAt (fun τ ↦ ψ (E τ)) (-(c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2)) s := fun s hs ↦ by
        have hs₀ : t₀ ≤ s := ht₁.trans hs.1
        have hEs_pos : 0 < E s := hE_pos s hs₀
        have hE_d : HasDerivAt E (-‖∇ f (u s)‖ ^ 2) s := by
          simpa only [E, E₀] using (hE₀_deriv s hs₀).sub_const (f x_star)
        have hψ_d : HasDerivAt ψ (c * E s ^ (-θ)) (E s) := by
          have hrp := (Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hEs_pos.ne')).const_mul
            (c / (1 - θ))
          have hcoef : c / (1 - θ) * ((1 - θ) * E s ^ (1 - θ - 1)) = c * E s ^ (-θ) := by
            have heq : (1 - θ - 1 : ℝ) = -θ := by ring
            rw [heq, ← mul_assoc, div_mul_cancel₀ _ h1θ_pos.ne']
          simpa only [ψ, hcoef] using hrp
        have hc_d := hψ_d.comp s hE_d
        have heq_mul : c * E s ^ (-θ) * (-‖∇ f (u s)‖ ^ 2) =
            -(c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) := by ring
        simpa only [Function.comp_def, heq_mul] using hc_d
      have hint_du_norm : IntervalIntegrable (fun s ↦ ‖deriv u s‖) volume t₁ T :=
        (hdu_cont.norm.mono (by
          rw [uIcc_of_le hT]
          exact Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₁))).intervalIntegrable
      have hψE_cont : ContinuousOn (fun s ↦ c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) (Set.Icc t₁ T) := by
        have hE_cont : ContinuousOn E (Set.Icc t₁ T) :=
          ((hf_cont.comp_continuousOn hu_cont).sub continuousOn_const).mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₁))
        have hpow_cont : ContinuousOn (fun s ↦ E s ^ (-θ)) (Set.Icc t₁ T) := fun s hs ↦
          (Real.continuousAt_rpow_const (E s) (-θ)
            (Or.inl (hE_pos s (ht₁.trans hs.1)).ne')).continuousWithinAt.comp (hE_cont s hs)
            (mapsTo_univ _ _)
        have hgn_cont : ContinuousOn (fun s ↦ ‖∇ f (u s)‖ ^ 2) (Set.Icc t₁ T) :=
          ((hgrad_cont.comp_continuousOn hu_cont).norm.pow 2).mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₁))
        exact (continuousOn_const.mul hpow_cont).mul hgn_cont
      have hint_rhs :
          IntervalIntegrable (fun s ↦ c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) volume t₁ T :=
        (hψE_cont.mono (by rw [uIcc_of_le hT])).intervalIntegrable
      have hmono : ∫ s in t₁..T, ‖deriv u s‖ ≤
          ∫ s in t₁..T, (c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hT hint_du_norm hint_rhs fun s hs ↦ ?_
        have hs₀ : t₀ ≤ s := ht₁.trans hs.1
        have hEs_pos : 0 < E s := hE_pos s hs₀
        have hloj_s := hbd (u s) (hball s hs)
        have hE_eq : |f (u s) - f x_star| = E s := abs_of_pos hEs_pos
        rw [hE_eq] at hloj_s
        have hpow_inv : 1 ≤ c * E s ^ (-θ) * ‖∇ f (u s)‖ := by
          have hmul := mul_le_mul_of_nonneg_left hloj_s (Real.rpow_pos_of_pos hEs_pos (-θ)).le
          rw [← Real.rpow_add hEs_pos, neg_add_cancel, Real.rpow_zero] at hmul
          linarith [hmul]
        rw [(hu s hs₀).deriv, norm_neg]
        calc ‖∇ f (u s)‖ = 1 * ‖∇ f (u s)‖ := (one_mul _).symm
          _ ≤ (c * E s ^ (-θ) * ‖∇ f (u s)‖) * ‖∇ f (u s)‖ :=
            mul_le_mul_of_nonneg_right hpow_inv (norm_nonneg _)
          _ = c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2 := by ring
      have hftc : ∫ s in t₁..T, (c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) = ψ (E t₁) - ψ (E T) := by
        have hneg_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hψE_deriv s (uIcc_of_le hT ▸ hs)) hint_rhs.neg
        rw [intervalIntegral.integral_neg] at hneg_ftc
        linarith
      exact hmono.trans_eq hftc
    let B : Set ℝ := {t ∈ Set.Ici t₁ | r / 2 ≤ dist (u t) x_star}
    have hB_closed : IsClosed B := by
      have hdist_cont : ContinuousOn (fun t ↦ dist (u t) x_star) (Set.Ici t₁) := fun t ht ↦
        ((hu t (ht₁.trans ht)).continuousAt.continuousWithinAt).dist continuousWithinAt_const
      exact hdist_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hB_bdd : BddBelow B := ⟨t₁, fun _ ht ↦ ht.1⟩
    have hB_empty : B = ∅ := by
      by_contra hB_ne'
      have hB_ne : B.Nonempty := Set.ne_empty_iff_nonempty.1 hB_ne'
      let T : ℝ := sInf B
      have hT_mem : T ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
      have ht₁_not : t₁ ∉ B := fun ht₁B ↦ by linarith [ht₁B.2, hut₁_ball]
      have ht₁_lt_T : t₁ < T := lt_of_le_of_ne hT_mem.1 fun h ↦ ht₁_not (h ▸ hT_mem)
      have hball_lt : ∀ s ∈ Set.Ico t₁ T, dist (u s) x_star < r / 2 := fun s hs ↦ by
        by_contra! hge
        have hsB : s ∈ B := ⟨hs.1, hge⟩
        exact absurd (csInf_le hB_bdd hsB) hs.2.not_ge
      have hdist_T : dist (u T) x_star ≤ r / 2 := by
        have hlim_dist : Tendsto (fun s ↦ dist (u s) x_star) (𝓝[<] T)
            (𝓝 (dist (u T) x_star)) :=
          ((hu T (ht₁.trans hT_mem.1)).continuousAt.dist continuousAt_const).mono_left
            nhdsWithin_le_nhds
        refine le_of_tendsto hlim_dist ?_
        filter_upwards [Ico_mem_nhdsLT ht₁_lt_T] with s hs
        exact (hball_lt s hs).le
      have hball_T : ∀ s ∈ Set.Icc t₁ T, u s ∈ Metric.ball x_star r := fun s hs ↦ by
        rw [Metric.mem_ball]
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hdist_T.trans_lt (half_lt_self hr_pos)
        · exact (hball_lt s ⟨hs.1, hlt⟩).trans (half_lt_self hr_pos)
      have hlen := hstep_est ht₁_lt_T.le hball_T
      have hψET_pos : 0 < ψ (E T) :=
        mul_pos (div_pos hc_pos h1θ_pos) (Real.rpow_pos_of_pos (hE_pos T (ht₁.trans hT_mem.1)) _)
      have hint_du : IntervalIntegrable (deriv u) volume t₁ T :=
        (hdu_cont.mono (by
          rw [uIcc_of_le ht₁_lt_T.le]
          exact Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₁))).intervalIntegrable
      have hftc_u : u T - u t₁ = ∫ s in t₁..T, deriv u s := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hint_du
        rw [uIcc_of_le ht₁_lt_T.le] at hs
        have hs₀ := ht₁.trans hs.1
        rw [(hu s hs₀).deriv]
        exact hu s hs₀
      have hdist_diff : dist (u T) (u t₁) ≤ ∫ s in t₁..T, ‖deriv u s‖ := by
        rw [dist_eq_norm, hftc_u]
        exact intervalIntegral.norm_integral_le_integral_norm ht₁_lt_T.le
      have hcontra : dist (u T) x_star < r / 2 :=
        (dist_triangle (u T) (u t₁) x_star).trans_lt (by linarith [hdist_diff, hlen, hψET_pos])
      exact hT_mem.2.not_gt hcontra
    have htrap : ∀ t ≥ t₁, u t ∈ Metric.ball x_star r := fun t ht ↦ by
      have ht_not : t ∉ B := by rw [hB_empty]; exact notMem_empty t
      have hlt : dist (u t) x_star < r / 2 := by
        by_contra! hge
        exact ht_not ⟨ht, hge⟩
      exact hlt.trans (half_lt_self hr_pos)
    let C₀ : ℝ := ∫ s in t₀..t₁, ‖deriv u s‖
    let I_bd : ℝ := C₀ + ψ (E t₁)
    have hbd_I : ∀ᶠ T in atTop, ∫ t in t₀..T, ‖deriv u t‖ ≤ I_bd := by
      filter_upwards [eventually_ge_atTop t₁] with T hT
      have hint₀₁ : IntervalIntegrable (fun t ↦ ‖deriv u t‖) volume t₀ t₁ :=
        (hdu_cont.norm.mono (by rw [uIcc_of_le ht₁]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hint₁T : IntervalIntegrable (fun t ↦ ‖deriv u t‖) volume t₁ T :=
        (hdu_cont.norm.mono (by
          rw [uIcc_of_le hT]
          exact Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₁))).intervalIntegrable
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint₀₁ hint₁T).symm
      have htail : ∫ s in t₁..T, ‖deriv u s‖ ≤ ψ (E t₁) := by
        have h1 := hstep_est hT fun s hs ↦ htrap s hs.1
        have hψET_nn : 0 ≤ ψ (E T) :=
          mul_nonneg (div_pos hc_pos h1θ_pos).le
            (Real.rpow_pos_of_pos (hE_pos T (ht₁.trans hT)) _).le
        linarith
      dsimp only [I_bd, C₀]
      linarith
    have hint_deriv : IntegrableOn (deriv u) (Set.Ioi t₀) :=
      integrableOn_deriv_of_intervalIntegral_bounded hdu_cont hbd_I
    have hint_norm : IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) := hint_deriv.norm
    have hlim_under : Tendsto u atTop (𝓝 (limUnder atTop u)) :=
      tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := t₀)
        (fun t ht ↦ by rw [(hu t ht.le).deriv]; exact hu t ht.le) hint_deriv
    have hx_eq : limUnder atTop u = x_star :=
      tendsto_nhds_unique (hlim_under.comp hφ_top) hx_lim
    have hu_lim : Tendsto u atTop (𝓝 x_star) := hx_eq ▸ hlim_under
    exact ⟨hint_norm, x_star, grad_eq_zero_of_tendsto_gradientFlow hgrad_cont hu hu_lim, hu_lim⟩

/-- **Semialgebraic specialization of gradient-flow convergence.** Every bounded `C^1` gradient-flow
trajectory of a `C^1` function on `EuclideanSpace ℝ (Fin n)` whose graph is globally semialgebraic
has finite arc length on `(t₀, ∞)` and converges to a critical point. -/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_semialgebraic_gradientFlow {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hsa : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ |
      z (Fin.last n) = f (WithLp.toLp 2 (Fin.init z))})
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hu : ∀ t ≥ t₀, HasDerivAt u (-∇ f (u t)) t)
    (hbdd : ∃ R : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ R) :
    IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) ∧
      ∃ x_star : EuclideanSpace ℝ (Fin n),
        ∇ f x_star = 0 ∧ Tendsto u atTop (𝓝 x_star) := by
  have hdiff : Differentiable ℝ f := hf.differentiable_one
  have hsa' : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ |
      WithLp.toLp 2 (Fin.init z) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ∧
        z (Fin.last n) = f (WithLp.toLp 2 (Fin.init z))} := by
    simpa only [mem_univ, true_and] using hsa
  have hkl : ∀ x, ∃ θ : ℝ, HasLocalLojasiewiczGradientAt f x θ := fun x ↦ by
    obtain ⟨q, _, hq⟩ := hasLocalLojasiewiczGradientAt_of_isSemialgebraic isOpen_univ
      (fun y _ ↦ hdiff y) hsa' (mem_univ x)
    exact ⟨q, hq⟩
  exact integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow hf hkl hu hbdd

private lemma contDiff_mvPolynomial_eval_ofLp {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp x) P) := by
  have hpoly : ContDiff ℝ 1 (fun y : Fin n → ℝ ↦ MvPolynomial.eval y P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simpa only [MvPolynomial.eval_C] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : Fin n → ℝ ↦ a))
    | add p q hp hq =>
      simpa only [map_add] using hp.add hq
    | mul_X p i hp =>
      simpa only [map_mul, MvPolynomial.eval_X] using
        hp.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)
  exact hpoly.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).contDiff

/-- **Polynomial specialization of gradient-flow convergence.** Every bounded gradient-flow
trajectory of a multivariate polynomial `P : MvPolynomial (Fin n) ℝ` evaluated on
`EuclideanSpace ℝ (Fin n)` has finite arc length on `(t₀, ∞)` and converges to a critical point.
-/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_mvPolynomial_gradientFlow {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hu : ∀ t ≥ t₀,
      HasDerivAt u (-∇ (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P) (u t)) t)
    (hbdd : ∃ R : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ R) :
    IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) ∧
      ∃ x_star : EuclideanSpace ℝ (Fin n),
        ∇ (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P) x_star = 0 ∧
          Tendsto u atTop (𝓝 x_star) := by
  have hkl : ∀ x, ∃ θ : ℝ,
      HasLocalLojasiewiczGradientAt (fun y ↦ MvPolynomial.eval (WithLp.ofLp y) P) x θ :=
    fun x ↦
      let ⟨q, _, hq⟩ := hasLocalLojasiewiczGradientAt_mvPolynomial P x
      ⟨q, hq⟩
  exact integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow
    (contDiff_mvPolynomial_eval_ofLp P) hkl hu hbdd

private lemma linearIsometryEquiv_gradient_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (e : F ≃ₗᵢ[ℝ] E) {f : F → ℝ} (hf : Differentiable ℝ f) (x : F) :
    e (∇ f x) = ∇ (fun z ↦ f (e.symm z)) (e x) := by
  let g : E → ℝ := fun z ↦ f (e.symm z)
  have hg_diff : DifferentiableAt ℝ g (e x) :=
    (hf (e.symm (e x))).comp (e x) e.symm.toContinuousLinearEquiv.differentiableAt
  have hfg : f = fun y ↦ g (e y) := funext fun y ↦ by simp [g]
  have hgrad_f : HasGradientAt f (e.symm (∇ g (e x))) x := by
    rw [hfg, hasGradientAt_iff_hasFDerivAt]
    have hcomp := hg_diff.hasGradientAt.hasFDerivAt.comp x
      e.toContinuousLinearEquiv.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    rw [← e.inner_map_map (e.symm (∇ g (e x))) h, e.apply_symm_apply]
    rfl
  have hfeq : ∇ f x = e.symm (∇ g (e x)) := hgrad_f.gradient
  rw [hfeq, LinearIsometryEquiv.apply_symm_apply]

/-- **Linear-isometry transfer of gradient-flow convergence.** Transfers
`integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow` across any linear isometry equivalence
`e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` onto an arbitrary complete real inner product space `F`.
-/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow_isometry {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {f : F → ℝ} (hf : ContDiff ℝ 1 f)
    (hkl : ∀ y, ∃ θ : ℝ, HasLocalLojasiewiczGradientAt (fun z ↦ f (e.symm z)) y θ)
    {u : ℝ → F} {t₀ : ℝ} (hu : ∀ t ≥ t₀, HasDerivAt u (-∇ f (u t)) t)
    (hbdd : ∃ R : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ R) :
    IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) ∧
      ∃ x_star : F, ∇ f x_star = 0 ∧ Tendsto u atTop (𝓝 x_star) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f (e.symm z)
  have hf_diff : Differentiable ℝ f := hf.differentiable_one
  have hg_contDiff : ContDiff ℝ 1 g := hf.comp e.symm.toContinuousLinearEquiv.contDiff
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e (u t)
  have hv : ∀ t ≥ t₀, HasDerivAt v (-∇ g (v t)) t := fun t ht ↦ by
    have hcomp := e.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hu t ht)
    have hgrad : e (-∇ f (u t)) = -∇ g (v t) := by
      rw [map_neg, linearIsometryEquiv_gradient_comp e hf_diff (u t)]
    dsimp only [v]
    rw [← hgrad]
    exact hcomp
  have hvbdd : ∃ R : ℝ, ∀ t ≥ t₀, ‖v t‖ ≤ R := by
    obtain ⟨R, hR⟩ := hbdd
    exact ⟨R, fun t ht ↦ by simpa only [v, e.norm_map] using hR t ht⟩
  obtain ⟨hv_int, y_star, hy_crit, hv_lim⟩ :=
    integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow hg_contDiff hkl hv hvbdd
  have hu_int : IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) := by
    refine hv_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    have h1 := (hv t ht.le).deriv
    have h2 := (hu t ht.le).deriv
    rw [h1, h2, norm_neg, norm_neg, ← linearIsometryEquiv_gradient_comp e hf_diff (u t),
      e.norm_map]
  refine ⟨hu_int, e.symm y_star, ?_, ?_⟩
  · have hgrad_eq := linearIsometryEquiv_gradient_comp e hf_diff (e.symm y_star)
    rw [e.apply_symm_apply, hy_crit] at hgrad_eq
    exact e.injective (by simp [hgrad_eq])
  · have hlim := (e.symm.continuous.tendsto y_star).comp hv_lim
    simpa only [Function.comp_def, v, e.symm_apply_apply] using hlim

/-- **Multivariate polynomial gradient-flow convergence across linear isometries.** Specializes
`integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow_isometry` to `f x = P(e x)` for a
multivariate polynomial `P : MvPolynomial (Fin n) ℝ` and linear isometry equivalence
`e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`. -/
theorem integrableOn_Ioi_norm_deriv_and_tendsto_of_mvPolynomial_isometry_gradientFlow {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin n) ℝ)
    {u : ℝ → F} {t₀ : ℝ}
    (hu : ∀ t ≥ t₀,
      HasDerivAt u (-∇ (fun x : F ↦ MvPolynomial.eval (WithLp.ofLp (e x)) P) (u t)) t)
    (hbdd : ∃ R : ℝ, ∀ t ≥ t₀, ‖u t‖ ≤ R) :
    IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi t₀) ∧
      ∃ x_star : F,
        ∇ (fun x : F ↦ MvPolynomial.eval (WithLp.ofLp (e x)) P) x_star = 0 ∧
          Tendsto u atTop (𝓝 x_star) := by
  let f : F → ℝ := fun x ↦ MvPolynomial.eval (WithLp.ofLp (e x)) P
  have hf_contDiff : ContDiff ℝ 1 f :=
    (contDiff_mvPolynomial_eval_ofLp P).comp e.toContinuousLinearEquiv.contDiff
  have hkl : ∀ y, ∃ θ : ℝ, HasLocalLojasiewiczGradientAt (fun z ↦ f (e.symm z)) y θ :=
    fun y ↦ by
      obtain ⟨q, _, hq⟩ := hasLocalLojasiewiczGradientAt_mvPolynomial P y
      refine ⟨q, ?_⟩
      simpa only [f, e.apply_symm_apply] using hq
  exact integrableOn_Ioi_norm_deriv_and_tendsto_of_gradientFlow_isometry
    e hf_contDiff hkl hu hbdd

/-- **Lyapunov ball-trapping stability near a Łojasiewicz local minimum.** Let `f` be `C^1` on
`EuclideanSpace ℝ (Fin n)` and let `x₀` be a local minimum of `f` (`f x₀ ≤ f x` on a ball around
`x₀`) at which `f` satisfies `HasLocalLojasiewiczGradientAt f x₀ θ`. For every `ε > 0`, there
exists a radius `δ > 0` such that every trajectory `u` continuous on `[0, ∞)` and solving
`u'(t) = -∇ f(u(t))` on `(0, ∞)` with `u 0 ∈ Metric.ball x₀ δ` remains inside `Metric.ball x₀ ε`
for all `t ≥ 0`. -/
theorem exists_open_ball_trapped_of_gradientFlow_localMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {θ : ℝ}
    (hkl : HasLocalLojasiewiczGradientAt f x₀ θ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : ∀ x ∈ Metric.ball x₀ r₀, f x₀ ≤ f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → EuclideanSpace ℝ (Fin n)},
      ContinuousOn u (Set.Ici 0) →
      (∀ t ∈ Set.Ioi 0, HasDerivAt u (-∇ f (u t)) t) →
      u 0 ∈ Metric.ball x₀ δ →
      ∀ t ≥ 0, u t ∈ Metric.ball x₀ ε := by
  have hf_diff : Differentiable ℝ f := hf.differentiable_one
  have hf_cont : Continuous f := hf_diff.continuous
  have hgrad_cont : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  obtain ⟨hθ_Ico, c, hc_pos, r₁, hr₁_pos, hbd⟩ := hkl
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_Ico.2
  let R : ℝ := min ε (min r₀ r₁)
  have hR_pos : 0 < R := lt_min hε (lt_min hr₀ hr₁_pos)
  let ψ : ℝ → ℝ := fun s ↦ (c / (1 - θ)) * s ^ (1 - θ)
  have hψ_lim : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have hpow : Tendsto (fun s : ℝ ↦ s ^ (1 - θ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 - θ))) :=
      (Real.continuousAt_rpow_const 0 (1 - θ) (Or.inr h1θ_pos.le)).tendsto
    rw [Real.zero_rpow h1θ_pos.ne'] at hpow
    simpa [ψ] using hpow.const_mul (c / (1 - θ))
  have hsub_lim : Tendsto (fun x ↦ ψ (f x - f x₀)) (𝓝 x₀) (𝓝 0) := by
    have hfx : Tendsto (fun x ↦ f x - f x₀) (𝓝 x₀) (𝓝 0) := by
      simpa using (hf_cont.tendsto x₀).sub_const (f x₀)
    exact hψ_lim.comp hfx
  obtain ⟨r₂, hr₂_pos, hr₂_ψ⟩ :=
    Metric.tendsto_nhds_nhds.1 hsub_lim (R / 4) (by positivity : 0 < R / 4)
  let δ : ℝ := min (R / 4) r₂
  have hδ_pos : 0 < δ := lt_min (by positivity) hr₂_pos
  refine ⟨δ, hδ_pos, fun {u} hu_cont hu_deriv hu0_mem t ht ↦ ?_⟩
  have hu0_R4 : dist (u 0) x₀ < R / 4 := lt_of_lt_of_le hu0_mem (min_le_left _ _)
  have hu0_r₂ : dist (u 0) x₀ < r₂ := lt_of_lt_of_le hu0_mem (min_le_right _ _)
  let E : ℝ → ℝ := fun s ↦ f (u s) - f x₀
  have hE_cont : ContinuousOn E (Set.Ici 0) :=
    (hf_cont.comp_continuousOn hu_cont).sub continuousOn_const
  have hE_deriv : ∀ s > 0, HasDerivAt E (-‖∇ f (u s)‖ ^ 2) s := fun s hs ↦ by
    have hcomp := (hf_diff (u s)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hu_deriv s hs)
    have h1 : HasDerivAt (fun τ ↦ f (u τ)) (-‖∇ f (u s)‖ ^ 2) s := by
      simpa only [InnerProductSpace.toDual_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq, Function.comp_def] using hcomp
    exact h1.sub_const (f x₀)
  have hE_anti : AntitoneOn E (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ -‖∇ f (u s)‖ ^ 2)
      (convex_Ici 0) hE_cont (fun s hs ↦ ?_) (fun s _ ↦ neg_nonpos.2 (sq_nonneg _))
    rw [interior_Ici] at hs
    exact (hE_deriv s hs).hasDerivWithinAt
  have hu0_r₀ : u 0 ∈ Metric.ball x₀ r₀ :=
    lt_of_lt_of_le hu0_R4 ((by linarith : R / 4 ≤ R).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hE0_nonneg : 0 ≤ E 0 := sub_nonneg.2 (hmin (u 0) hu0_r₀)
  have hψ0_nn : 0 ≤ ψ (E 0) :=
    mul_nonneg (div_pos hc_pos h1θ_pos).le (Real.rpow_nonneg hE0_nonneg _)
  have hψ0_lt : ψ (E 0) < R / 4 := by
    have hd := hr₂_ψ hu0_r₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hψ0_nn] at hd
    exact hd
  have hdu_cont_Ioi : ContinuousOn (deriv u) (Set.Ioi 0) :=
    (hgrad_cont.neg.comp_continuousOn (hu_cont.mono Ioi_subset_Ici_self)).congr fun s hs ↦
      (hu_deriv s hs).deriv
  have hstep_pos : ∀ {τ T : ℝ}, 0 < τ → τ ≤ T →
      (∀ s ∈ Set.Icc τ T, u s ∈ Metric.ball x₀ R) →
      (∀ s ∈ Set.Icc τ T, 0 < E s) →
      dist (u T) (u τ) ≤ ψ (E 0) := by
    intro τ T hτ_pos hτT hball hEpos
    have hψE_deriv : ∀ s ∈ Set.Icc τ T,
        HasDerivAt (fun ξ ↦ ψ (E ξ)) (-(c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2)) s := fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le hτ_pos hs.1
      have hEs_pos : 0 < E s := hEpos s hs
      have hψ_d : HasDerivAt ψ (c * E s ^ (-θ)) (E s) := by
        have hrp := (Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hEs_pos.ne')).const_mul
          (c / (1 - θ))
        have hcoef : c / (1 - θ) * ((1 - θ) * E s ^ (1 - θ - 1)) = c * E s ^ (-θ) := by
          have heq : (1 - θ - 1 : ℝ) = -θ := by ring
          rw [heq, ← mul_assoc, div_mul_cancel₀ _ h1θ_pos.ne']
        simpa only [ψ, hcoef] using hrp
      have hc_d := hψ_d.comp s (hE_deriv s hs_pos)
      have heq_mul : c * E s ^ (-θ) * (-‖∇ f (u s)‖ ^ 2) =
          -(c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) := by ring
      simpa only [Function.comp_def, heq_mul] using hc_d
    have hIcc_sub : Set.Icc τ T ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le hτ_pos hs.1
    have hint_du : IntervalIntegrable (deriv u) volume τ T :=
      (hdu_cont_Ioi.mono (by rw [uIcc_of_le hτT]; exact hIcc_sub)).intervalIntegrable
    have hint_du_norm : IntervalIntegrable (fun s ↦ ‖deriv u s‖) volume τ T := hint_du.norm
    have hψE_cont : ContinuousOn (fun s ↦ c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) (Set.Icc τ T) := by
      have hpow_cont : ContinuousOn (fun s ↦ E s ^ (-θ)) (Set.Icc τ T) := fun s hs ↦
        (Real.continuousAt_rpow_const (E s) (-θ)
          (Or.inl (hEpos s hs).ne')).continuousWithinAt.comp
          ((hE_cont.mono (hIcc_sub.trans Ioi_subset_Ici_self)) s hs) (mapsTo_univ _ _)
      have hgn_cont : ContinuousOn (fun s ↦ ‖∇ f (u s)‖ ^ 2) (Set.Icc τ T) :=
        ((hgrad_cont.comp_continuousOn hu_cont).norm.pow 2).mono
          (hIcc_sub.trans Ioi_subset_Ici_self)
      exact (continuousOn_const.mul hpow_cont).mul hgn_cont
    have hint_rhs :
        IntervalIntegrable (fun s ↦ c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) volume τ T :=
      (hψE_cont.mono (by rw [uIcc_of_le hτT])).intervalIntegrable
    have hmono : ∫ s in τ..T, ‖deriv u s‖ ≤
        ∫ s in τ..T, (c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on hτT hint_du_norm hint_rhs fun s hs ↦ ?_
      have hs_pos : 0 < s := hIcc_sub hs
      have hEs_pos : 0 < E s := hEpos s hs
      have hus_r₁ : u s ∈ Metric.ball x₀ r₁ := Metric.mem_ball.2 <|
        lt_of_lt_of_le (Metric.mem_ball.1 (hball s hs))
          ((min_le_right _ _).trans (min_le_right _ _))
      have hloj_s := hbd (u s) hus_r₁
      rw [show |f (u s) - f x₀| = E s from abs_of_pos hEs_pos] at hloj_s
      have hpow_inv : 1 ≤ c * E s ^ (-θ) * ‖∇ f (u s)‖ := by
        have hmul := mul_le_mul_of_nonneg_left hloj_s (Real.rpow_pos_of_pos hEs_pos (-θ)).le
        rw [← Real.rpow_add hEs_pos, neg_add_cancel, Real.rpow_zero] at hmul
        linarith [hmul]
      rw [(hu_deriv s hs_pos).deriv, norm_neg]
      calc ‖∇ f (u s)‖ = 1 * ‖∇ f (u s)‖ := (one_mul _).symm
        _ ≤ (c * E s ^ (-θ) * ‖∇ f (u s)‖) * ‖∇ f (u s)‖ :=
          mul_le_mul_of_nonneg_right hpow_inv (norm_nonneg _)
        _ = c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2 := by ring
    have hftc : ∫ s in τ..T, (c * E s ^ (-θ) * ‖∇ f (u s)‖ ^ 2) = ψ (E τ) - ψ (E T) := by
      have hneg_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hψE_deriv s (uIcc_of_le hτT ▸ hs)) hint_rhs.neg
      rw [intervalIntegral.integral_neg] at hneg_ftc
      linarith
    have hftc_u : u T - u τ = ∫ s in τ..T, deriv u s := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hint_du
      rw [uIcc_of_le hτT] at hs
      have hs_pos : 0 < s := hIcc_sub hs
      rw [(hu_deriv s hs_pos).deriv]
      exact hu_deriv s hs_pos
    have hdist_diff : dist (u T) (u τ) ≤ ∫ s in τ..T, ‖deriv u s‖ := by
      rw [dist_eq_norm, hftc_u]
      exact intervalIntegral.norm_integral_le_integral_norm hτT
    have hψ_mono : ψ (E τ) ≤ ψ (E 0) := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hEpos τ ⟨le_rfl, hτT⟩).le ?_ h1θ_pos.le)
        (div_pos hc_pos h1θ_pos).le
      exact hE_anti self_mem_Ici hτ_pos.le hτ_pos.le
    have hψT_nn : 0 ≤ ψ (E T) :=
      mul_nonneg (div_pos hc_pos h1θ_pos).le (Real.rpow_nonneg (hEpos T ⟨hτT, le_rfl⟩).le _)
    linarith [hdist_diff.trans (hmono.trans_eq hftc)]
  have hstep_open : ∀ {T₁ : ℝ}, 0 < T₁ →
      (∀ s ∈ Set.Icc 0 T₁, u s ∈ Metric.ball x₀ R) →
      (∀ s ∈ Set.Ico 0 T₁, 0 < E s) →
      dist (u T₁) (u 0) ≤ ψ (E 0) := by
    intro T₁ hT₁_pos hball hEpos
    have hlim_T₁ : ∀ τ ∈ Set.Ioo 0 T₁, dist (u T₁) (u τ) ≤ ψ (E 0) := fun τ hτ ↦ by
      have huT₁_at : ContinuousAt u T₁ := (hu_deriv T₁ hT₁_pos).continuousAt
      have hcont_dist : Tendsto (fun T' ↦ dist (u T') (u τ)) (𝓝[<] T₁) (𝓝 (dist (u T₁) (u τ))) :=
        (huT₁_at.dist continuousAt_const).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hcont_dist ?_
      filter_upwards [Ico_mem_nhdsLT hτ.2] with T' hT'
      exact hstep_pos hτ.1 hT'.1
        (fun s hs ↦ hball s ⟨hτ.1.le.trans hs.1, hs.2.trans hT'.2.le⟩)
        (fun s hs ↦ hEpos s ⟨hτ.1.le.trans hs.1, lt_of_le_of_lt hs.2 hT'.2⟩)
    have hcont_zero : Tendsto (fun τ ↦ dist (u T₁) (u τ)) (𝓝[>] 0) (𝓝 (dist (u T₁) (u 0))) := by
      have hu0_nhds : Tendsto u (𝓝[≥] 0) (𝓝 (u 0)) := hu_cont 0 self_mem_Ici
      have hu0_gt : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
        hu0_nhds.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      exact tendsto_const_nhds.dist hu0_gt
    refine le_of_tendsto hcont_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hT₁_pos] with τ hτ
    exact hlim_T₁ τ hτ
  have hbound_on_ball : ∀ {T : ℝ}, 0 ≤ T →
      (∀ s ∈ Set.Icc 0 T, u s ∈ Metric.ball x₀ R) →
      dist (u T) (u 0) ≤ ψ (E 0) := by
    intro T hT hball
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp only [dist_self]
      exact hψ0_nn
    have hE_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ E s := fun s hs ↦
      sub_nonneg.2 (hmin (u s) (Metric.mem_ball.2 <|
        lt_of_lt_of_le (Metric.mem_ball.1 (hball s hs))
          ((min_le_right _ _).trans (min_le_left _ _))))
    let Z : Set ℝ := {s ∈ Set.Icc 0 T | E s = 0}
    by_cases hZ : Z.Nonempty
    · have hZ_closed : IsClosed Z := by
        have heq : Z = Set.Icc 0 T ∩ (Set.Ici 0 ∩ E ⁻¹' {0}) := by
          ext s
          change (s ∈ Set.Icc 0 T ∧ E s = 0) ↔ s ∈ Set.Icc 0 T ∧ s ∈ Set.Ici 0 ∧ E s = 0
          simp only [Set.mem_Icc, Set.mem_Ici]
          tauto
        rw [heq]
        exact isClosed_Icc.inter (hE_cont.preimage_isClosed_of_isClosed isClosed_Ici
          isClosed_singleton)
      let T₁ : ℝ := sInf Z
      have hZ_bdd : BddBelow Z := ⟨0, fun _ hs ↦ hs.1.1⟩
      have hT₁_mem : T₁ ∈ Z := hZ_closed.csInf_mem hZ hZ_bdd
      have hE_eq0_after : ∀ s ∈ Set.Icc T₁ T, E s = 0 := fun s hs ↦
        le_antisymm (hT₁_mem.2 ▸ hE_anti hT₁_mem.1.1 (hT₁_mem.1.1.trans hs.1) hs.1)
          (hE_nn s ⟨hT₁_mem.1.1.trans hs.1, hs.2⟩)
      have hu_const_after : u T = u T₁ := by
        rcases eq_or_lt_of_le hT₁_mem.1.2 with hT₁_eq | hT₁_lt
        · rw [hT₁_eq]
        have hgrad_gt : ∀ s ∈ Set.Ioo T₁ T, ∇ f (u s) = 0 := fun s hs ↦ by
          have hs_pos : 0 < s := lt_of_le_of_lt hT₁_mem.1.1 hs.1
          have hev : E =ᶠ[𝓝 s] 0 := Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun ξ hξ ↦
            hE_eq0_after ξ ⟨hξ.1.le, hξ.2.le⟩
          have h0 : HasDerivAt E 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
          have heq := (hE_deriv s hs_pos).unique h0
          exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖∇ f (u s)‖])
        have hconst_Ioo : ∀ ε ∈ Set.Ioo T₁ T, u ε = u T := fun ε hε ↦ by
          have hgrad_end : ∇ f (u T) = 0 := by
            have hlim1 : Tendsto (fun s ↦ ∇ f (u s)) (𝓝[<] T) (𝓝 (∇ f (u T))) :=
              (hgrad_cont.continuousAt.comp (hu_deriv T hT_pos).continuousAt).mono_left
                nhdsWithin_le_nhds
            have hlim0 : Tendsto (fun s ↦ ∇ f (u s)) (𝓝[<] T) (𝓝 0) :=
              tendsto_const_nhds.congr' <|
                Filter.eventually_of_mem (Ioo_mem_nhdsLT hT₁_lt) fun s hs ↦ (hgrad_gt s hs).symm
            exact tendsto_nhds_unique hlim1 hlim0
          have hle : ‖u T - u ε‖ ≤ 0 * ‖T - ε‖ :=
            Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (s := Set.Icc ε T)
              (fun s hs ↦ (hu_deriv s (lt_of_le_of_lt hT₁_mem.1.1
                (lt_of_lt_of_le hε.1 hs.1))).hasDerivWithinAt)
              (fun s hs ↦ by
                rcases eq_or_lt_of_le hs.2 with rfl | hsT
                · rw [hgrad_end, neg_zero, norm_zero]
                · rw [hgrad_gt s ⟨lt_of_lt_of_le hε.1 hs.1, hsT⟩, neg_zero, norm_zero])
              (convex_Icc ε T) ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩
          rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
          exact hle.symm
        have hlim_u : Tendsto u (𝓝[>] T₁) (𝓝 (u T₁)) :=
          (hu_cont T₁ hT₁_mem.1.1).mono (Ioi_subset_Ici hT₁_mem.1.1)
        have hlim_const : Tendsto u (𝓝[>] T₁) (𝓝 (u T)) :=
          tendsto_const_nhds.congr' <|
            Filter.eventually_of_mem (Ioo_mem_nhdsGT hT₁_lt) fun ε hε ↦ (hconst_Ioo ε hε).symm
        exact tendsto_nhds_unique hlim_const hlim_u
      rw [hu_const_after]
      rcases eq_or_lt_of_le hT₁_mem.1.1 with hT₁_zero | hT₁_pos
      · rw [← hT₁_zero, dist_self]
        exact hψ0_nn
      exact hstep_open hT₁_pos (fun s hs ↦ hball s ⟨hs.1, hs.2.trans hT₁_mem.1.2⟩) fun s hs ↦ by
        refine lt_of_le_of_ne (hE_nn s ⟨hs.1, hs.2.le.trans hT₁_mem.1.2⟩) fun h0 ↦ ?_
        have hsZ : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans hT₁_mem.1.2⟩, h0.symm⟩
        exact absurd (csInf_le hZ_bdd hsZ) hs.2.not_ge
    · exact hstep_open hT_pos hball fun s hs ↦
        lt_of_le_of_ne (hE_nn s ⟨hs.1, hs.2.le⟩) fun h0 ↦
          hZ ⟨s, ⟨hs.1, hs.2.le⟩, h0.symm⟩
  let B : Set ℝ := {s ∈ Set.Ici 0 | R / 2 ≤ dist (u s) x₀}
  have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1⟩
  have hB_closed : IsClosed B := by
    have hdist_cont : ContinuousOn (fun s ↦ dist (u s) x₀) (Set.Ici 0) :=
      fun s hs ↦ (hu_cont s hs).dist continuousWithinAt_const
    exact hdist_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hB_empty : B = ∅ := by
    by_contra hB_ne'
    have hB_ne : B.Nonempty := Set.ne_empty_iff_nonempty.1 hB_ne'
    let T : ℝ := sInf B
    have hT_mem : T ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have h0_not : (0 : ℝ) ∉ B := fun h0B ↦ by linarith [h0B.2, hu0_R4]
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h ↦ h0_not (h ▸ hT_mem)
    have hball_lt : ∀ s ∈ Set.Ico 0 T, dist (u s) x₀ < R / 2 := fun s hs ↦ by
      by_contra! hge
      have hsB : s ∈ B := ⟨hs.1, hge⟩
      exact absurd (csInf_le hB_bdd hsB) hs.2.not_ge
    have hdist_T : dist (u T) x₀ ≤ R / 2 := by
      have hlim_dist : Tendsto (fun s ↦ dist (u s) x₀) (𝓝[<] T) (𝓝 (dist (u T) x₀)) :=
        ((hu_deriv T hT_pos).continuousAt.dist continuousAt_const).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim_dist ?_
      filter_upwards [Ico_mem_nhdsLT hT_pos] with s hs
      exact (hball_lt s hs).le
    have hball_T : ∀ s ∈ Set.Icc 0 T, u s ∈ Metric.ball x₀ R := fun s hs ↦ by
      rw [Metric.mem_ball]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hdist_T.trans_lt (half_lt_self hR_pos)
      · exact (hball_lt s ⟨hs.1, hlt⟩).trans (half_lt_self hR_pos)
    have hlen := hbound_on_ball hT_pos.le hball_T
    have hcontra : dist (u T) x₀ < R / 2 :=
      (dist_triangle (u T) (u 0) x₀).trans_lt (by linarith [hlen, hu0_R4, hψ0_lt])
    exact hT_mem.2.not_gt hcontra
  have ht_not : t ∉ B := by rw [hB_empty]; exact notMem_empty t
  have hlt : dist (u t) x₀ < R / 2 := by
    by_contra! hge
    exact ht_not ⟨ht, hge⟩
  exact Metric.mem_ball.2 (lt_of_lt_of_le (hlt.trans (half_lt_self hR_pos)) (min_le_left _ _))

/-- **Lyapunov ball-trapping stability for multivariate polynomial pullbacks across linear
isometries.** Let `e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` be a linear isometry equivalence and
`P : MvPolynomial (Fin n) ℝ` a multivariate polynomial whose pullback
`f x = MvPolynomial.eval (WithLp.ofLp (e x)) P` attains a local minimum at `x₀ ∈ F` on
`Metric.ball x₀ r₀` (`r₀ > 0`). For every `ε > 0`, there exists `δ > 0` such that every
gradient-flow trajectory `u` continuous on `[0, ∞)` solving `u'(t) = -∇ f(u(t))` on `(0, ∞)` with
`u 0 ∈ Metric.ball x₀ δ` remains inside `Metric.ball x₀ ε` for all `t ≥ 0`. -/
theorem exists_open_ball_trapped_of_mvPolynomial_isometry_gradientFlow_localMin {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin n) ℝ)
    {x₀ : F} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmin : ∀ x ∈ Metric.ball x₀ r₀,
      MvPolynomial.eval (WithLp.ofLp (e x₀)) P ≤ MvPolynomial.eval (WithLp.ofLp (e x)) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → F},
      ContinuousOn u (Set.Ici 0) →
      (∀ t ∈ Set.Ioi 0,
        HasDerivAt u (-∇ (fun x : F ↦ MvPolynomial.eval (WithLp.ofLp (e x)) P) (u t)) t) →
      u 0 ∈ Metric.ball x₀ δ →
      ∀ t ≥ 0, u t ∈ Metric.ball x₀ ε := by
  let f : F → ℝ := fun x ↦ MvPolynomial.eval (WithLp.ofLp (e x)) P
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ MvPolynomial.eval (WithLp.ofLp y) P
  have hf_diff : Differentiable ℝ f :=
    ((contDiff_mvPolynomial_eval_ofLp P).comp e.toContinuousLinearEquiv.contDiff).differentiable_one
  obtain ⟨q, _, hkl⟩ := hasLocalLojasiewiczGradientAt_mvPolynomial P (e x₀)
  have hg_min : ∀ y ∈ Metric.ball (e x₀) r₀, g (e x₀) ≤ g y := fun y hy ↦ by
    have hx : e.symm y ∈ Metric.ball x₀ r₀ := by
      rw [Metric.mem_ball, ← e.dist_map, e.apply_symm_apply]
      exact hy
    simpa only [g, e.apply_symm_apply] using hmin (e.symm y) hx
  obtain ⟨δ, hδ_pos, htrap⟩ := exists_open_ball_trapped_of_gradientFlow_localMin
    (contDiff_mvPolynomial_eval_ofLp P) hkl hr₀ hg_min hε
  refine ⟨δ, hδ_pos, fun {u} hu_cont hu_deriv hu0 t ht ↦ ?_⟩
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ e (u s)
  have hv_cont : ContinuousOn v (Set.Ici 0) := e.continuous.comp_continuousOn hu_cont
  have hv_deriv : ∀ s ∈ Set.Ioi 0, HasDerivAt v (-∇ g (v s)) s := fun s hs ↦ by
    have hcomp := e.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s (hu_deriv s hs)
    have hgrad : e (-∇ f (u s)) = -∇ g (v s) := by
      rw [map_neg, linearIsometryEquiv_gradient_comp e hf_diff (u s)]
      simp only [g, f, e.apply_symm_apply, v]
    dsimp only [v]
    rw [← hgrad]
    exact hcomp
  have hv0 : v 0 ∈ Metric.ball (e x₀) δ := by
    simpa only [Metric.mem_ball, v, e.dist_map] using hu0
  have hvt := htrap hv_cont hv_deriv hv0 t ht
  simpa only [Metric.mem_ball, v, e.dist_map] using hvt

end GradientFlowConvergence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma hasGradientAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x :=
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  have hfun : (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) :
      EuclideanSpace ℝ (Fin n) → ℝ) = fun v ↦ v i :=
    funext fun v ↦ by simp [EuclideanSpace.inner_single_left]
  rw [hfun] at hlin
  refine hlin.congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_single_left]

private lemma hasGradientAt_comp_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' x : E} {g : ℝ → ℝ} {g' : ℝ}
    (hf : HasGradientAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasGradientAt (fun v ↦ g (f v)) (g' • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  rw [map_smul]
  exact hg.comp_hasFDerivAt x hf

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun v ↦ f v + g v) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add]
  exact hf.add hg

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun v ↦ c * f v) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  rw [map_smul]
  exact hf.const_smul c

private lemma hasGradientAt_quarticSplit (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 4)
      !₂[2 * x 0, 4 * x 1 ^ 3] x := by
  have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    exact hasGradientAt_comp_hasDerivAt (hasGradientAt_coord 0 x) hd
  have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 4)
      ((4 * x 1 ^ 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 4) (4 * x 1 ^ 3) (x 1) := by
      simpa using hasDerivAt_pow 4 (x 1)
    exact hasGradientAt_comp_hasDerivAt (hasGradientAt_coord 1 x) hd
  have heq : (2 * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (4 * x 1 ^ 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
      !₂[2 * x 0, 4 * x 1 ^ 3] := by
    ext i
    fin_cases i <;> simp
  exact heq ▸ hasGradientAt_add h0 h1

/-- **Positive sharp-exponent polynomial witness:** on `EuclideanSpace ℝ (Fin 2)`, the polynomial
`x ↦ x 0 ^ 2 + x 1 ^ 4` satisfies `HasLocalLojasiewiczGradientAt` at `0` with exponent
`θ = 3 / 4`. -/
theorem hasLocalLojasiewiczGradientAt_quarticSplit_zero :
    HasLocalLojasiewiczGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 4)
      0 (3 / 4) := by
  refine ⟨⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx0_le : |x 0| ≤ 1 :=
    (by simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans hx.le
  have hx1_le : |x 1| ≤ 1 :=
    (by simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans hx.le
  have hu_le : x 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  have hv_le : x 1 ^ 2 ≤ 1 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
  have hgrad : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 4) x =
      !₂[2 * x 0, 4 * x 1 ^ 3] := (hasGradientAt_quarticSplit x).gradient
  have hgrad_sq : ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 4) x‖ ^ 2 =
      4 * x 0 ^ 2 + 16 * x 1 ^ 6 := by
    rw [hgrad, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hf_nn : 0 ≤ x 0 ^ 2 + x 1 ^ 4 := by positivity
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero, one_mul]
  rw [abs_of_nonneg hf_nn]
  have hpow_lhs : ((x 0 ^ 2 + x 1 ^ 4) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (x 0 ^ 2 + x 1 ^ 4) ^ 3 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hf_nn,
      show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hpow_rhs : ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 4) x‖ ^ (4 : ℕ) =
      (4 * x 0 ^ 2 + 16 * x 1 ^ 6) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hgrad_sq]
  have halg : (x 0 ^ 2 + x 1 ^ 4) ^ 3 ≤ (4 * x 0 ^ 2 + 16 * x 1 ^ 6) ^ 2 := by
    set u : ℝ := x 0 ^ 2
    set v : ℝ := x 1 ^ 2
    have hu_nn : 0 ≤ u := sq_nonneg _
    have hv_nn : 0 ≤ v := sq_nonneg _
    have hcube : (u + v ^ 2) ^ 3 ≤ 4 * (u ^ 3 + (v ^ 2) ^ 3) := by
      nlinarith [mul_nonneg (show 0 ≤ u + v ^ 2 by positivity) (sq_nonneg (u - v ^ 2))]
    have hu3_le : u ^ 3 ≤ u ^ 2 := by nlinarith
    have hv6_le : (v ^ 2) ^ 3 = v ^ 6 := by ring
    have h4 : 4 * (u ^ 3 + (v ^ 2) ^ 3) ≤ 4 * u ^ 2 + 4 * v ^ 6 := by linarith
    have hsq : 4 * u ^ 2 + 4 * v ^ 6 ≤ (4 * u + 16 * v ^ 3) ^ 2 := by
      nlinarith [mul_nonneg hu_nn (pow_nonneg hv_nn 3)]
    have hx1_6 : x 1 ^ 6 = v ^ 3 := by dsimp [v]; ring
    have hx1_4 : x 1 ^ 4 = v ^ 2 := by dsimp [v]; ring
    rw [hx1_4, hx1_6]
    exact hcube.trans (h4.trans hsq)
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hf_nn _) (norm_nonneg _)
    (by decide : (4 : ℕ) ≠ 0), hpow_lhs, hpow_rhs]
  exact halg

/-- **Negative sharp-exponent polynomial witness:** `x ↦ x 0 ^ 2 + x 1 ^ 4` fails
`HasLocalLojasiewiczGradientAt` at `0` for every exponent `θ < 3 / 4`. -/
theorem not_hasLocalLojasiewiczGradientAt_quarticSplit_zero_of_lt {θ : ℝ} (hθ : θ < 3 / 4) :
    ¬ HasLocalLojasiewiczGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 4)
      0 θ := by
  rintro ⟨_, c, hc_pos, δ, hδ_pos, hbd⟩
  have hα_pos : 0 < 3 - 4 * θ := by linarith
  have hlim : Tendsto (fun y : ℝ ↦ (4 * c) * y ^ (3 - 4 * θ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y ^ (3 - 4 * θ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (3 - 4 * θ))) :=
      ((Real.continuousAt_rpow_const 0 (3 - 4 * θ) (Or.inr hα_pos.le)).tendsto).mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hα_pos.ne'] at h0
    simpa using h0.const_mul (4 * c)
  have hev_oo : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ_pos
  obtain ⟨y, ⟨hy_pos, hy_lt_δ⟩, hy_small⟩ :=
    (hev_oo.and (hlim.eventually (Iio_mem_nhds one_pos))).exists
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, y]
  have hx_norm : ‖x‖ = y := by
    rw [← Real.sqrt_sq hy_pos.le, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x]
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [Metric.mem_ball, dist_zero_right, hx_norm]
    exact hy_lt_δ
  have hgrad_x : ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 4) x =
      !₂[0, 4 * y ^ 3] := by
    simpa [x] using (hasGradientAt_quarticSplit x).gradient
  have hgrad_norm : ‖∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 4) x‖ = 4 * y ^ 3 := by
    rw [hgrad_x, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 * y ^ 3), Real.sqrt_sq (by positivity)]
  have hineq := hbd x hx_ball
  have hfx_eq : x 0 ^ 2 + x 1 ^ 4 - ((0 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
      (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 4) = y ^ 4 := by
    simp [x]
  rw [hfx_eq, abs_of_pos (pow_pos hy_pos 4), hgrad_norm, ← Real.rpow_natCast y 4,
    ← Real.rpow_mul hy_pos.le, Nat.cast_ofNat] at hineq
  have hrhs : c * (4 * y ^ 3) = (4 * c * y ^ (3 - 4 * θ)) * y ^ ((4 : ℝ) * θ) := by
    rw [mul_assoc (4 * c), ← Real.rpow_add hy_pos, show 3 - 4 * θ + 4 * θ = (3 : ℕ) by ring,
      Real.rpow_natCast]
    ring
  rw [hrhs] at hineq
  have hpow_pos : 0 < y ^ ((4 : ℝ) * θ) := Real.rpow_pos_of_pos hy_pos _
  have h1 : 1 ≤ 4 * c * y ^ (3 - 4 * θ) := le_of_mul_le_mul_right (by simpa using hineq) hpow_pos
  exact hy_small.not_ge h1

private lemma hasGradientAt_anisotropicQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + 2 * y 1 ^ 2))
      !₂[x 0, 2 * x 1] x := by
  have h0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    exact hasGradientAt_comp_hasDerivAt (hasGradientAt_coord 0 x) hd
  have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 1 ^ 2)
      ((2 : ℝ) • ((2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact hasGradientAt_const_mul 2 (hasGradientAt_comp_hasDerivAt (hasGradientAt_coord 1 x) hd)
  have hsum := hasGradientAt_const_mul (1 / 2 : ℝ) (hasGradientAt_add h0 h1)
  have heq : (1 / 2 : ℝ) • ((2 * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 : ℝ) • ((2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      !₂[x 0, 2 * x 1] := by
    ext i
    fin_cases i <;> simp
  exact heq ▸ hsum

/-- **Explicit finite-arc-length gradient-flow convergence witness:** for the strictly convex
quadratic `f x = (1 / 2) * (x 0 ^ 2 + 2 * x 1 ^ 2)` on `EuclideanSpace ℝ (Fin 2)`, the trajectory
`u t = !₂[x₀ 0 * exp (-t), x₀ 1 * exp (-2 * t)]` solves `u'(t) = -∇ f (u t)`, has integrable
speed on `(0, ∞)` with arc length bounded by `|x₀ 0| + |x₀ 1|`, and converges to the critical
point `0`. -/
theorem anisotropicQuadFlow_gradientFlow_convergence_witness
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ !₂[x₀ 0 * Real.exp (-s), x₀ 1 * Real.exp (-2 * s)])
      (-∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2))
        (!₂[x₀ 0 * Real.exp (-t), x₀ 1 * Real.exp (-2 * t)])) t) ∧
      IntegrableOn
        (fun t ↦ ‖deriv (fun s : ℝ ↦ !₂[x₀ 0 * Real.exp (-s), x₀ 1 * Real.exp (-2 * s)]) t‖)
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0,
        ‖deriv (fun s : ℝ ↦ !₂[x₀ 0 * Real.exp (-s), x₀ 1 * Real.exp (-2 * s)]) t‖ ≤
          |x₀ 0| + |x₀ 1| ∧
      Tendsto (fun t : ℝ ↦ !₂[x₀ 0 * Real.exp (-t), x₀ 1 * Real.exp (-2 * t)]) atTop (𝓝 0) ∧
      ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)) 0 = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)
  let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ !₂[x₀ 0 * Real.exp (-s), x₀ 1 * Real.exp (-2 * s)]
  have hode : ∀ t : ℝ, HasDerivAt u (-∇ f (u t)) t := fun t ↦ by
    have hd0 : HasDerivAt (fun s : ℝ ↦ x₀ 0 * Real.exp (-s)) (-(x₀ 0 * Real.exp (-t))) t := by
      have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).const_mul (x₀ 0)
      simpa only [Function.comp_def, mul_neg, mul_one] using h1
    have hd1 : HasDerivAt (fun s : ℝ ↦ x₀ 1 * Real.exp (-2 * s))
        (-(2 * (x₀ 1 * Real.exp (-2 * t)))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      have h1 := ((Real.hasDerivAt_exp (-2 * t)).comp t hlin).const_mul (x₀ 1)
      simpa only [Function.comp_def, mul_neg, show x₀ 1 * -(Real.exp (-2 * t) * 2) =
        -(2 * (x₀ 1 * Real.exp (-2 * t))) by ring] using h1
    have hpi : HasDerivAt (fun s : ℝ ↦ ![x₀ 0 * Real.exp (-s), x₀ 1 * Real.exp (-2 * s)])
        ![-(x₀ 0 * Real.exp (-t)), -(2 * (x₀ 1 * Real.exp (-2 * t)))] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hd0
      · exact hd1
    have h0 := (PiLp.hasFDerivAt_toLp 2
      ![x₀ 0 * Real.exp (-t), x₀ 1 * Real.exp (-2 * t)]).comp_hasDerivAt t hpi
    have hgrad_ut :
        -∇ f (u t) = !₂[-(x₀ 0 * Real.exp (-t)), -(2 * (x₀ 1 * Real.exp (-2 * t)))] := by
      rw [(hasGradientAt_anisotropicQuad (u t)).gradient]
      ext i
      fin_cases i <;> simp [u]
    rw [hgrad_ut]
    dsimp only [u]
    convert h0 using 1 <;> rfl
  have hnorm_le : ∀ t : ℝ, ‖deriv u t‖ ≤
      |x₀ 0| * Real.exp (-t) + |x₀ 1| * (2 * Real.exp (-2 * t)) := fun t ↦ by
    have hdu : deriv u t = -∇ f (u t) := (hode t).deriv
    rw [hdu, (hasGradientAt_anisotropicQuad (u t)).gradient, norm_neg]
    have hnorm_sq : ‖!₂[(u t) 0, 2 * (u t) 1]‖ ^ 2 ≤
        (|x₀ 0| * Real.exp (-t) + |x₀ 1| * (2 * Real.exp (-2 * t))) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1 : (x₀ 0 * Real.exp (-t)) ^ 2 = (|x₀ 0| * Real.exp (-t)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
      have h2 : (2 * (x₀ 1 * Real.exp (-2 * t))) ^ 2 =
          (|x₀ 1| * (2 * Real.exp (-2 * t))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
      rw [h1, h2]
      have ha : 0 ≤ |x₀ 0| * Real.exp (-t) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      have hb : 0 ≤ |x₀ 1| * (2 * Real.exp (-2 * t)) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (Real.exp_pos _).le)
      nlinarith [mul_nonneg ha hb]
    have h1 := Real.sqrt_le_sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  have hexp1_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi (0 : ℝ) one_pos
  have hexp2_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi (0 : ℝ) two_pos
  have hmaj_int : IntegrableOn
      (fun t : ℝ ↦ |x₀ 0| * Real.exp (-t) + |x₀ 1| * (2 * Real.exp (-2 * t))) (Set.Ioi 0) :=
    (hexp1_int.const_mul |x₀ 0|).add ((hexp2_int.const_mul 2).const_mul |x₀ 1|)
  have hdu_cont : Continuous (fun t ↦ ‖deriv u t‖) := by
    have hgrad_cont : Continuous (fun t ↦ ‖∇ f (u t)‖) := by
      have hu_cont : Continuous u := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
        refine continuous_pi fun i ↦ ?_
        fin_cases i <;> dsimp <;> fun_prop
      have hgf : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ f x = !₂[x 0, 2 * x 1] :=
        fun x ↦ (hasGradientAt_anisotropicQuad x).gradient
      simp_rw [hgf]
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_).norm
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hu_cont
      · exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hu_cont)
    exact hgrad_cont.congr fun t ↦ by rw [(hode t).deriv, norm_neg]
  have hint : IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Ioi 0) := by
    refine hmaj_int.mono' hdu_cont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hnorm_le t
  have hint_exp1_val : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
      fun t _ ↦ by
        have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).fun_neg
        simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using h1
    have hlim : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hexp1_int hlim
    simpa using hval
  have hint_exp2_val : ∫ t in Set.Ioi (0 : ℝ), 2 * Real.exp (-2 * t) = 1 := by
    have hd : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      have h1 := ((Real.hasDerivAt_exp (-2 * t)).comp t hlin).fun_neg
      simpa only [Function.comp_def,
        show -(Real.exp (-2 * t) * -2) = 2 * Real.exp (-2 * t) by ring] using h1
    have hlim2 : Tendsto (fun s : ℝ ↦ -2 * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
    have hlim : Tendsto (fun s : ℝ ↦ -Real.exp (-2 * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlim2).neg
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hexp2_int.const_mul 2) hlim
    simpa using hval
  have hint_le : ∫ t in Set.Ioi 0, ‖deriv u t‖ ≤ |x₀ 0| + |x₀ 1| := by
    have hmono : ∫ t in Set.Ioi 0, ‖deriv u t‖ ≤
        ∫ t in Set.Ioi 0, (|x₀ 0| * Real.exp (-t) + |x₀ 1| * (2 * Real.exp (-2 * t))) :=
      setIntegral_mono_on hint hmaj_int measurableSet_Ioi fun t _ ↦ hnorm_le t
    have hadd : ∫ t in Set.Ioi 0,
        (|x₀ 0| * Real.exp (-t) + |x₀ 1| * (2 * Real.exp (-2 * t))) = |x₀ 0| + |x₀ 1| := by
      rw [integral_add (hexp1_int.const_mul |x₀ 0|) ((hexp2_int.const_mul 2).const_mul |x₀ 1|),
        integral_const_mul, integral_const_mul, hint_exp1_val, hint_exp2_val, mul_one, mul_one]
    exact hmono.trans_eq hadd
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ x₀ 0 * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (x₀ 0)
    have h1 : Tendsto (fun t : ℝ ↦ x₀ 1 * Real.exp (-2 * t)) atTop (𝓝 0) := by
      have hlim2 : Tendsto (fun s : ℝ ↦ -2 * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlim2).const_mul (x₀ 1)
    have hpi : Tendsto (fun t : ℝ ↦ ![x₀ 0 * Real.exp (-t), x₀ 1 * Real.exp (-2 * t)])
        atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa using h0
      · simpa [neg_mul] using h1
    have hcomp := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto 0).comp hpi
    dsimp only [u]
    simpa only [Function.comp_def, WithLp.toLp_zero] using hcomp
  have hgrad0 : ∇ f 0 = 0 := by
    rw [(hasGradientAt_anisotropicQuad 0).gradient]
    ext i
    fin_cases i <;> simp
  exact ⟨hode, hint, hint_le, hu_lim, hgrad0⟩

end Witnesses

end EuclideanSpace

namespace Real

/-- **Multivariate flat smooth counterexample:** `x ↦ Real.cauchyFlatExp (x 0)` on
`EuclideanSpace ℝ (Fin 1)` fails `EuclideanSpace.HasLocalLojasiewiczGradientAt` at `0` for every
exponent `θ : ℝ`. -/
theorem not_hasLocalLojasiewiczGradientAt_cauchyFlatExp_zero_pi (θ : ℝ) :
    ¬ EuclideanSpace.HasLocalLojasiewiczGradientAt
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cauchyFlatExp (x 0)) 0 θ := by
  intro h
  obtain ⟨hθ_Ico, c, hc_pos, δ, hδ_pos, hbd⟩ := h
  refine Real.not_hasLocalLojasiewiczGradientAt_cauchyFlatExp_zero θ ?_
  refine ⟨hθ_Ico, c, hc_pos, δ, hδ_pos, fun y hy ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := !₂[y]
  have hx_norm : ‖x‖ = |y| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [x, Real.sqrt_sq_eq_abs]
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := by
    rw [Metric.mem_ball, dist_zero_right, hx_norm, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hgrad_x : ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.cauchyFlatExp (z 0)) x =
      !₂[deriv Real.cauchyFlatExp y] := by
    apply HasGradientAt.gradient
    have hcoord : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hlin : HasFDerivAt (innerSL ℝ
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
          (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x :=
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt
      have hfun : (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 1) → ℝ) = fun z ↦ z 0 :=
        funext fun z ↦ by simp [EuclideanSpace.inner_single_left]
      rw [hfun] at hlin
      refine hlin.congr_fderiv ?_
      ext v
      simp [EuclideanSpace.inner_single_left]
    have hd : HasDerivAt Real.cauchyFlatExp (deriv Real.cauchyFlatExp y) (x 0) :=
      (Real.differentiable_cauchyFlatExp y).hasDerivAt
    have hcomp : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.cauchyFlatExp (z 0))
        (deriv Real.cauchyFlatExp y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hcoord ⊢
      rw [map_smul]
      exact hd.comp_hasFDerivAt x hcoord
    have heq : deriv Real.cauchyFlatExp y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
        !₂[deriv Real.cauchyFlatExp y] := by
      ext i
      fin_cases i
      simp
    exact heq ▸ hcomp
  have hgrad_norm : ‖∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.cauchyFlatExp (z 0)) x‖ =
      |deriv Real.cauchyFlatExp y| := by
    rw [hgrad_x, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  have hineq := hbd x hx_ball
  simpa only [x, Matrix.cons_val_zero, PiLp.zero_apply, hgrad_norm] using hineq

end Real

namespace FirstOrder.Language

open FirstOrder

/-- **Non-o-minimality witness for `ℝ` expanded by `sin`:** the set
`{x : Fin 1 → ℝ | Real.sin (Real.pi * x 0) = 0}` is definable in
`realExpansion Real.sinFunctionFamily`, its image `{t : ℝ | Real.sin (Real.pi * t) = 0} = ℤ` is
not a finite union of points and open intervals, and `realExpansion Real.sinFunctionFamily` is not
o-minimal on `ℝ`. -/
theorem not_isOMinimal_realOrderSinZero_witness :
    (Set.univ : Set ℝ).Definable (realExpansion Real.sinFunctionFamily)
        {x : Fin 1 → ℝ | Real.sin (Real.pi * x 0) = 0} ∧
      ¬ ({t : ℝ | Real.sin (Real.pi * t) = 0}).IsFiniteUnionOfPointsAndIntervals ∧
      ¬ (realExpansion Real.sinFunctionFamily).IsOMinimal ℝ := by
  have hterm : IsTermFun Real.sinFunctionFamily (fun x : Fin 1 → ℝ ↦ Real.sin (Real.pi * x 0)) :=
    IsTermFun.apply Real.sinUnaryFun Real.sinUnaryFun_mem_sinFunctionFamily
      ![fun x ↦ Real.pi * x 0] fun j ↦ by
        fin_cases j
        exact (IsTermFun.const Real.pi).mul (IsTermFun.proj 0)
  have hqf : IsQFDefinableIn Real.sinFunctionFamily
      {x : Fin 1 → ℝ | Real.sin (Real.pi * x 0) = 0} :=
    IsQFDefinableIn.eqLocus hterm IsTermFun.zero
  have hdef : (Set.univ : Set ℝ).Definable (realExpansion Real.sinFunctionFamily)
      {x : Fin 1 → ℝ | Real.sin (Real.pi * x 0) = 0} :=
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (Set.univ : Set ℝ)).mpr hqf).definable
  have hrange : {t : ℝ | Real.sin (Real.pi * t) = 0} = Set.range ((↑) : ℤ → ℝ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_range, Real.sin_eq_zero_iff]
    exact ⟨fun ⟨k, hk⟩ ↦
        ⟨k, mul_left_cancel₀ Real.pi_ne_zero ((mul_comm (k : ℝ) Real.pi).symm.trans hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, mul_comm]⟩⟩
  have hinf : ({t : ℝ | Real.sin (Real.pi * t) = 0}).Infinite := by
    rw [hrange]
    exact Set.infinite_range_of_injective Int.cast_injective
  have hnot_fupi : ¬ ({t : ℝ | Real.sin (Real.pi * t) = 0}).IsFiniteUnionOfPointsAndIntervals := by
    intro hfin
    obtain ⟨u, v, huv, hsub⟩ := hfin.infinite_iff_exists_Ioo_subset.mp hinf
    obtain ⟨x, hx⟩ := exists_between huv
    obtain ⟨z, hxz, hzv⟩ := exists_between hx.2
    have hx_mem : x ∈ Set.range ((↑) : ℤ → ℝ) := hrange ▸ hsub hx
    have hz_mem : z ∈ Set.range ((↑) : ℤ → ℝ) := hrange ▸ hsub ⟨hx.1.trans hxz, hzv⟩
    obtain ⟨k, rfl⟩ := hx_mem
    obtain ⟨m, rfl⟩ := hz_mem
    have hkm : k < m := Int.cast_lt.mp hxz
    have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkm
    have hmid_mem : (k : ℝ) + 1 / 2 ∈ Set.Ioo u v :=
      ⟨hx.1.trans (by linarith), (by linarith : (k : ℝ) + 1 / 2 < (m : ℝ)).trans hzv⟩
    obtain ⟨r, hr⟩ : (k : ℝ) + 1 / 2 ∈ Set.range ((↑) : ℤ → ℝ) := hrange ▸ hsub hmid_mem
    have h2z : 2 * r = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * r : ℝ) = 2 * k + 1)
    omega
  exact ⟨hdef, hnot_fupi, not_isOMinimal_realExpansion_sin⟩

end FirstOrder.Language

end

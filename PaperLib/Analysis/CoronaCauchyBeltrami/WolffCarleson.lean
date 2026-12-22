/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Carleson Embedding for Wolff's Proof of the Corona Theorem

This file proves the Carleson measure embedding used in Wolff's `H¹₀`-duality proof of
Carleson's corona theorem on the open unit disc `𝔻 = Metric.ball (0 : ℂ) 1`.

Given a holomorphic function `f` on a disc `ball 0 R` (`1 < R`) bounded by `1` on `closedBall 0 1`:

1. **Green–Carleson energy bound**: `∫_𝔻 ‖f' z‖² (1 - ‖z‖²) dA ≤ π`, and by Möbius invariance,
   the weighted measure `dμ_f = ‖f' z‖² (1 - ‖z‖²) dA` satisfies the Carleson sector bound
   `μ_f(S(θ₀, h)) ≤ 9 π h` for every Carleson box `S(θ₀, h)`.
2. **Dyadic Poisson–maximal domination**: on the outer annulus `1/2 ≤ ‖z‖ < 1`, the Poisson
   integral of `√‖q‖` is pointwise dominated by `400 · M(g̃)(θ₀)` for every `θ₀` in the boundary
   arc `closedBall (arg z) (1 - ‖z‖)`.
3. **Vitali covering + layer-cake + strong `L²` maximal inequality**: combining the sector
   estimate with the subharmonicity `√‖q z‖ ≤ P(√‖q‖)(z)` from `WolffGreen` yields the global
   Carleson embedding
   $$\iint_{\mathbb{D}} \|f'(z)\|^2 \|q(z)\| \log\frac{1}{\|z\|}\, dA(z)
     \le K \cdot \mathrm{circleAverage}\ \|q\|\ 0\ 1$$
   for a universal constant `K = wolffCarlesonConst > 0`.
-/

namespace Complex

open MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Laplacian

/-! ### Part 1: Green energy and Möbius-invariant Carleson measure estimates -/

/-- For `g` holomorphic on `ball 0 R` (`1 < R`) with `‖g‖ ≤ 1` on `closedBall 0 1`,
$$\iint_{\mathbb{D}} \|g'(z)\|^2 (1 - \|z\|^2)\, dA(z) \le \pi.$$ -/
private theorem integral_norm_deriv_sq_mul_one_sub_norm_sq_le {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    (∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ≤ π := by
  have han : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := hg.analyticOnNhd isOpen_ball
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hu_cd : ContDiffOn ℝ 2 (fun w ↦ ‖g w‖ ^ 2) (ball (0 : ℂ) R) := by
    intro w hw
    have hg_cd : ContDiffAt ℝ 2 g w := (han w hw).contDiffAt.restrict_scalars ℝ
    have hre : (fun y ↦ ‖g y‖ ^ 2) = fun y ↦ Complex.reCLM (g y * conj (g y)) := by
      funext y
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre]
    exact (Complex.reCLM.contDiff.contDiffAt.comp w
      (hg_cd.mul (Complex.conjCLE.contDiff.contDiffAt.comp w hg_cd))).contDiffWithinAt
  have hgreen := integral_laplacian_mul_log_inv_eq hR hu_cd
  simp only [smul_eq_mul] at hgreen
  have hdg_cl : ContinuousOn (fun z ↦ ‖deriv g z‖ ^ 2) (closedBall (0 : ℂ) 1) :=
    ((han.deriv.continuousOn.mono hcl).norm).pow 2
  have hint_lhs : IntegrableOn (fun z ↦ ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2)) (ball (0 : ℂ) 1) := by
    have hcont : ContinuousOn (fun z ↦ ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2)) (closedBall (0 : ℂ) 1) :=
      hdg_cl.mul (continuousOn_const.sub (continuous_norm.continuousOn.pow 2))
    exact (hcont.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
      ball_subset_closedBall
  have hint_rhs : IntegrableOn (fun z ↦ ‖deriv g z‖ ^ 2 * (2 * Real.log (1 / ‖z‖)))
      (ball (0 : ℂ) 1) := by
    have h1 := integrableOn_log_inv_norm_smul_of_continuousOn
      (g := fun z ↦ 2 * ‖deriv g z‖ ^ 2) (continuousOn_const.mul hdg_cl)
    refine h1.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    simp only [smul_eq_mul]; ring
  have hne0_ae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), z ≠ 0 := by
    exact ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hmono : (∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ≤
      ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 * (2 * Real.log (1 / ‖z‖)) := by
    refine setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_
    filter_upwards [hne0_ae, ae_restrict_mem measurableSet_ball] with z hz0 _
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlog : Real.log (‖z‖ ^ 2) ≤ ‖z‖ ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (sq_pos_of_pos hr)
    have hlog2 : Real.log (‖z‖ ^ 2) = -(2 * Real.log (1 / ‖z‖)) := by
      rw [Real.log_pow, one_div, Real.log_inv]; push_cast; ring
    have hineq : 1 - ‖z‖ ^ 2 ≤ 2 * Real.log (1 / ‖z‖) := by linarith
    exact mul_le_mul_of_nonneg_left hineq (sq_nonneg _)
  have hlap_eq : (∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 * (2 * Real.log (1 / ‖z‖))) =
      (1 / 2 : ℝ) * ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) * Δ (fun w ↦ ‖g w‖ ^ 2) z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [laplacian_norm_sq_holomorphic isOpen_ball hg (ball_subset_ball hR.le hz)]
    ring
  have hsph : sphere (0 : ℂ) |(1 : ℝ)| ⊆ closedBall (0 : ℂ) 1 := by
    rw [abs_one]; exact sphere_subset_closedBall
  have hci : CircleIntegrable (fun w ↦ ‖g w‖ ^ 2) 0 1 :=
    (((hg.continuousOn.mono (hsph.trans hcl)).norm).pow 2).circleIntegrable'
  have havg_le : Real.circleAverage (fun w ↦ ‖g w‖ ^ 2) 0 1 ≤ 1 := by
    have h1 := Real.circleAverage_mono hci
      (ContinuousOn.circleIntegrable' (f := fun _ : ℂ ↦ (1 : ℝ)) continuousOn_const)
      (fun ζ hζ ↦ by
        have hle := hbound ζ (hsph hζ)
        have hnn : 0 ≤ ‖g ζ‖ := norm_nonneg _
        nlinarith)
    rwa [Real.circleAverage_const] at h1
  calc (∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 * (1 - ‖z‖ ^ 2))
      ≤ ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 * (2 * Real.log (1 / ‖z‖)) := hmono
    _ = (1 / 2 : ℝ) * ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) * Δ (fun w ↦ ‖g w‖ ^ 2) z :=
        hlap_eq
    _ = (1 / 2 : ℝ) * (2 * π * (Real.circleAverage (fun w ↦ ‖g w‖ ^ 2) 0 1 - ‖g 0‖ ^ 2)) := by
        rw [hgreen]
    _ = π * (Real.circleAverage (fun w ↦ ‖g w‖ ^ 2) 0 1 - ‖g 0‖ ^ 2) := by ring
    _ ≤ π * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
        linarith [sq_nonneg ‖g 0‖]
    _ = π := mul_one π

/-- Algebraic Möbius identity:
`‖1 - conj a * u‖ ^ 2 - ‖u - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2)`. -/
private lemma norm_sq_one_sub_conj_mul_sub_norm_sq_sub (a u : ℂ) :
    ‖1 - conj a * u‖ ^ 2 - ‖u - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, map_mul,
    Complex.conj_conj]
  ring

/-- Möbius-invariant Green energy bound: for `f` holomorphic on `ball 0 R` (`1 < R`) with
`‖f‖ ≤ 1` on `closedBall 0 1` and any `z₀ ∈ ball 0 1`,
$$\iint_{\mathbb{D}} \|f'(w)\|^2 (1 - \|w\|^2)
  \frac{1 - \|z_0\|^2}{\|1 - \overline{z_0} w\|^2}\, dA(w) \le \pi.$$ -/
private theorem lintegral_moebius_energy_le {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
          ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * w‖ ^ 2))) ≤
      ENNReal.ofReal π := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hneg_lt : ‖-z₀‖ < 1 := by rwa [norm_neg]
  let τ : ℂ → ℂ := fun u ↦ (u - (-z₀)) / (1 - conj (-z₀) * u)
  let σ : ℂ → ℂ := fun w ↦ (w - z₀) / (1 - conj z₀ * w)
  let U₁ : Set ℂ := {u : ℂ | ‖z₀‖ * ‖u‖ < 1}
  have hU₁_open : IsOpen U₁ :=
    isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hden_ne : ∀ u ∈ U₁, 1 - conj (-z₀) * u ≠ 0 := by
    intro u hu h0
    have heq : conj (-z₀) * u = 1 := (sub_eq_zero.mp h0).symm
    have h1 : ‖conj (-z₀) * u‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_conj, norm_neg] at h1
    linarith [show ‖z₀‖ * ‖u‖ < 1 from hu]
  have hτ_diff : DifferentiableOn ℂ τ U₁ := by
    intro u hu
    exact ((differentiableWithinAt_id.sub (differentiableWithinAt_const _)).div
      ((differentiableWithinAt_const _).sub
        ((differentiableWithinAt_const _).mul differentiableWithinAt_id))
      (hden_ne u hu))
  have hcl_U₁ : closedBall (0 : ℂ) 1 ⊆ U₁ := by
    intro u hu
    change ‖z₀‖ * ‖u‖ < 1
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    nlinarith [norm_nonneg z₀, norm_nonneg u]
  have hτ_cl : MapsTo τ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro u hu
    have hu_cl : u ∈ closedBall (0 : ℂ) 1 := hu
    rw [mem_closedBall_zero_iff] at hu ⊢
    have hden_pos : 0 < ‖1 - conj (-z₀) * u‖ := norm_pos_iff.mpr (hden_ne u (hcl_U₁ hu_cl))
    have hdiff := norm_sq_one_sub_conj_mul_sub_norm_sq_sub (-z₀) u
    have hnn : 0 ≤ (1 - ‖-z₀‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      refine mul_nonneg ?_ ?_
      · nlinarith [norm_nonneg (-z₀), hneg_lt]
      · nlinarith [norm_nonneg u, hu]
    have hle_sq : ‖u - (-z₀)‖ ^ 2 ≤ ‖1 - conj (-z₀) * u‖ ^ 2 := by linarith
    have hle : ‖u - (-z₀)‖ ≤ ‖1 - conj (-z₀) * u‖ := by
      nlinarith [norm_nonneg (u - (-z₀)), norm_nonneg (1 - conj (-z₀) * u)]
    simpa only [τ, norm_div] using (div_le_one hden_pos).mpr hle
  let U₂ : Set ℂ := U₁ ∩ τ ⁻¹' ball (0 : ℂ) R
  have hU₂_open : IsOpen U₂ := hτ_diff.continuousOn.isOpen_inter_preimage hU₁_open isOpen_ball
  have hcl_U₂ : closedBall (0 : ℂ) 1 ⊆ U₂ := fun u hu ↦
    ⟨hcl_U₁ hu, closedBall_subset_ball hR (hτ_cl hu)⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU₂_open hcl_U₂
  rw [thickening_closedBall hδ_pos zero_le_one] at hδ_sub
  let R' : ℝ := δ + 1
  have hR' : 1 < R' := by linarith
  have hball_U₁ : ball (0 : ℂ) R' ⊆ U₁ := fun u hu ↦ (hδ_sub hu).1
  have hball_maps : MapsTo τ (ball (0 : ℂ) R') (ball (0 : ℂ) R) := fun u hu ↦ (hδ_sub hu).2
  let g : ℂ → ℂ := f ∘ τ
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R') :=
    hf.comp (hτ_diff.mono hball_U₁) hball_maps
  have hg_bound : ∀ u ∈ closedBall (0 : ℂ) 1, ‖g u‖ ≤ 1 := fun u hu ↦ hbound (τ u) (hτ_cl hu)
  have hg_int := integral_norm_deriv_sq_mul_one_sub_norm_sq_le hR' hg_diff hg_bound
  have hg_integrable : IntegrableOn (fun u ↦ ‖deriv g u‖ ^ 2 * (1 - ‖u‖ ^ 2)) (ball (0 : ℂ) 1) := by
    have hcl' : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R' := closedBall_subset_ball hR'
    have hdg_cl : ContinuousOn (fun u ↦ ‖deriv g u‖ ^ 2) (closedBall (0 : ℂ) 1) :=
      (((hg_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl').norm).pow 2
    have hcont : ContinuousOn (fun u ↦ ‖deriv g u‖ ^ 2 * (1 - ‖u‖ ^ 2)) (closedBall (0 : ℂ) 1) :=
      hdg_cl.mul (continuousOn_const.sub (continuous_norm.continuousOn.pow 2))
    exact (hcont.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
      ball_subset_closedBall
  have hg_nonneg : ∀ u ∈ ball (0 : ℂ) 1, 0 ≤ ‖deriv g u‖ ^ 2 * (1 - ‖u‖ ^ 2) := fun u hu ↦ by
    have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    exact mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg u])
  have hg_lintegral : (∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv g u‖ ^ 2 * (1 - ‖u‖ ^ 2))) ≤
      ENNReal.ofReal π := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_integrable
      (ae_restrict_of_forall_mem measurableSet_ball hg_nonneg)]
    exact ENNReal.ofReal_le_ofReal hg_int
  -- Change of variables `w = τ u` on `ball 0 1`
  have hτ_maps : MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hσ_maps : MapsTo σ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt
  have hleft : LeftInvOn σ τ (ball (0 : ℂ) 1) := by
    have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
    simpa only [neg_neg] using h
  have hright : LeftInvOn τ σ (ball (0 : ℂ) 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt
  have himg : τ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    refine Subset.antisymm (image_subset_iff.mpr hτ_maps) fun w hw ↦ ?_
    exact ⟨σ w, hσ_maps hw, hright hw⟩
  have hinj : InjOn τ (ball (0 : ℂ) 1) := hleft.injOn
  have hτ_diff_pt : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ τ u := fun u hu ↦
    hτ_diff.differentiableAt (hU₁_open.mem_nhds (hcl_U₁ (ball_subset_closedBall hu)))
  have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    hτ_diff_pt measurableSet_ball hinj
    (fun w ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
      ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * w‖ ^ 2)))
  rw [himg] at hcov
  rw [hcov]
  refine (setLIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_).trans_le hg_lintegral
  set w := τ u
  have hw : w ∈ ball (0 : ℂ) 1 := hτ_maps hu
  have hu_eq : σ w = u := hleft hu
  have hden_w : 1 - conj z₀ * w ≠ 0 := by
    intro h0
    have heq : conj z₀ * w = 1 := (sub_eq_zero.mp h0).symm
    have h1 : ‖conj z₀ * w‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    nlinarith [norm_nonneg z₀, norm_nonneg w]
  have hden_w_sq : 0 < ‖1 - conj z₀ * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_w)
  have h1_sub_u : 1 - ‖u‖ ^ 2 = (1 - ‖w‖ ^ 2) * ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * w‖ ^ 2) := by
    have hnorm_u : ‖u‖ ^ 2 = ‖w - z₀‖ ^ 2 / ‖1 - conj z₀ * w‖ ^ 2 := by
      rw [← hu_eq, norm_div, div_pow]
    rw [hnorm_u, one_sub_div hden_w_sq.ne', norm_sq_one_sub_conj_mul_sub_norm_sq_sub z₀ w]
    ring
  have hf_at : DifferentiableAt ℂ f w :=
    hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hw))
  have hchain : deriv g u = deriv f w * deriv τ u :=
    (hf_at.hasDerivAt.comp u (hτ_diff_pt u hu).hasDerivAt).deriv
  have hnorm_chain : ‖deriv g u‖ ^ 2 = ‖deriv τ u‖ ^ 2 * ‖deriv f w‖ ^ 2 := by
    rw [hchain, norm_mul, mul_pow, mul_comm]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [hnorm_chain, h1_sub_u]
  ring

/-- The Carleson measure `‖f' w‖² (1 - ‖w‖²) dA(w)` restricted to the open unit disc. -/
private noncomputable def carlesonMeasure (f : ℂ → ℂ) : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity
    (fun w ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2)))

/-- A Carleson sector in the open unit disc centred at boundary angle `θ₀` with scale `h`. -/
private def carlesonSector (θ₀ h : ℝ) : Set ℂ :=
  {w ∈ ball (0 : ℂ) 1 | 1 - ‖w‖ ≤ h ∧ |Complex.arg w - θ₀| ≤ h}

private lemma measurableSet_carlesonSector (θ₀ h : ℝ) : MeasurableSet (carlesonSector θ₀ h) := by
  have h1 : MeasurableSet {w : ℂ | 1 - ‖w‖ ≤ h} :=
    measurableSet_le (measurable_const.sub continuous_norm.measurable) measurable_const
  have h2 : MeasurableSet {w : ℂ | |Complex.arg w - θ₀| ≤ h} :=
    measurableSet_le (continuous_abs.measurable.comp (Complex.measurable_arg.sub measurable_const))
      measurable_const
  exact measurableSet_ball.inter (h1.inter h2)

/-- Elementary chord-arc inequality: `‖1 - exp (t * I)‖ ≤ |t|` for every `t : ℝ`. -/
private lemma norm_one_sub_exp_mul_I_le (t : ℝ) : ‖1 - Complex.exp (t * I)‖ ≤ |t| := by
  have hsq : ‖1 - Complex.exp (t * I)‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub, mul_neg, neg_mul, neg_neg]
    have hcs : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at h
      have hpyth := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hpyth := Real.sin_sq_add_cos_sq t
    nlinarith [hcs, hpyth]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hle_sq : ‖1 - Complex.exp (t * I)‖ ^ 2 ≤ |t| ^ 2 := by
    rw [hsq, sq_abs]; nlinarith
  nlinarith [norm_nonneg (1 - Complex.exp (t * I)), abs_nonneg t]

/-- **Carleson sector estimate**: for `f` holomorphic on `ball 0 R` (`1 < R`) with `‖f‖ ≤ 1` on
`closedBall 0 1`, every Carleson sector `carlesonSector θ₀ h` (`h > 0`) has measure at most
`9 π h` under `carlesonMeasure f`. -/
private theorem carlesonMeasure_sector_le {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (θ₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    carlesonMeasure f (carlesonSector θ₀ h) ≤ ENNReal.ofReal (9 * π * h) := by
  have hmeas_S : MeasurableSet (carlesonSector θ₀ h) := measurableSet_carlesonSector θ₀ h
  have hsub_ball : carlesonSector θ₀ h ⊆ ball (0 : ℂ) 1 := fun _ hw ↦ hw.1
  by_cases hh_half : 1 / 2 ≤ h
  · have htotal := lintegral_moebius_energy_le hR hf hbound (z₀ := 0) (mem_ball_self zero_lt_one)
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, map_zero, zero_mul, norm_one, one_pow,
      div_one, mul_one] at htotal
    have hmeas_le : carlesonMeasure f (carlesonSector θ₀ h) ≤ ENNReal.ofReal π := by
      rw [carlesonMeasure, withDensity_apply _ hmeas_S, Measure.restrict_restrict hmeas_S,
        inter_eq_left.mpr hsub_ball]
      exact (lintegral_mono_set hsub_ball).trans htotal
    exact hmeas_le.trans (ENNReal.ofReal_le_ofReal (by nlinarith [pi_pos]))
  · push Not at hh_half
    let z₀ : ℂ := ((1 - h : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I)
    have h1mh_pos : 0 < 1 - h := by linarith
    have hz₀_norm : ‖z₀‖ = 1 - h := by
      simp only [z₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mh_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz₀_norm]; linarith
    have hmoeb := lintegral_moebius_energy_le hR hf hbound hz₀_ball
    have h1_sub_z₀ : h ≤ 1 - ‖z₀‖ ^ 2 := by
      rw [hz₀_norm]; nlinarith
    have hpt : ∀ w ∈ carlesonSector θ₀ h,
        ENNReal.ofReal (1 / (9 * h)) *
          ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2)) ≤
        ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
          ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * w‖ ^ 2)) := by
      intro w hw
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
      have hw_r : 1 - ‖w‖ ≤ h := hw.2.1
      have hw_arg : |Complex.arg w - θ₀| ≤ h := hw.2.2
      have hprod_eq : conj z₀ * w =
          (((1 - h) * ‖w‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I) := by
        have hcz : conj z₀ = ((1 - h : ℝ) : ℂ) * Complex.exp (((-θ₀ : ℝ) : ℂ) * I) := by
          simp only [z₀, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]
        have hw_polar := (Complex.norm_mul_exp_arg_mul_I w).symm
        calc conj z₀ * w
            = (((1 - h : ℝ) : ℂ) * Complex.exp (((-θ₀ : ℝ) : ℂ) * I)) *
                ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I)) := by rw [hcz, ← hw_polar]
          _ = (((1 - h) * ‖w‖ : ℝ) : ℂ) *
                (Complex.exp (((-θ₀ : ℝ) : ℂ) * I) *
                  Complex.exp ((Complex.arg w : ℂ) * I)) := by push_cast; ring
          _ = (((1 - h) * ‖w‖ : ℝ) : ℂ) *
                Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      have hden_le : ‖1 - conj z₀ * w‖ ≤ 3 * h := by
        have hsplit : 1 - conj z₀ * w =
            (((1 - (1 - h) * ‖w‖ : ℝ) : ℂ)) +
              (((1 - h) * ‖w‖ : ℝ) : ℂ) *
                (1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I)) := by
          rw [hprod_eq]; push_cast; ring
        have hterm1 : ‖(((1 - (1 - h) * ‖w‖ : ℝ) : ℂ))‖ ≤ 2 * h := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg w])]
          nlinarith [norm_nonneg w]
        have hterm2 : ‖(((1 - h) * ‖w‖ : ℝ) : ℂ) *
            (1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I))‖ ≤ h := by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg h1mh_pos.le (norm_nonneg w))]
          have h1 : (1 - h) * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
          have h2 : ‖1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I)‖ ≤ h :=
            (norm_one_sub_exp_mul_I_le (Complex.arg w - θ₀)).trans hw_arg
          nlinarith [norm_nonneg (1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I))]
        rw [hsplit]
        exact (norm_add_le _ _).trans (by linarith)
      have hden_pos : 0 < ‖1 - conj z₀ * w‖ := by
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have h1 : ‖conj z₀ * w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, Complex.norm_conj, hz₀_norm] at h1
        nlinarith [norm_nonneg w]
      have hden_sq_le : ‖1 - conj z₀ * w‖ ^ 2 ≤ 9 * h ^ 2 := by
        have hsq := pow_le_pow_left₀ hden_pos.le hden_le 2
        nlinarith
      have hquot : 1 / (9 * h) ≤ (1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * w‖ ^ 2 := by
        have h9h : 0 < 9 * h := by positivity
        rw [div_le_div_iff₀ h9h (sq_pos_of_pos hden_pos)]
        nlinarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac_nn : 0 ≤ ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg w])
      rw [mul_comm (1 / (9 * h))]
      exact mul_le_mul_of_nonneg_left hquot hfac_nn
    have hmul_le : ENNReal.ofReal (1 / (9 * h)) * carlesonMeasure f (carlesonSector θ₀ h) ≤
        ENNReal.ofReal π := by
      rw [carlesonMeasure, withDensity_apply _ hmeas_S, Measure.restrict_restrict hmeas_S,
        inter_eq_left.mpr hsub_ball, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc (∫⁻ w in carlesonSector θ₀ h,
              ENNReal.ofReal (1 / (9 * h)) *
                ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2)))
          ≤ ∫⁻ w in carlesonSector θ₀ h,
              ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
                ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * w‖ ^ 2)) :=
            setLIntegral_mono' hmeas_S hpt
        _ ≤ ∫⁻ w in ball (0 : ℂ) 1,
              ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
                ((1 - ‖z₀‖ ^ 2) / ‖1 - conj z₀ * w‖ ^ 2)) :=
            lintegral_mono_set hsub_ball
        _ ≤ ENNReal.ofReal π := hmoeb
    calc carlesonMeasure f (carlesonSector θ₀ h)
        = ENNReal.ofReal (9 * h) *
            (ENNReal.ofReal (1 / (9 * h)) * carlesonMeasure f (carlesonSector θ₀ h)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have h1 : (9 * h) * (1 / (9 * h)) = 1 := by field_simp [hh.ne']
          rw [h1, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (9 * h) * ENNReal.ofReal π := by gcongr
      _ = ENNReal.ofReal (9 * π * h) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-! ### Part 2: Dyadic Poisson–maximal domination on the outer annulus -/

/-- Elementary lower bound `u / 4 ≤ sin u` on `[0, 2]`. -/
private lemma sin_ge_quarter_of_mem_Icc {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) :
    u / 4 ≤ Real.sin u := by
  by_cases hhalf : u ≤ π / 2
  · have h1 : (2 / π) * u ≤ Real.sin u := Real.mul_le_sin h0 hhalf
    have h2' : 1 / 4 ≤ 2 / π := by
      rw [div_le_div_iff₀ (by norm_num) pi_pos]
      linarith [Real.pi_lt_four]
    nlinarith
  · push Not at hhalf
    have hv0 : 0 ≤ π - u := by linarith [Real.pi_gt_three]
    have hv1 : π - u ≤ π / 2 := by linarith
    have h1 : (2 / π) * (π - u) ≤ Real.sin (π - u) := Real.mul_le_sin hv0 hv1
    rw [Real.sin_pi_sub] at h1
    have h2' : u / 4 ≤ (2 / π) * (π - u) := by
      have hpi : 0 < π := pi_pos
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hpi]
      nlinarith [Real.pi_gt_three]
    exact h2'.trans h1

/-- Pointwise Poisson kernel bound on `[θ₀ - π, θ₀ + π]` for `z` in the outer annulus
`1 / 2 ≤ ‖z‖ < 1` and `θ₀ ∈ closedBall (arg z) (1 - ‖z‖)`. -/
private lemma poissonKernel_le_of_outer_annulus {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_half : 1 / 2 ≤ ‖z‖) {θ₀ φ : ℝ} (hθ₀ : θ₀ ∈ closedBall (Complex.arg z) (1 - ‖z‖))
    (hφ : φ ∈ Icc (θ₀ - π) (θ₀ + π)) :
    poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) ≤
      256 * (1 - ‖z‖) / ((1 - ‖z‖) ^ 2 + (φ - θ₀) ^ 2) := by
  set r := ‖z‖
  set h := 1 - r
  set θ := Complex.arg z
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  have hh_pos : 0 < h := by linarith
  have hh_half : h ≤ 1 / 2 := by linarith
  have hθ₀_dist : |θ₀ - θ| ≤ h := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hθ₀
  have hφ_dist : |φ - θ₀| ≤ π := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hdiff_le : |φ - θ| ≤ π + 1 / 2 := by
    have htri : |φ - θ| ≤ |φ - θ₀| + |θ₀ - θ| := by
      simpa [sub_add_sub_cancel] using abs_add_le (φ - θ₀) (θ₀ - θ)
    linarith
  have hnorm_sq : ‖Complex.exp ((φ : ℂ) * I) - z‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin ((φ - θ) / 2) ^ 2 := by
    have hz_polar := (Complex.norm_mul_exp_arg_mul_I z).symm
    have hfac : Complex.exp ((φ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (Complex.exp (((φ - θ : ℝ) : ℂ) * I) - (r : ℂ)) := by
      rw [mul_sub, ← Complex.exp_add]
      have h1 : (θ : ℂ) * I + ((φ - θ : ℝ) : ℂ) * I = (φ : ℂ) * I := by push_cast; ring
      rw [h1, mul_comm (Complex.exp _), ← hz_polar]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]
    have hcs : Real.cos (φ - θ) = 1 - 2 * Real.sin ((φ - θ) / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' ((φ - θ) / 2)
      have h2 : 2 * ((φ - θ) / 2) = φ - θ := by ring
      rw [h2] at h1
      have hpyth := Real.sin_sq_add_cos_sq ((φ - θ) / 2)
      linarith
    have hpyth := Real.sin_sq_add_cos_sq (φ - θ)
    nlinarith [hcs, hpyth]
  have hsin_lb : |φ - θ| / 8 ≤ |Real.sin ((φ - θ) / 2)| := by
    have hu0 : 0 ≤ |φ - θ| / 2 := by positivity
    have hu2 : |φ - θ| / 2 ≤ 2 := by linarith [Real.pi_lt_d2]
    have hq := sin_ge_quarter_of_mem_Icc hu0 hu2
    have habs : |Real.sin ((φ - θ) / 2)| = Real.sin (|φ - θ| / 2) := by
      rcases le_or_gt 0 (φ - θ) with hge | hlt
      · have hpos : (φ - θ) / 2 ≤ π := by
          rw [abs_of_nonneg hge] at hu2
          linarith [Real.pi_gt_three]
        rw [abs_of_nonneg hge,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hpos)]
      · have hneg : -(φ - θ) / 2 ≤ π := by
          rw [abs_of_neg hlt] at hu2
          linarith [Real.pi_gt_three]
        have hsin_nn : 0 ≤ Real.sin (-(φ - θ) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hneg
        have hsin_eq : Real.sin ((φ - θ) / 2) = -Real.sin (-(φ - θ) / 2) := by
          rw [neg_div, Real.sin_neg, neg_neg]
        rw [abs_of_neg hlt, hsin_eq, abs_neg, abs_of_nonneg hsin_nn]
    rw [habs]; linarith
  have hsin_sq_lb : (φ - θ) ^ 2 / 64 ≤ Real.sin ((φ - θ) / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin_lb 2
    rw [sq_abs, div_pow, sq_abs] at h1
    linarith
  have hden_lb1 : h ^ 2 + (φ - θ) ^ 2 / 32 ≤ ‖Complex.exp ((φ : ℂ) * I) - z‖ ^ 2 := by
    rw [hnorm_sq]; nlinarith
  have htri_sq : (φ - θ₀) ^ 2 ≤ 2 * (φ - θ) ^ 2 + 2 * h ^ 2 := by
    have h1 : |φ - θ₀| ≤ |φ - θ| + h := by
      have ht : |φ - θ₀| ≤ |φ - θ| + |θ - θ₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (φ - θ) (θ - θ₀)
      rw [abs_sub_comm θ θ₀] at ht
      linarith
    have h2 : (φ - θ₀) ^ 2 ≤ (|φ - θ| + h) ^ 2 := by
      rw [← sq_abs (φ - θ₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (|φ - θ| - h), sq_abs (φ - θ)]
  have hden_lb : (1 / 128 : ℝ) * (h ^ 2 + (φ - θ₀) ^ 2) ≤ ‖Complex.exp ((φ : ℂ) * I) - z‖ ^ 2 := by
    nlinarith [sq_nonneg h, sq_nonneg (φ - θ)]
  have hden_pos : 0 < ‖Complex.exp ((φ : ℂ) * I) - z‖ ^ 2 := by
    have hpos : 0 < (1 / 128 : ℝ) * (h ^ 2 + (φ - θ₀) ^ 2) := by positivity
    linarith
  rw [poissonKernel_def, sub_zero, sub_zero, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hnum_le : 1 - r ^ 2 ≤ 2 * h := by nlinarith
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  nlinarith

/-- Finite dyadic majorant of `256 * h / (h ^ 2 + (φ - θ₀) ^ 2)` on `[θ₀ - π, θ₀ + π]`. -/
private lemma rational_le_dyadic_sum {θ₀ h φ : ℝ} (hh : 0 < h)
    {N : ℕ} (hN : π < 2 ^ (N + 1) * h) (hφ : φ ∈ Icc (θ₀ - π) (θ₀ + π)) :
    256 * h / (h ^ 2 + (φ - θ₀) ^ 2) ≤
      ∑ k ∈ Finset.range (N + 1),
        (256 / (4 ^ k * h)) * (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ := by
  have hterm_nn : ∀ k ∈ Finset.range (N + 1),
      0 ≤ (256 / (4 ^ k * h)) * (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ := by
    intro k _
    refine mul_nonneg (by positivity) ?_
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  by_cases h0 : |φ - θ₀| < 2 * h
  · have hmem0 : φ ∈ ball θ₀ (2 ^ (0 + 1) * h) := by
      simpa [Metric.mem_ball, Real.dist_eq] using h0
    have hle0 : 256 * h / (h ^ 2 + (φ - θ₀) ^ 2) ≤
        (256 / (4 ^ 0 * h)) * (ball θ₀ (2 ^ (0 + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ := by
      rw [indicator_of_mem hmem0, mul_one, pow_zero, one_mul,
        div_le_div_iff₀ (by positivity) hh]
      nlinarith [sq_nonneg (φ - θ₀)]
    exact hle0.trans (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.succ_pos N)))
  · push Not at h0
    classical
    let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ |φ - θ₀| < 2 ^ (k + 1) * h
    have hφ_le : |φ - θ₀| ≤ π := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hS_ne : S.Nonempty := ⟨N, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), hφ_le.trans_lt hN⟩⟩
    let k := S.min' hS_ne
    have hk_mem : k ∈ S := Finset.min'_mem S hS_ne
    have hk_range : k ∈ Finset.range (N + 1) := (Finset.mem_filter.mp hk_mem).1
    have hk_lt_N : k < N + 1 := Finset.mem_range.mp hk_range
    have hk_lt : |φ - θ₀| < 2 ^ (k + 1) * h := (Finset.mem_filter.mp hk_mem).2
    have hk_pos : 0 < k := by
      by_contra hle
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos hle
      rw [hk0, zero_add, pow_one] at hk_lt
      linarith
    have hk_pred_ge : 2 ^ k * h ≤ |φ - θ₀| := by
      by_contra hlt
      push Not at hlt
      have hpred_mem : k - 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rwa [Nat.sub_add_cancel hk_pos]
      have hle := Finset.min'_le S (k - 1) hpred_mem
      omega
    have hmem_k : φ ∈ ball θ₀ (2 ^ (k + 1) * h) := by
      simpa [Metric.mem_ball, Real.dist_eq] using hk_lt
    have hsq_ge : 4 ^ k * h ^ 2 ≤ (φ - θ₀) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hk_pred_ge 2
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs] at h1
      norm_num at h1
      exact h1
    have hle_k : 256 * h / (h ^ 2 + (φ - θ₀) ^ 2) ≤
        (256 / (4 ^ k * h)) * (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ := by
      rw [indicator_of_mem hmem_k, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg h]
    exact hle_k.trans (Finset.single_le_sum hterm_nn hk_range)

/-- **Outer-annulus Poisson–maximal domination.**
For `q` holomorphic on `ball 0 R` (`1 < R`), let
`gTilde φ = (Icc (-3π) (3π)).indicator (fun φ ↦ √‖q (exp (φ * I))‖) φ`.
Then for every `z ∈ ball 0 1` with `1 / 2 ≤ ‖z‖` and every `θ₀ ∈ closedBall (arg z) (1 - ‖z‖)`,
$$\|q(z)\| \le \big(400 \cdot (M \tilde{g}(\theta_0)).\mathrm{toReal}\big)^2.$$ -/
private theorem norm_le_sq_maximalFunction_of_outer_annulus {q : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_half : 1 / 2 ≤ ‖z‖) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ closedBall (Complex.arg z) (1 - ‖z‖)) :
    ‖q z‖ ≤
      (400 * (TauCeti.maximalFunction volume
        ((Icc (-3 * π) (3 * π)).indicator (fun φ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖))
        θ₀).toReal) ^ 2 := by
  set h := 1 - ‖z‖
  set g : ℝ → ℝ := fun φ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖
  set gTilde : ℝ → ℝ := (Icc (-3 * π) (3 * π)).indicator g
  have hh_pos : 0 < h := by linarith [mem_ball_zero_iff.mp hz]
  have hh_half : h ≤ 1 / 2 := by linarith
  have hθ₀_dist : |θ₀ - Complex.arg z| ≤ h := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hθ₀
  have hθ₀_range : θ₀ ∈ Icc (-2 * π) (2 * π) := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    have h3 := abs_le.mp hθ₀_dist
    constructor <;> linarith [Real.pi_gt_three]
  have hIcc_sub : Icc (θ₀ - π) (θ₀ + π) ⊆ Icc (-3 * π) (3 * π) := fun φ hφ ↦
    ⟨by linarith [hφ.1, hθ₀_range.1], by linarith [hφ.2, hθ₀_range.2]⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (π / h)
  have hN : π < 2 ^ (N + 1) * h := by
    have h2pow : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).trans
        (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self N))
    have h1 : π / h < 2 ^ (N + 1) := hN_gt.trans h2pow
    exact (div_lt_iff₀ hh_pos).mp h1
  have hsph : sphere (0 : ℂ) |(1 : ℝ)| ⊆ ball (0 : ℂ) R := by
    rw [abs_one]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hR)
  have hg_cont : Continuous g := by
    have hmaps : ∀ φ : ℝ, Complex.exp ((φ : ℂ) * I) ∈ ball (0 : ℂ) R := fun φ ↦ by
      rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR
    have h1 : Continuous (fun φ : ℝ ↦ q (Complex.exp ((φ : ℂ) * I))) :=
      hq.continuousOn.comp_continuous (by fun_prop) hmaps
    exact h1.norm.sqrt
  have hK_cont : Continuous (fun φ : ℝ ↦ poissonKernel 0 z (Complex.exp ((φ : ℂ) * I))) := by
    have hK : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      TauCeti.continuousOn_poissonKernel
        (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hz)
    refine hK.comp_continuous (by fun_prop) fun φ ↦ ?_
    simp [abs_one]
  -- Express `planarPoissonIntegral` over `[θ₀ - π, θ₀ + π]`
  have hP_eq : TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z =
      (2 * π)⁻¹ * ∫ φ in (θ₀ - π)..(θ₀ + π),
        poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ := by
    rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_eq_integral_add (θ₀ - π)]
    simp only [smul_eq_mul, Pi.mul_apply, circleMap, zero_add, Complex.ofReal_one, one_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_right
      (fun φ ↦ poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ) (θ₀ - π)]
    congr 1 <;> ring
  have hP_int_cont : Continuous
      (fun φ : ℝ ↦ poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ) := hK_cont.mul hg_cont
  have hP_int_nn : ∀ φ : ℝ, 0 ≤ poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ := fun φ ↦
    mul_nonneg (TauCeti.poissonKernel_nonneg (by
      simpa only [sub_zero, Complex.norm_exp_ofReal_mul_I] using (mem_ball_zero_iff.mp hz).le))
      (Real.sqrt_nonneg _)
  have hP_lintegral :
      ENNReal.ofReal (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z) =
        ENNReal.ofReal (2 * π)⁻¹ *
          ∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
            ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ) := by
    rw [hP_eq, ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hle : θ₀ - π ≤ θ₀ + π := by linarith [pi_pos]
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hP_int_cont.integrableOn_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun φ _ ↦ hP_int_nn φ)]
  -- Pointwise dyadic domination inside the `lintegral`
  have hdyadic_le :
      (∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
          ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ)) ≤
        ∑ k ∈ Finset.range (N + 1),
          ENNReal.ofReal (256 / (4 ^ k * h)) *
            ∫⁻ φ in ball θ₀ (2 ^ (k + 1) * h), ‖gTilde φ‖ₑ := by
    have hpt : ∀ φ ∈ Icc (θ₀ - π) (θ₀ + π),
        ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ) ≤
          ∑ k ∈ Finset.range (N + 1),
            ENNReal.ofReal (256 / (4 ^ k * h)) *
              (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ := by
      intro φ hφ
      have hK_le := (poissonKernel_le_of_outer_annulus hz hz_half hθ₀ hφ).trans
        (rational_le_dyadic_sum hh_pos hN hφ)
      have hprod : poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ ≤
          ∑ k ∈ Finset.range (N + 1),
            (256 / (4 ^ k * h)) * (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun _ ↦ (1 : ℝ)) φ *
              g φ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg _)
      refine (ENNReal.ofReal_le_ofReal hprod).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (Real.sqrt_nonneg _)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
      gcongr
      by_cases hmem : φ ∈ ball θ₀ (2 ^ (k + 1) * h)
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, one_mul,
          ← ofReal_norm, Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) _),
          indicator_of_mem (hIcc_sub hφ)]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul, ENNReal.ofReal_zero]
    calc (∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
            ENNReal.ofReal (poissonKernel 0 z (Complex.exp ((φ : ℂ) * I)) * g φ))
        ≤ ∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
            ∑ k ∈ Finset.range (N + 1),
              ENNReal.ofReal (256 / (4 ^ k * h)) *
                (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = ∑ k ∈ Finset.range (N + 1),
            ∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
              ENNReal.ofReal (256 / (4 ^ k * h)) *
                (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ := by
          refine lintegral_finsetSum _ fun k _ ↦ ?_
          refine measurable_const.mul ?_
          exact (hg_cont.measurable.indicator measurableSet_Icc).eNorm.indicator measurableSet_ball
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            ENNReal.ofReal (256 / (4 ^ k * h)) *
              ∫⁻ φ in ball θ₀ (2 ^ (k + 1) * h), ‖gTilde φ‖ₑ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          calc (∫⁻ φ in Icc (θ₀ - π) (θ₀ + π),
                  (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ)
              ≤ ∫⁻ φ, (ball θ₀ (2 ^ (k + 1) * h)).indicator (fun ψ ↦ ‖gTilde ψ‖ₑ) φ :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ φ in ball θ₀ (2 ^ (k + 1) * h), ‖gTilde φ‖ₑ :=
                lintegral_indicator measurableSet_ball _
  -- Bound each ball integral by `volume (ball ...) * maximalFunction`
  have hsum_le :
      (∑ k ∈ Finset.range (N + 1),
          ENNReal.ofReal (256 / (4 ^ k * h)) *
            ∫⁻ φ in ball θ₀ (2 ^ (k + 1) * h), ‖gTilde φ‖ₑ) ≤
        ENNReal.ofReal 2048 * TauCeti.maximalFunction volume gTilde θ₀ := by
    calc (∑ k ∈ Finset.range (N + 1),
            ENNReal.ofReal (256 / (4 ^ k * h)) *
              ∫⁻ φ in ball θ₀ (2 ^ (k + 1) * h), ‖gTilde φ‖ₑ)
        ≤ ∑ k ∈ Finset.range (N + 1),
            ENNReal.ofReal (256 / (4 ^ k * h)) *
              (volume (ball θ₀ (2 ^ (k + 1) * h)) * TauCeti.maximalFunction volume gTilde θ₀) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          gcongr
          exact TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
            (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
      _ = (∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (1024 * (1 / 2 : ℝ) ^ k)) *
            TauCeti.maximalFunction volume gTilde θ₀ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.volume_ball, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
            rw [← mul_pow]; norm_num
          rw [pow_succ, h4, one_div, inv_pow]
          field_simp [hh_pos.ne']
          norm_num
      _ ≤ ENNReal.ofReal 2048 * TauCeti.maximalFunction volume gTilde θ₀ := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
            rw [geom_sum_eq (by norm_num)]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
            have heq : ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (N + 1) := by ring
            linarith
          nlinarith
  have hP_le_M :
      ENNReal.ofReal (Real.sqrt ‖q z‖) ≤
        ENNReal.ofReal 400 * TauCeti.maximalFunction volume gTilde θ₀ := by
    calc ENNReal.ofReal (Real.sqrt ‖q z‖)
        ≤ ENNReal.ofReal (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z) :=
          ENNReal.ofReal_le_ofReal (sqrt_norm_le_planarPoissonIntegral hR hq hz)
      _ ≤ ENNReal.ofReal (2 * π)⁻¹ *
            (ENNReal.ofReal 2048 * TauCeti.maximalFunction volume gTilde θ₀) := by
          rw [hP_lintegral]
          gcongr
          exact hdyadic_le.trans hsum_le
      _ = ENNReal.ofReal ((2 * π)⁻¹ * 2048) * TauCeti.maximalFunction volume gTilde θ₀ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal 400 * TauCeti.maximalFunction volume gTilde θ₀ := by
          gcongr
          have hpi3 : 3 < π := Real.pi_gt_three
          rw [inv_mul_eq_div, div_le_iff₀ two_pi_pos]
          linarith
  -- `gTilde` is bounded, so `maximalFunction volume gTilde θ₀ < ⊤`
  have hM_ne_top : TauCeti.maximalFunction volume gTilde θ₀ ≠ ⊤ := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -3 * π) (b := 3 * π)).exists_bound_of_continuousOn
      hg_cont.continuousOn
    have hbound_gTilde : ∀ φ, ‖gTilde φ‖ₑ ≤ ENNReal.ofReal (max M 0) := fun φ ↦ by
      by_cases hφ : φ ∈ Icc (-3 * π) (3 * π)
      · rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [gTilde, indicator_of_mem hφ] using (hM φ hφ).trans (le_max_left M 0)
      · rw [show gTilde φ = 0 from indicator_of_notMem hφ _, eNorm_zero]
        exact bot_le
    have hess := (TauCeti.maximalFunction_le_eLpNormEssSup volume gTilde θ₀).trans
      (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall hbound_gTilde))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hess
  have hsqrt_le : Real.sqrt ‖q z‖ ≤ 400 * (TauCeti.maximalFunction volume gTilde θ₀).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_ne_top) hP_le_M
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at hto
    exact hto
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rwa [Real.sq_sqrt (norm_nonneg _)] at hsq

/-! ### Part 3: Vitali covering, layer-cake, and global Carleson embedding -/

/-- The universal constant in Wolff's Carleson embedding theorem. -/
public noncomputable def wolffCarlesonConst : ℝ :=
  8 * π + 2 * (18 * π * 400 ^ 2 * 32 * (6 * π))

/-- Positivity of `wolffCarlesonConst`. -/
public theorem wolffCarlesonConst_pos : 0 < wolffCarlesonConst := by
  unfold wolffCarlesonConst; positivity

/-- **Carleson embedding for Wolff's proof of the corona theorem.**
For any `f, q : ℂ → ℂ` holomorphic on `ball 0 R` (`1 < R`) with `‖f‖ ≤ 1` on `closedBall 0 1`,
$$\iint_{\mathbb{D}} \|f'(z)\|^2 \|q(z)\| \log\frac{1}{\|z\|}\, dA(z)
  \le \mathrm{wolffCarlesonConst} \cdot \mathrm{circleAverage}\ \|q\|\ 0\ 1.$$ -/
public theorem carleson_wolff_embedding {f q : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R)) :
    (∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
      wolffCarlesonConst * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hsph : sphere (0 : ℂ) |(1 : ℝ)| ⊆ ball (0 : ℂ) R := by
    rw [abs_one]; exact sphere_subset_closedBall.trans hcl
  have havg_nn : 0 ≤ Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
    have hci : CircleIntegrable (fun ζ ↦ ‖q ζ‖) 0 1 :=
      ((hq.continuousOn.mono hsph).norm).circleIntegrable'
    have h0 := Real.circleAverage_mono (continuousOn_const.circleIntegrable') hci
      (fun ζ _ ↦ norm_nonneg (q ζ))
    rwa [Real.circleAverage_const] at h0
  -- Split `ball 0 1` into inner disc `ball 0 (1/2)` and outer annulus `A_out`
  let B_in : Set ℂ := ball (0 : ℂ) (1 / 2)
  let A_out : Set ℂ := ball (0 : ℂ) 1 ∩ {w : ℂ | 1 / 2 ≤ ‖w‖}
  have hB_meas : MeasurableSet B_in := measurableSet_ball
  have hA_meas : MeasurableSet A_out :=
    measurableSet_ball.inter (measurableSet_le measurable_const continuous_norm.measurable)
  have hunion : ball (0 : ℂ) 1 = B_in ∪ A_out := by
    ext w
    simp only [B_in, A_out, mem_union, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
    constructor
    · intro hw
      rcases lt_or_ge ‖w‖ (1 / 2) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨hw, hge⟩
    · rintro (hlt | ⟨hw, _⟩)
      · linarith
      · exact hw
  have hdisj : Disjoint B_in A_out :=
    Set.disjoint_left.mpr fun w hwB hwA ↦ not_le.mpr (mem_ball_zero_iff.mp hwB) hwA.2
  have hprod_cl : ContinuousOn (fun z ↦ ‖deriv f z‖ ^ 2 * ‖q z‖) (closedBall (0 : ℂ) 1) :=
    (((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl).norm.pow 2).mul
      ((hq.continuousOn.mono hcl).norm)
  have hint_all : IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
      (ball (0 : ℂ) 1) := by
    simpa [smul_eq_mul, mul_comm] using
      integrableOn_log_inv_norm_smul_of_continuousOn hprod_cl
  have hsplit_int :
      (∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) =
        (∫ z in B_in, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) +
        (∫ z in A_out, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) := by
    rw [hunion, setIntegral_union hdisj hA_meas
      (hint_all.mono_set (by rw [hunion]; exact subset_union_left))
      (hint_all.mono_set (by rw [hunion]; exact subset_union_right))]
  -- Step 1: Inner disc bound (`≤ 8 * π * circleAverage ‖q‖ 0 1`)
  have hlog_ball : (∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖)) = π / 2 := by
    have hu_cd : ContDiffOn ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) (ball (0 : ℂ) 2) := by
      have hre : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w ↦ Complex.reCLM (w * conj w) := by
        funext w
        rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre]
      exact (Complex.reCLM.contDiff.comp (contDiff_id.mul Complex.conjCLE.contDiff)).contDiffOn
    have hgreen := integral_laplacian_mul_log_inv_eq (R := 2) one_lt_two hu_cd
    simp only [smul_eq_mul, norm_zero, zero_pow two_ne_zero, sub_zero] at hgreen
    have hlap4 : ∀ z ∈ ball (0 : ℂ) 1, Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := fun z hz ↦ by
      have h := laplacian_norm_sq_holomorphic (f := id) isOpen_ball
        differentiableOn_id (ball_subset_ball one_le_two hz)
      simpa [deriv_id''] using h
    have hlhs : (∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) * Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z) =
        4 * ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      rw [hlap4 z hz, mul_comm]
    have havg1 : Real.circleAverage (fun w : ℂ ↦ ‖w‖ ^ 2) 0 1 = 1 := by
      have h1 : Real.circleAverage (fun w : ℂ ↦ ‖w‖ ^ 2) 0 1 =
          Real.circleAverage (fun _ : ℂ ↦ (1 : ℝ)) 0 1 :=
        Real.circleAverage_congr_sphere fun ζ hζ ↦ by
          rw [abs_one, mem_sphere_zero_iff_norm] at hζ; rw [hζ, one_pow]
      rw [h1, Real.circleAverage_const]
    rw [hlhs, havg1] at hgreen
    linarith
  have hinner : (∫ z in B_in, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
      8 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
    have hB_sub : B_in ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num)
    have hpt_in : ∀ z ∈ B_in,
        ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖) ≤
          (16 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) * Real.log (1 / ‖z‖) := by
      intro z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := hB_sub hz
      have hdf_le : ‖deriv f z‖ ≤ 2 := by
        have h1 := TauCeti.norm_deriv_le_of_forall_mem_closedBall_two_mul_norm_le hf
          (c := 0) (r := 1 / 2) (M := 1) (by norm_num)
          (by norm_num; exact hcl)
          (fun w hw ↦ hbound w (by simpa [mem_closedBall_zero_iff] using hw)) hz
        linarith
      have hq_le : ‖q z‖ ≤ 4 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
        rw [holomorphic_eq_circleAverage_poissonKernel_smul hR hq hz1]
        have hK_cont : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |(1 : ℝ)|) :=
          TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
            (by simpa [abs_one] using sphere_disjoint_ball) hz1)
        have hci_q : CircleIntegrable (fun ζ ↦ ‖q ζ‖) 0 1 :=
          ((hq.continuousOn.mono hsph).norm).circleIntegrable'
        have hci_Pq_norm : CircleIntegrable (fun ζ ↦ ‖poissonKernel 0 z ζ • q ζ‖) 0 1 :=
          ((hK_cont.smul (hq.continuousOn.mono hsph)).norm).circleIntegrable'
        have hnorm_le : ‖Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • q ζ) 0 1‖ ≤
            Real.circleAverage (fun ζ ↦ ‖poissonKernel 0 z ζ • q ζ‖) 0 1 := by
          rw [Real.circleAverage_def, Real.circleAverage_def, norm_smul, Real.norm_of_nonneg
            (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le) (by positivity)
        have hpt_sph : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|,
            ‖poissonKernel 0 z ζ • q ζ‖ ≤ 4 * ‖q ζ‖ := by
          intro ζ hζ
          rw [abs_one, mem_sphere_zero_iff_norm] at hζ
          have hK_nn : 0 ≤ poissonKernel 0 z ζ :=
            TauCeti.poissonKernel_nonneg (by
              rw [sub_zero, sub_zero, hζ]; exact (mem_ball_zero_iff.mp hz1).le)
          rw [norm_smul, Real.norm_of_nonneg hK_nn]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]
          have hdist : 1 / 2 ≤ ‖ζ - z‖ := by
            have htri := norm_sub_norm_le ζ z
            have hz_half : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
            linarith
          have hdist_sq : 1 / 4 ≤ ‖ζ - z‖ ^ 2 := by nlinarith
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg ‖z‖]
        have hci_4q : CircleIntegrable (fun ζ ↦ (4 : ℝ) • ‖q ζ‖) 0 1 :=
          ((hq.continuousOn.mono hsph).norm.const_smul (4 : ℝ)).circleIntegrable'
        have hmono_sph := Real.circleAverage_mono hci_Pq_norm hci_4q
          (by simpa [smul_eq_mul] using hpt_sph)
        rw [Real.circleAverage_fun_smul, smul_eq_mul] at hmono_sph
        exact hnorm_le.trans hmono_sph
      have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
        rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
        · simp [← h0]
        · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz1).le)
      have hdf_sq : ‖deriv f z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (deriv f z)]
      have hprod_le : ‖deriv f z‖ ^ 2 * ‖q z‖ ≤ 16 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
        nlinarith [norm_nonneg (q z)]
      exact mul_le_mul_of_nonneg_right hprod_le hlog_nn
    have hint_log_B : IntegrableOn (fun z : ℂ ↦ Real.log (1 / ‖z‖)) B_in :=
      integrableOn_log_inv_norm_ball.mono_set hB_sub
    calc (∫ z in B_in, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
        ≤ ∫ z in B_in, (16 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) * Real.log (1 / ‖z‖) :=
          setIntegral_mono_on (hint_all.mono_set hB_sub) (hint_log_B.const_mul _) hB_meas hpt_in
      _ = (16 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) * ∫ z in B_in, Real.log (1 / ‖z‖) :=
          integral_const_mul _ _
      _ ≤ (16 * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) *
            ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_set integrableOn_log_inv_norm_ball ?_
            (ae_of_all _ hB_sub)
          filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
          · simp [← h0]
          · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz).le)
      _ = 8 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by rw [hlog_ball]; ring
  -- Step 2: Outer annulus bound via Vitali covering + layer-cake + strong `L²` maximal bound
  have houter : (∫ z in A_out, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖)) ≤
      2 * (18 * π * 400 ^ 2 * 32 * (6 * π)) * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
    let gTilde : ℝ → ℝ :=
      (Icc (-3 * π) (3 * π)).indicator (fun φ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖)
    let M_sq : ℝ → ℝ := fun θ₀ ↦ (400 * (TauCeti.maximalFunction volume gTilde θ₀).toReal) ^ 2
    have hg_cont : Continuous (fun φ : ℝ ↦ Real.sqrt ‖q (Complex.exp ((φ : ℂ) * I))‖) := by
      have h1 : Continuous (fun φ : ℝ ↦ q (Complex.exp ((φ : ℂ) * I))) :=
        hq.continuousOn.comp_continuous (by fun_prop) fun φ ↦ by
          rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR
      exact h1.norm.sqrt
    have hgTilde_meas : Measurable gTilde := hg_cont.measurable.indicator measurableSet_Icc
    have hM_meas : Measurable (TauCeti.maximalFunction volume gTilde) :=
      TauCeti.measurable_maximalFunction volume gTilde
    have hM_sq_meas : Measurable M_sq :=
      (measurable_const.mul hM_meas.ennreal_toReal).pow_const 2
    have hM_ne_top : ∀ θ₀, TauCeti.maximalFunction volume gTilde θ₀ ≠ ⊤ := fun θ₀ ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -3 * π) (b := 3 * π)).exists_bound_of_continuousOn
        hg_cont.continuousOn
      have hb : ∀ φ, ‖gTilde φ‖ₑ ≤ ENNReal.ofReal (max M 0) := fun φ ↦ by
        by_cases hφ : φ ∈ Icc (-3 * π) (3 * π)
        · rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa only [gTilde, indicator_of_mem hφ] using (hM φ hφ).trans (le_max_left M 0)
        · rw [show gTilde φ = 0 from indicator_of_notMem hφ _, eNorm_zero]
          exact bot_le
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((TauCeti.maximalFunction_le_eLpNormEssSup volume gTilde θ₀).trans
          (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall hb)))
    -- Distribution bound via Vitali covering
    let ρ : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2))
    have hρ_meas : Measurable ρ :=
      ((measurable_deriv f).norm.pow_const 2 |>.mul
        (measurable_const.sub (continuous_norm.measurable.pow_const 2))).ennreal_ofReal
    let μ_ann : Measure ℂ := (carlesonMeasure f).restrict {w : ℂ | 1 / 2 ≤ ‖w‖}
    have hμ_ann_eq : μ_ann = (volume.restrict A_out).withDensity ρ := by
      simp only [μ_ann, carlesonMeasure, ρ]
      rw [restrict_withDensity (measurableSet_le measurable_const continuous_norm.measurable),
        Measure.restrict_restrict (measurableSet_le measurable_const continuous_norm.measurable),
        inter_comm]
    have hdist_bound : ∀ t : ℝ, 0 < t →
        μ_ann {w : ℂ | t < ‖q w‖} ≤ ENNReal.ofReal (18 * π) * volume {θ₀ : ℝ | t < M_sq θ₀} := by
      intro t _
      let E : Set ℂ := {w ∈ ball (0 : ℂ) 1 | 1 / 2 ≤ ‖w‖ ∧ t < ‖q w‖}
      have hμE : μ_ann {w : ℂ | t < ‖q w‖} = carlesonMeasure f E := by
        have hcar_restr : (carlesonMeasure f).restrict (ball (0 : ℂ) 1) = carlesonMeasure f := by
          simp only [carlesonMeasure]
          rw [restrict_withDensity measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
            inter_self]
        rw [Measure.restrict_apply' (measurableSet_le measurable_const continuous_norm.measurable)]
        nth_rw 1 [← hcar_restr]
        rw [Measure.restrict_apply' measurableSet_ball]
        refine congrArg (carlesonMeasure f) ?_
        ext w
        exact ⟨fun ⟨⟨ht, hh⟩, hb⟩ ↦ ⟨hb, hh, ht⟩, fun ⟨hb, hh, ht⟩ ↦ ⟨⟨ht, hh⟩, hb⟩⟩
      rw [hμE]
      obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
          E Complex.arg (fun w ↦ 1 - ‖w‖) (1 / 2)
          (fun w hw ↦ by linarith [hw.2.1]) 4 (by norm_num)
      have hu_cnt : u.Countable := by
        refine hu_disj.countable_of_nonempty_interior fun w hw ↦ ?_
        have hr_pos : 0 < 1 - ‖w‖ := by linarith [mem_ball_zero_iff.mp (hu_sub hw).1]
        exact ⟨Complex.arg w, (interior_mono ball_subset_closedBall)
          (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr_pos)⟩
      have hE_sub_union : E ⊆ ⋃ b ∈ u, carlesonSector (Complex.arg b) (4 * (1 - ‖b‖)) := by
        intro w hw
        obtain ⟨b, hbu, hsub⟩ := hu_cov w hw
        refine mem_biUnion hbu ⟨hw.1, ?_, ?_⟩
        · have hrw : 0 < 1 - ‖w‖ := by linarith [mem_ball_zero_iff.mp hw.1]
          have hplus : Complex.arg w + (1 - ‖w‖) ∈ closedBall (Complex.arg b) (4 * (1 - ‖b‖)) :=
            hsub (by simp [Metric.mem_closedBall, abs_of_pos hrw])
          have hminus : Complex.arg w - (1 - ‖w‖) ∈ closedBall (Complex.arg b) (4 * (1 - ‖b‖)) :=
            hsub (by simp [Metric.mem_closedBall, abs_of_pos hrw])
          rw [Metric.mem_closedBall, Real.dist_eq] at hplus hminus
          have h1 := abs_le.mp hplus
          have h2 := abs_le.mp hminus
          linarith
        · have hself : Complex.arg w ∈ closedBall (Complex.arg b) (4 * (1 - ‖b‖)) :=
            hsub (mem_closedBall_self (by linarith [mem_ball_zero_iff.mp hw.1]))
          simpa [Metric.mem_closedBall, Real.dist_eq] using hself
      have hU_sub : (⋃ b ∈ u, closedBall (Complex.arg b) (1 - ‖b‖)) ⊆ {θ₀ : ℝ | t < M_sq θ₀} := by
        intro θ₀ hθ₀
        obtain ⟨b, hbu, hθb⟩ := mem_iUnion₂.mp hθ₀
        have hbE := hu_sub hbu
        exact hbE.2.2.trans_le
          (norm_le_sq_maximalFunction_of_outer_annulus hR hq hbE.1 hbE.2.1 hθb)
      calc carlesonMeasure f E
          ≤ carlesonMeasure f (⋃ b ∈ u, carlesonSector (Complex.arg b) (4 * (1 - ‖b‖))) :=
            measure_mono hE_sub_union
        _ ≤ ∑' b : u, carlesonMeasure f (carlesonSector (Complex.arg b.val) (4 * (1 - ‖b.val‖))) :=
            measure_biUnion_le (carlesonMeasure f) hu_cnt
              (fun b ↦ carlesonSector (Complex.arg b) (4 * (1 - ‖b‖)))
        _ ≤ ∑' b : u, ENNReal.ofReal (9 * π * (4 * (1 - ‖b.val‖))) := by
            refine tsum_le_tsum fun b ↦ ?_
            have hrb : 0 < 4 * (1 - ‖b.val‖) := by
              linarith [mem_ball_zero_iff.mp (hu_sub b.property).1]
            exact carlesonMeasure_sector_le hR hf hbound (Complex.arg b.val) hrb
        _ = ENNReal.ofReal (18 * π) *
              ∑' b : u, volume (closedBall (Complex.arg b.val) (1 - ‖b.val‖)) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun b ↦ ?_
            rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ = ENNReal.ofReal (18 * π) * volume (⋃ b ∈ u, closedBall (Complex.arg b) (1 - ‖b‖)) := by
            rw [measure_biUnion hu_cnt hu_disj (fun _ _ ↦ measurableSet_closedBall)]
        _ ≤ ENNReal.ofReal (18 * π) * volume {θ₀ : ℝ | t < M_sq θ₀} := by
            gcongr
    -- Layer-cake integration + strong `L²` maximal inequality
    have hq_aemeas : AEMeasurable (fun w : ℂ ↦ ‖q w‖) μ_ann := by
      have hμ_restr : μ_ann.restrict (ball (0 : ℂ) 1) = μ_ann := by
        rw [hμ_ann_eq, restrict_withDensity measurableSet_ball,
          Measure.restrict_restrict measurableSet_ball, inter_eq_right.mpr inter_subset_left]
      rw [← hμ_restr]
      exact ((hq.continuousOn.mono (ball_subset_ball hR.le)).norm).aemeasurable measurableSet_ball
    have hlayer_lhs := lintegral_eq_lintegral_meas_lt μ_ann
      (.of_forall fun _ ↦ norm_nonneg _) hq_aemeas
    have hlayer_rhs := lintegral_eq_lintegral_meas_lt (volume : Measure ℝ)
      (.of_forall fun _ ↦ sq_nonneg _) hM_sq_meas.aemeasurable
    have hM_sq_lintegral : (∫⁻ θ₀ : ℝ, ENNReal.ofReal (M_sq θ₀)) =
        ENNReal.ofReal (400 ^ 2) *
          ∫⁻ θ₀ : ℝ, (TauCeti.maximalFunction volume gTilde θ₀) ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun θ₀ ↦ ?_
      simp only [M_sq, mul_pow]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hM_ne_top θ₀), ENNReal.rpow_two]
    have hmax_L2 := TauCeti.lintegral_rpow_maximalFunction_le volume hgTilde_meas.eNorm.aemeasurable
      (p := 2) one_lt_two
    have hmax_const :
        ENNReal.ofReal (2 * (2 : ℝ) * 2 ^ ((2 : ℝ) - 1) / ((2 : ℝ) - 1)) *
          4 ^ Module.finrank ℝ ℝ = ENNReal.ofReal 32 := by
      rw [Module.finrank_self, pow_one]
      have h1 : 2 * (2 : ℝ) * 2 ^ ((2 : ℝ) - 1) / ((2 : ℝ) - 1) = 8 := by norm_num
      rw [h1, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 from by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [TauCeti.maximalFunctionConst_def, hmax_const] at hmax_L2
    -- Compute `∫⁻ θ₀, ‖gTilde θ₀‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (6 * π * circleAverage ‖q‖ 0 1)`
    have hgTilde_L2 : (∫⁻ θ₀ : ℝ, ‖gTilde θ₀‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (6 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) := by
      have hpt : (fun θ₀ : ℝ ↦ ‖gTilde θ₀‖ₑ ^ (2 : ℝ)) =
          (Icc (-3 * π) (3 * π)).indicator
            (fun θ₀ ↦ ENNReal.ofReal ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) := by
        funext θ₀
        by_cases hθ : θ₀ ∈ Icc (-3 * π) (3 * π)
        · simp only [gTilde, indicator_of_mem hθ]
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
        · simp only [gTilde, indicator_of_notMem hθ, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
      have hq_exp_cont : Continuous (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) :=
        (hq.continuousOn.comp_continuous (by fun_prop) fun φ ↦ by
          rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR).norm
      have hF_per : Function.Periodic (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) (2 * π) := by
        intro θ₀
        have he : Complex.exp (((θ₀ + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I) := by
          have harg : (((θ₀ + 2 * π : ℝ) : ℂ) * I) = (θ₀ : ℂ) * I + 2 * π * I := by
            push_cast; ring
          rw [harg]
          exact Complex.exp_periodic ((θ₀ : ℂ) * I)
        change ‖q (Complex.exp (((θ₀ + 2 * π : ℝ) : ℂ) * I))‖ =
          ‖q (Complex.exp ((θ₀ : ℂ) * I))‖
        rw [he]
      have hint_3pi : (∫ θ₀ in (-3 * π)..(3 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) =
          6 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
        have hi1 : IntervalIntegrable (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖)
            volume (-3 * π) (-π) := hq_exp_cont.intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖)
            volume (-π) π := hq_exp_cont.intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖)
            volume π (3 * π) := hq_exp_cont.intervalIntegrable _ _
        have hi12 : IntervalIntegrable (fun θ₀ : ℝ ↦ ‖q (Complex.exp ((θ₀ : ℂ) * I))‖)
            volume (-3 * π) π := hq_exp_cont.intervalIntegrable _ _
        rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have h1 : (∫ θ₀ in (-3 * π)..(-π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) =
            ∫ θ₀ in (0 : ℝ)..(2 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖ := by
          have h := hF_per.intervalIntegral_add_eq (-3 * π) 0
          have ha : -3 * π + 2 * π = -π := by ring
          have hb : (0 : ℝ) + 2 * π = 2 * π := zero_add _
          rwa [ha, hb] at h
        have h2 : (∫ θ₀ in (-π)..π, ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) =
            ∫ θ₀ in (0 : ℝ)..(2 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖ := by
          have h := hF_per.intervalIntegral_add_eq (-π) 0
          have ha : -π + 2 * π = π := by ring
          have hb : (0 : ℝ) + 2 * π = 2 * π := zero_add _
          rwa [ha, hb] at h
        have h3 : (∫ θ₀ in π..(3 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) =
            ∫ θ₀ in (0 : ℝ)..(2 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖ := by
          have h := hF_per.intervalIntegral_add_eq π 0
          have ha : π + 2 * π = 3 * π := by ring
          have hb : (0 : ℝ) + 2 * π = 2 * π := zero_add _
          rwa [ha, hb] at h
        have hcirc : (∫ θ₀ in (0 : ℝ)..(2 * π), ‖q (Complex.exp ((θ₀ : ℂ) * I))‖) =
            2 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
          rw [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ two_pi_pos.ne']
          simp [circleMap]
        rw [h1, h2, h3, hcirc]
        ring
      rw [hpt, lintegral_indicator measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hq_exp_cont.integrableOn_Icc
          (.of_forall fun _ ↦ norm_nonneg _),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
        hint_3pi]
    have hμ_ann_lint : (∫⁻ w, ENNReal.ofReal ‖q w‖ ∂μ_ann) ≤
        ENNReal.ofReal (18 * π * 400 ^ 2 * 32 * (6 * π) *
          Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) := by
      calc (∫⁻ w, ENNReal.ofReal ‖q w‖ ∂μ_ann)
          = ∫⁻ t in Ioi (0 : ℝ), μ_ann {w : ℂ | t < ‖q w‖} := hlayer_lhs
        _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (18 * π) * volume {θ₀ : ℝ | t < M_sq θ₀} :=
            setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hdist_bound t ht
        _ = ENNReal.ofReal (18 * π) * ∫⁻ t in Ioi (0 : ℝ), volume {θ₀ : ℝ | t < M_sq θ₀} :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (18 * π) * ∫⁻ θ₀ : ℝ, ENNReal.ofReal (M_sq θ₀) := by rw [← hlayer_rhs]
        _ = ENNReal.ofReal (18 * π) *
              (ENNReal.ofReal (400 ^ 2) *
                ∫⁻ θ₀ : ℝ, (TauCeti.maximalFunction volume gTilde θ₀) ^ (2 : ℝ)) := by
            rw [hM_sq_lintegral]
        _ ≤ ENNReal.ofReal (18 * π) *
              (ENNReal.ofReal (400 ^ 2) *
                (ENNReal.ofReal 32 * ∫⁻ θ₀ : ℝ, ‖gTilde θ₀‖ₑ ^ (2 : ℝ))) := by
            gcongr
        _ = ENNReal.ofReal (18 * π * 400 ^ 2 * 32 * (6 * π) *
              Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) := by
            rw [hgTilde_L2]
            repeat rw [← mul_assoc]
            repeat rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    -- Convert `∫⁻ ... ∂μ_ann` to Bochner integral over `A_out` with `log (1/‖z‖) ≤ 2 (1 - ‖z‖²)`
    have hμ_ann_eq_A : (∫⁻ w, ENNReal.ofReal ‖q w‖ ∂μ_ann) =
        ∫⁻ w in A_out, ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖) := by
      have hq_A_aemeas :
          AEMeasurable (fun w : ℂ ↦ ENNReal.ofReal ‖q w‖) (volume.restrict A_out) := by
        have hcont_q : ContinuousOn (fun w : ℂ ↦ ‖q w‖) A_out :=
          (hq.continuousOn.mono (inter_subset_left.trans (ball_subset_ball hR.le))).norm
        exact (hcont_q.aemeasurable hA_meas).ennreal_ofReal
      rw [hμ_ann_eq, lintegral_withDensity_eq_lintegral_mul₀ hρ_meas.aemeasurable hq_A_aemeas]
      refine setLIntegral_congr_fun hA_meas fun w hw ↦ ?_
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
      have hfac_nn : 0 ≤ ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg w])
      simp only [ρ, Pi.mul_apply]
      rw [← ENNReal.ofReal_mul hfac_nn]
    have hint_A_wt : IntegrableOn (fun w ↦ ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖) A_out := by
      have hcont : ContinuousOn (fun w ↦ ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖)
          (closedBall (0 : ℂ) 1) := by
        have h1 : ContinuousOn (fun w ↦ ‖deriv f w‖ ^ 2 * ‖q w‖ * (1 - ‖w‖ ^ 2))
            (closedBall (0 : ℂ) 1) :=
          hprod_cl.mul (continuousOn_const.sub (continuous_norm.continuousOn.pow 2))
        exact h1.congr fun w _ ↦ by ring
      exact (hcont.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
        (inter_subset_left.trans ball_subset_closedBall)
    have hA_wt_le : (∫ w in A_out, ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖) ≤
        18 * π * 400 ^ 2 * 32 * (6 * π) * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
      have hof : ENNReal.ofReal (∫ w in A_out, ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) * ‖q w‖) ≤
          ENNReal.ofReal (18 * π * 400 ^ 2 * 32 * (6 * π) *
            Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_A_wt
          (ae_restrict_of_forall_mem hA_meas fun w hw ↦ by
            have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
            exact mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg w]))
              (norm_nonneg _)),
          ← hμ_ann_eq_A]
        exact hμ_ann_lint
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
    have hlog_le_outer : ∀ z ∈ A_out,
        ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖) ≤
          2 * (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) * ‖q z‖) := by
      intro z hz
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
      have hz_half : 1 / 2 ≤ ‖z‖ := hz.2
      have hz_pos : 0 < ‖z‖ := by linarith
      have h1 : Real.log (1 / ‖z‖) ≤ 1 / ‖z‖ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos hz_pos)
      have h2 : 1 / ‖z‖ - 1 ≤ 2 * (1 - ‖z‖ ^ 2) := by
        rw [div_sub_one hz_pos.ne', div_le_iff₀ hz_pos]
        nlinarith
      have hlog_le : Real.log (1 / ‖z‖) ≤ 2 * (1 - ‖z‖ ^ 2) := h1.trans h2
      have hprod_nn : 0 ≤ ‖deriv f z‖ ^ 2 * ‖q z‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
      have hm := mul_le_mul_of_nonneg_left hlog_le hprod_nn
      linarith
    calc (∫ z in A_out, ‖deriv f z‖ ^ 2 * ‖q z‖ * Real.log (1 / ‖z‖))
        ≤ ∫ z in A_out, 2 * (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) * ‖q z‖) :=
          setIntegral_mono_on (hint_all.mono_set inter_subset_left) (hint_A_wt.const_mul 2)
            hA_meas hlog_le_outer
      _ = 2 * ∫ z in A_out, ‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2) * ‖q z‖ :=
          integral_const_mul _ _
      _ ≤ 2 * (18 * π * 400 ^ 2 * 32 * (6 * π) * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1) :=
          mul_le_mul_of_nonneg_left hA_wt_le zero_le_two
      _ = 2 * (18 * π * 400 ^ 2 * 32 * (6 * π)) * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
          ring
  rw [hsplit_int, wolffCarlesonConst, add_mul]
  linarith [hinner, houter]

end Complex


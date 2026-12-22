/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green's Identity, Wirtinger–Laplacian Relations, and Subharmonic Bounds on the Unit Disc

This module develops the analytic potential-theory foundations for Wolff's proof of Carleson's
corona theorem on the open unit disc `Metric.ball (0 : ℂ) 1`:

* `Complex.integral_laplacian_mul_log_inv_eq`: Green's identity with logarithmic weight
  $$\iint_{\mathbb{D}} \log\frac{1}{\|z\|} \cdot \Delta u(z)\, dA(z) =
    2\pi\left(\mathrm{circleAverage}\ u\ 0\ 1 - u(0)\right)$$
  for any `C²` function `u : ℂ → F` on a disc `ball 0 R` (`R > 1`).
* `Complex.four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian`: the complex Laplacian
  identity `4 * ∂(∂̄ u) = Δ u` for `C²` functions `u : ℂ → ℂ`.
* `Complex.laplacian_norm_sq_holomorphic` and `Complex.laplacian_norm_sq_add_rpow`:
  Laplacian formulas for `‖f‖^2` and `(‖q‖^2 + ε^2)^p` for holomorphic `f, q`.
* `Complex.littlewood_paley_energy_le`: Wolff's `L¹` Littlewood–Paley energy bound
  `∫_𝔻 (‖q'‖^2 / √(‖q‖^2 + ε^2)) log(1/‖z‖) ≤ 2π * circleAverage ‖q‖ 0 1` when `q 0 = 0`.
* `Complex.sqrt_norm_le_planarPoissonIntegral`: subharmonic Poisson majorization
  `√‖q z‖ ≤ planarPoissonIntegral (√‖q ·‖) 0 1 z` on `ball 0 1`.
* `Complex.holomorphic_eq_circleAverage_poissonKernel_smul`: complex-valued Poisson integral
  representation for functions holomorphic on a neighbourhood of `closedBall 0 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate ENNReal

namespace Complex

/-! ### Integrability of the logarithmic Green weight on the unit disc -/

/-- The logarithmic Green weight `z ↦ Real.log (1 / ‖z‖)` is integrable on the open unit disc. -/
theorem integrableOn_log_inv_norm_ball :
    IntegrableOn (fun z : ℂ ↦ Real.log (1 / ‖z‖)) (ball (0 : ℂ) 1) := by
  have hmeas : Measurable (fun z : ℂ ↦ Real.log (1 / ‖z‖)) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hle :
      (∫⁻ p in _root_.polarCoord.target,
          ENNReal.ofReal p.1 *
            (ball (0 : ℂ) 1).indicator (fun z ↦ ‖Real.log (1 / ‖z‖)‖ₑ)
              (Complex.polarCoord.symm p)) ≤
        ∫⁻ _ in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π, (1 : ℝ≥0∞) := by
    rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← lintegral_indicator _root_.polarCoord.open_target.measurableSet]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ _root_.polarCoord.target
    · rw [indicator_of_mem hp]
      have hp1 : 0 < p.1 := hp.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
      by_cases hlt : p.1 < 1
      · have hmem : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := ⟨⟨hp1, hlt⟩, hp.2⟩
        have hball : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact hlt
        rw [indicator_of_mem hmem, indicator_of_mem hball, hnorm]
        have hlog_nn : 0 ≤ Real.log (1 / p.1) :=
          Real.log_nonneg ((one_le_div hp1).mpr hlt.le)
        rw [Real.eNorm_of_nonneg hlog_nn, ← ENNReal.ofReal_mul hp1.le]
        have hmul_le : p.1 * Real.log (1 / p.1) ≤ 1 := by
          have h1 : Real.log (1 / p.1) ≤ 1 / p.1 :=
            (Real.log_le_sub_one_of_pos (div_pos one_pos hp1)).trans (by linarith)
          calc p.1 * Real.log (1 / p.1) ≤ p.1 * (1 / p.1) :=
                mul_le_mul_of_nonneg_left h1 hp1.le
            _ = 1 := mul_one_div_cancel hp1.ne'
        exact (ENNReal.ofReal_le_ofReal hmul_le).trans (by simp)
      · have hnotball : Complex.polarCoord.symm p ∉ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact hlt
        rw [indicator_of_notMem hnotball, mul_zero]
        exact bot_le
    · rw [indicator_of_notMem hp]
      exact bot_le
  refine hle.trans_lt ?_
  rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Any continuous function on `closedBall 0 1` multiplied by `Real.log (1 / ‖z‖)` is integrable
on `ball 0 1`. -/
theorem integrableOn_log_inv_norm_smul_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℂ → F} (hg : ContinuousOn g (closedBall (0 : ℂ) 1)) :
    IntegrableOn (fun z : ℂ ↦ Real.log (1 / ‖z‖) • g z) (ball (0 : ℂ) 1) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg
  refine (integrableOn_log_inv_norm_ball.const_mul M).mono' ?_ ?_
  · exact (Measurable.aestronglyMeasurable
      (by fun_prop : Measurable fun z : ℂ ↦ Real.log (1 / ‖z‖))).smul
      ((hg.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
      · simp [← h0]
      · exact Real.log_nonneg ((one_le_div hpos).mpr hzn.le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlog_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM z (ball_subset_closedBall hz)) hlog_nn

/-! ### Green's identity on the unit disc -/

/-- The rotation-by-`-I` continuous real-linear map on `ℂ`. -/
private def negIRotCLM : ℂ →L[ℝ] ℂ :=
  ((-Complex.I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

@[simp]
private lemma negIRotCLM_apply (v : ℂ) : negIRotCLM v = -Complex.I * v := by
  simp [negIRotCLM]

/-- Given a `C²` function `u : ℂ → F` on `ball 0 R` (`R > 1`), the integral of its Laplacian
over `closedBall 0 r` (`0 ≤ r ≤ 1`) equals `r` times the circle integral of the radial derivative
`D u (r e^{iθ}) (e^{iθ})`. -/
private theorem integral_laplacian_closedBall_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : ℂ → F} {R r : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) R)) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ z in closedBall (0 : ℂ) r, Δ u z) =
      r • ∫ θ in -π..π, fderiv ℝ u (circleMap 0 r θ) (Complex.exp (θ * I)) := by
  let L₁ : (ℂ →L[ℝ] F) →L[ℝ] (ℂ →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ F).flip negIRotCLM
  let L₂ : (ℂ →L[ℝ] F) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] F) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := F) (0 : Fin 1))
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  let L : (ℂ →L[ℝ] F) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] F) := L₂.comp L₁
  let ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F := fun z ↦ L (fderiv ℝ u z)
  have hω_apply (z v : ℂ) : ω z (fun _ ↦ v) = fderiv ℝ u z (-Complex.I * v) := by
    simp [ω, L, L₁, L₂]
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R :=
    closedBall_subset_ball (hr1.trans_lt hR)
  have hω_cd : ∀ z ∈ closedBall (0 : ℂ) r, ContDiffAt ℝ 1 ω z := fun z hz ↦ by
    have hu_at : ContDiffAt ℝ 2 u z := hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ u) z := hu_at.fderiv_right (by norm_num)
    exact L.contDiff.contDiffAt.comp z hdf
  have hstokes := TauCeti.integral_extDeriv_closedBall (z₀ := 0) (r := r) hr0 hω_cd
  have hcurl : EqOn (fun z ↦ extDeriv ω z ![1, I]) (fun z ↦ Δ u z) (closedBall (0 : ℂ) r) := by
    intro z hz
    dsimp only
    have hu_at : ContDiffAt ℝ 2 u z := hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))
    have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt ((hω_cd z hz).differentiableAt one_ne_zero),
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdf]
    have h1 : (fun y ↦ ω y (fun _ ↦ I)) = fun y ↦ fderiv ℝ u y 1 := by
      funext y; simp [hω_apply]
    have h2 : (fun y ↦ ω y (fun _ ↦ 1)) = fun y ↦ -(fderiv ℝ u y I) := by
      funext y
      rw [hω_apply, mul_one, map_neg]
    rw [h1, h2, fderiv_fun_neg, neg_apply, sub_neg_eq_add]
  rw [setIntegral_congr_fun measurableSet_closedBall hcurl] at hstokes
  rw [hstokes, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [hω_apply]
  have hv : -Complex.I * (circleMap 0 r θ * I) = r • Complex.exp (θ * I) := by
    simp only [circleMap, zero_add, Complex.real_smul]
    ring_nf
    simp [Complex.I_sq]
  rw [hv, map_smul]

/-- **Green's identity on the open unit disc with logarithmic weight.**
For any `C²` function `u : ℂ → F` on `ball 0 R` (`1 < R`) valued in a real Banach space `F`,
$$\iint_{\mathbb{D}} \log\frac{1}{\|z\|} \cdot \Delta u(z)\, dA(z) =
  2\pi \cdot \left(\mathrm{circleAverage}\ u\ 0\ 1 - u(0)\right).$$ -/
theorem integral_laplacian_mul_log_inv_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {u : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) R)) :
    (∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) • Δ u z) =
      (2 * π) • (Real.circleAverage u 0 1 - u 0) := by
  let F_avg : ℝ → F := fun r ↦ ∫ θ in -π..π, u (circleMap 0 r θ)
  let Φ : ℝ → F := fun s ↦ ∫ θ in -π..π, Δ u (circleMap 0 s θ)
  let H : ℝ → F := fun r ↦ ∫ s in (0 : ℝ)..r, s • Φ s
  have hsub_cl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hcircle_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
    simp only [circleMap, zero_add, ← Complex.ofRealCLM_apply]
    fun_prop
  have hmaps_open : MapsTo (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2)
      (Ioo (-R) R ×ˢ uIcc (-π) π) (ball (0 : ℂ) R) := by
    rintro ⟨s, θ⟩ ⟨hs, _⟩
    simpa [mem_ball_zero_iff, abs_lt] using hs
  -- Continuity of `Δ u` on `ball 0 R`
  have hΔ_cont : ContinuousOn (Δ u) (ball (0 : ℂ) R) := by
    intro z hz
    have hu_at : ContDiffAt ℝ 2 u z := hu.contDiffAt (isOpen_ball.mem_nhds hz)
    have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
      ((hu_at.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt
    let trL : (ℂ →L[ℝ] ℂ →L[ℝ] F) →L[ℝ] F :=
      (ContinuousLinearMap.apply ℝ F (1 : ℂ)).comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] F) 1) +
      (ContinuousLinearMap.apply ℝ F I).comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] F) I)
    have htr : Δ u =ᶠ[𝓝 z] fun w ↦ trL (fderiv ℝ (fderiv ℝ u) w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hw2 : ContDiffAt ℝ 2 u w := hu.contDiffAt (isOpen_ball.mem_nhds hw)
      have hdw : DifferentiableAt ℝ (fderiv ℝ u) w :=
        (hw2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdw]
      simp [trL, fderiv_clm_apply hdw (differentiableAt_const _)]
    exact ((trL.continuous.continuousAt.comp hD2).congr htr.symm).continuousWithinAt
  have hΔ_cl : ContinuousOn (Δ u) (closedBall (0 : ℂ) 1) := hΔ_cont.mono hsub_cl
  -- `Φ` is continuous on `(-R, R)` (hence on `[0, 1]`)
  have hΦ_cont_open : ContinuousOn Φ (Ioo (-R) R) := by
    have hcd0 : ContDiffOn ℝ ((0 : ℕ∞) : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ Δ u (circleMap 0 p.1 p.2)) (Ioo (-R) R ×ˢ uIcc (-π) π) := by
      rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
      exact hΔ_cont.comp hcircle_cd.continuous.continuousOn hmaps_open
    exact (hcd0.parametric_intervalIntegral isOpen_Ioo).continuousOn
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    hΦ_cont_open.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt hR⟩
  -- `F_avg` is continuous on `[0, 1]` and has derivative `∫ θ, D u(r e^{iθ})(e^{iθ})` on `(-R, R)`
  have hF_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u (circleMap 0 p.1 p.2))
      (Ioo (-R) R ×ˢ uIcc (-π) π) :=
    (hu.of_le (by norm_num)).comp (hcircle_cd.of_le (by norm_num)).contDiffOn hmaps_open
  have hF_cont : ContinuousOn F_avg (Icc 0 1) :=
    ((hF_cd.parametric_intervalIntegral isOpen_Ioo).continuousOn).mono
      fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt hR⟩
  have hF_deriv : ∀ r ∈ Ioo (-R) R,
      HasDerivAt F_avg (∫ θ in -π..π, fderiv ℝ u (circleMap 0 r θ) (Complex.exp (θ * I))) r := by
    intro r hr
    have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun s θ ↦ u (circleMap 0 s θ)) (isOpen_Ioo.mem_nhds hr) hF_cd
    have hderiv := hfderiv.hasDerivAt
    refine hderiv.congr_deriv ?_
    have heval : (∫ θ in -π..π, fderiv ℝ (fun s ↦ u (circleMap 0 s θ)) r) (1 : ℝ) =
        ∫ θ in -π..π, fderiv ℝ (fun s ↦ u (circleMap 0 s θ)) r (1 : ℝ) := by
      have hint : IntervalIntegrable (fun θ ↦ fderiv ℝ (fun s ↦ u (circleMap 0 s θ)) r)
          volume (-π) π := by
        have hcont_f : ContinuousOn (fun θ ↦ fderiv ℝ (fun s ↦ u (circleMap 0 s θ)) r)
            (uIcc (-π) π) := by
          have hfd_cont : ContinuousOn (fderiv ℝ u) (ball (0 : ℂ) R) := fun w hw ↦
            ((hu.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right (m := 1)
              (by norm_num)).continuousAt.continuousWithinAt
          have h2 : ContinuousOn
              (fun θ ↦ (fderiv ℝ u (circleMap 0 r θ)).comp
                ((ContinuousLinearMap.id ℝ ℝ).smulRight (Complex.exp (θ * I))))
              (uIcc (-π) π) := by
            have ha : ContinuousOn (fun θ ↦ fderiv ℝ u (circleMap 0 r θ)) (uIcc (-π) π) :=
              hfd_cont.comp (hcircle_cd.continuous.comp
                (continuous_const.prodMk continuous_id)).continuousOn
                fun θ hθ ↦ hmaps_open (x := (r, θ)) ⟨hr, hθ⟩
            have hb : Continuous (fun θ : ℝ ↦
                (ContinuousLinearMap.id ℝ ℝ).smulRight (Complex.exp (θ * I))) := by
              let S : ℂ →L[ℝ] (ℝ →L[ℝ] ℂ) :=
                ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)
              exact S.continuous.comp (by fun_prop)
            exact (ContinuousLinearMap.compL ℝ ℝ ℂ F).continuous₂.comp_continuousOn
              (ha.prodMk hb.continuousOn)
          refine h2.congr fun θ hθ ↦ ?_
          have hcm : HasFDerivAt (fun s : ℝ ↦ circleMap 0 s θ)
              ((ContinuousLinearMap.id ℝ ℝ).smulRight (Complex.exp (θ * I))) r := by
            simpa [circleMap, Complex.real_smul] using
              (hasFDerivAt_id r).smul_const (Complex.exp (θ * I))
          have hu_at : DifferentiableAt ℝ u (circleMap 0 r θ) :=
            (hu.contDiffAt (isOpen_ball.mem_nhds
              (hmaps_open (x := (r, θ)) ⟨hr, hθ⟩))).differentiableAt (by norm_num)
          exact (hu_at.hasFDerivAt.comp r hcm).fderiv
        exact hcont_f.intervalIntegrable
      exact ((ContinuousLinearMap.apply ℝ F (1 : ℝ)).intervalIntegral_comp_comm hint).symm
    rw [heval]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hcm : HasFDerivAt (fun s : ℝ ↦ circleMap 0 s θ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (Complex.exp (θ * I))) r := by
      simpa [circleMap, Complex.real_smul] using
        (hasFDerivAt_id r).smul_const (Complex.exp (θ * I))
    have hu_at : DifferentiableAt ℝ u (circleMap 0 r θ) :=
      (hu.contDiffAt (isOpen_ball.mem_nhds
        (hmaps_open (x := (r, θ)) ⟨hr, hθ⟩))).differentiableAt (by norm_num)
    rw [show (fun s ↦ u (circleMap 0 s θ)) = u ∘ fun s ↦ circleMap 0 s θ from rfl,
      (hu_at.hasFDerivAt.comp r hcm).fderiv]
    simp
  -- For `0 ≤ r ≤ 1`, `H r = r • F_avg' r`
  have hH_eq : ∀ r ∈ Icc (0 : ℝ) 1,
      H r = r • ∫ θ in -π..π, fderiv ℝ u (circleMap 0 r θ) (Complex.exp (θ * I)) := by
    intro r hr
    have hset : {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r} = closedBall (0 : ℂ) r := by
      ext z; simp
    have hpolar := TauCeti.integral_annulus_eq_integral_circleMap (f := Δ u) (z₀ := 0)
      le_rfl hr.1 (hset.symm ▸ (hΔ_cl.mono (closedBall_subset_closedBall hr.2)).integrableOn_compact
        (isCompact_closedBall (0 : ℂ) r))
    rw [hset] at hpolar
    dsimp only [H, Φ]
    rw [← hpolar]
    exact integral_laplacian_closedBall_eq hR hu hr.1 hr.2
  -- For any `ε ∈ (0, 1]`, FTC on `[ε, 1]` gives the truncated Green formula
  have htrunc : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∫ r in ε..1, (-(r * Real.log r)) • Φ r) =
        F_avg 1 - F_avg ε + (Real.log ε) • H ε := by
    intro ε hε
    let G : ℝ → F := fun r ↦ F_avg r - (Real.log r) • H r
    have hG_deriv : ∀ r ∈ uIcc ε 1, HasDerivAt G ((-(r * Real.log r)) • Φ r) r := by
      intro r hr
      rw [uIcc_of_le hε.2] at hr
      have hr_pos : 0 < r := hε.1.trans_le hr.1
      have hr_open : r ∈ Ioo (-R) R := ⟨by linarith, hr.2.trans_lt hR⟩
      have hF' : HasDerivAt F_avg (r⁻¹ • H r) r := by
        have h1 := hF_deriv r hr_open
        rw [hH_eq r ⟨hr_pos.le, hr.2⟩, inv_smul_smul₀ hr_pos.ne']
        exact h1
      have hH' : HasDerivAt H (r • Φ r) r := by
        have hint : IntervalIntegrable (fun s ↦ s • Φ s) volume 0 r :=
          ((continuousOn_id.smul hΦ_cont).mono
            (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr_pos.le
        have hcont_at : ContinuousAt (fun s ↦ s • Φ s) r :=
          (continuousOn_id.smul hΦ_cont_open).continuousAt (isOpen_Ioo.mem_nhds hr_open)
        have hsmf : StronglyMeasurableAtFilter (fun s ↦ s • Φ s) (𝓝 r) volume :=
          (continuousOn_id.smul hΦ_cont_open).stronglyMeasurableAtFilter isOpen_Ioo r hr_open
        exact intervalIntegral.integral_hasDerivAt_right hint hsmf hcont_at
      have hlog' : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr_pos.ne'
      have hsub' := hF'.sub (hlog'.smul hH')
      refine hsub'.congr_deriv ?_
      rw [smul_smul, mul_comm (Real.log r) r]
      module
    have hint_rhs : IntervalIntegrable (fun r ↦ (-(r * Real.log r)) • Φ r) volume ε 1 := by
      have hcont : ContinuousOn (fun r ↦ (-(r * Real.log r)) • Φ r) (Icc ε 1) :=
        (Real.continuous_mul_log.neg.continuousOn).smul
          (hΦ_cont.mono (Icc_subset_Icc_left hε.1.le))
      exact hcont.intervalIntegrable_of_Icc hε.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_rhs
    rw [hftc]
    simp only [G, Real.log_one, zero_smul, sub_zero, sub_sub_eq_add_sub]
    abel
  -- Take the limit as `ε → 0⁺`
  have hcont_integrand : ContinuousOn (fun r ↦ (-(r * Real.log r)) • Φ r) (Icc 0 1) :=
    Real.continuous_mul_log.neg.continuousOn.smul hΦ_cont
  have hlhs_lim : Tendsto (fun ε ↦ ∫ r in ε..1, (-(r * Real.log r)) • Φ r)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in (0 : ℝ)..1, (-(r * Real.log r)) • Φ r)) := by
    have hint_uIcc : IntegrableOn (fun r ↦ (-(r * Real.log r)) • Φ r) (uIcc 0 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact hcont_integrand.integrableOn_compact isCompact_Icc
    have hcp : ContinuousOn (fun ε ↦ ∫ r in ε..1, (-(r * Real.log r)) • Φ r) (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval_left hint_uIcc
    rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact (hcp 0 (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hF0 : F_avg 0 = (2 * π) • u 0 := by
    have hconst : (fun θ : ℝ ↦ u (circleMap 0 0 θ)) = fun _ ↦ u 0 := by
      funext θ; simp [circleMap_zero_radius]
    simp only [F_avg, hconst, intervalIntegral.integral_const, sub_neg_eq_add]
    congr 1; ring
  have hF_lim : Tendsto F_avg (𝓝[>] (0 : ℝ)) (𝓝 ((2 * π) • u 0)) := by
    rw [← hF0, ← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact (hF_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hlogH_lim : Tendsto (fun ε ↦ (Real.log ε) • H ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖(Real.log ε) • H ε‖ ≤ M * |ε * Real.log ε| := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hHnorm : ‖H ε‖ ≤ M * ε := by
        calc ‖∫ s in (0 : ℝ)..ε, s • Φ s‖
            ≤ ∫ s in (0 : ℝ)..ε, ‖s • Φ s‖ :=
              intervalIntegral.norm_integral_le_integral_norm hε.1.le
          _ ≤ ∫ _ in (0 : ℝ)..ε, M := by
              refine intervalIntegral.integral_mono_on hε.1.le ?_ intervalIntegrable_const ?_
              · exact (((continuousOn_id.smul hΦ_cont).mono
                  (Icc_subset_Icc_right hε.2.le)).norm).intervalIntegrable_of_Icc hε.1.le
              · intro s hs
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
                calc s * ‖Φ s‖ ≤ 1 * M :=
                      mul_le_mul (hs.2.trans hε.2.le)
                        (hM s ⟨hs.1, hs.2.trans hε.2.le⟩) (norm_nonneg _) zero_le_one
                  _ = M := one_mul M
          _ = M * ε := by simp [mul_comm]
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.log ε| * ‖H ε‖ ≤ |Real.log ε| * (M * ε) :=
            mul_le_mul_of_nonneg_left hHnorm (abs_nonneg _)
        _ = M * (ε * |Real.log ε|) := by ring
        _ = M * |ε * Real.log ε| := by rw [abs_mul, abs_of_pos hε.1]
    have hzero : Tendsto (fun ε : ℝ ↦ M * |ε * Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ M * |ε * Real.log ε|) :=
        continuous_const.mul Real.continuous_mul_log.abs
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero
  have hrhs_lim : Tendsto (fun ε ↦ F_avg 1 - F_avg ε + (Real.log ε) • H ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (F_avg 1 - (2 * π) • u 0 + 0)) :=
    (tendsto_const_nhds.sub hF_lim).add hlogH_lim
  have h01_eq : (∫ r in (0 : ℝ)..1, (-(r * Real.log r)) • Φ r) =
      F_avg 1 - (2 * π) • u 0 := by
    have hlim_eq := tendsto_nhds_unique
      (hlhs_lim.congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        exact htrunc ε ⟨hε.1, hε.2.le⟩))
      hrhs_lim
    simpa using hlim_eq
  -- Connect `F_avg 1 - (2 * π) • u 0` to `circleAverage`
  have hF1 : F_avg 1 = (2 * π) • Real.circleAverage u 0 1 := by
    rw [Real.circleAverage_eq_integral_add (-π), smul_inv_smul₀ two_pi_pos.ne',
      intervalIntegral.integral_comp_add_right (fun θ ↦ u (circleMap 0 1 θ))]
    have hlo : (0 : ℝ) + -π = -π := by ring
    have hhi : 2 * π + -π = π := by ring
    rw [hlo, hhi]
  -- Connect the radial integral to the 2D integral over `ball 0 1` via polar Fubini
  have hint_ball : Integrable ((ball (0 : ℂ) 1).indicator
      (fun z ↦ Real.log (1 / ‖z‖) • Δ u z)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_log_inv_norm_smul_of_continuousOn hΔ_cl)
  have h2d : (∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) • Δ u z) =
      ∫ r in (0 : ℝ)..1, (-(r * Real.log r)) • Φ r := by
    rw [← integral_indicator measurableSet_ball, hint_ball.integral_eq_integral_circleMap 0]
    have hIoi : (∫ r in Ioi (0 : ℝ), r • ∫ θ in -π..π,
          (ball (0 : ℂ) 1).indicator (fun z ↦ Real.log (1 / ‖z‖) • Δ u z) (circleMap 0 r θ)) =
        ∫ r in Ioo (0 : ℝ) 1, (-(r * Real.log r)) • Φ r := by
      have hinter : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 :=
        inter_eq_right.mpr fun _ h ↦ h.1
      rw [← hinter, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := mem_Ioi.mp hr
      by_cases hr1 : r < 1
      · rw [indicator_of_mem (s := Ioo (0 : ℝ) 1) ⟨hr0, hr1⟩]
        have hinner : (∫ θ in -π..π, (ball (0 : ℂ) 1).indicator
              (fun z ↦ Real.log (1 / ‖z‖) • Δ u z) (circleMap 0 r θ)) =
            Real.log (1 / r) • Φ r := by
          rw [← intervalIntegral.integral_smul]
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
            simpa [mem_ball_zero_iff, abs_of_pos hr0] using hr1
          rw [indicator_of_mem hmem, norm_circleMap_zero, abs_of_pos hr0]
        rw [hinner, smul_smul]
        congr 1
        rw [one_div, Real.log_inv]
        ring
      · rw [indicator_of_notMem (s := Ioo (0 : ℝ) 1) (fun h ↦ hr1 h.2)]
        have hzero : (∫ θ in -π..π, (ball (0 : ℂ) 1).indicator
              (fun z ↦ Real.log (1 / ‖z‖) • Δ u z) (circleMap 0 r θ)) = 0 := by
          calc (∫ θ in -π..π, (ball (0 : ℂ) 1).indicator
                (fun z ↦ Real.log (1 / ‖z‖) • Δ u z) (circleMap 0 r θ))
              = ∫ _θ in -π..π, (0 : F) := intervalIntegral.integral_congr fun θ _ ↦ by
                  have hnot : circleMap 0 r θ ∉ ball (0 : ℂ) 1 := by
                    simpa [mem_ball_zero_iff, abs_of_pos hr0] using hr1
                  exact indicator_of_notMem hnot _
            _ = 0 := intervalIntegral.integral_zero
        rw [hzero, smul_zero]
    rw [hIoi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [h2d, h01_eq, hF1, ← smul_sub]

/-! ### Complex Wirtinger–Laplacian identity -/

/-- For a `C²` complex-valued function `u : ℂ → ℂ`, `4 * ∂(∂̄ u)(z)(1) = Δ u z`. -/
theorem four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    4 * TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv u w 1) z 1 = Δ u z := by
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hbar := hu.hasFDerivAt_conjWirtingerDeriv_apply (1 : ℂ)
  rw [TauCeti.wirtingerDeriv_apply, hbar.fderiv,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD]
  have h1 : fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 = fderiv ℝ (fderiv ℝ u) z 1 1 := by
    rw [fderiv_clm_apply hD (differentiableAt_const _)]; simp
  have h2 : fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I = fderiv ℝ (fderiv ℝ u) z I I := by
    rw [fderiv_clm_apply hD (differentiableAt_const _)]; simp
  rw [h1, h2]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, mul_one,
    hsymm I 1]
  ring_nf
  simp [Complex.I_sq]

/-- The Laplacian commutes with `Complex.ofReal : ℝ → ℂ` on `C²` real-valued functions. -/
theorem laplacian_ofReal_comp {v : ℂ → ℝ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z) :
    Δ (fun w ↦ (v w : ℂ)) z = ((Δ v z : ℝ) : ℂ) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hvC : ContDiffAt ℝ 2 (fun w ↦ (v w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hv
  have hDC : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ (v w : ℂ))) z :=
    (hvC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hDC,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD,
    Complex.ofReal_add]
  have hcomp (d : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (v y : ℂ)) w d) z d =
      ((fderiv ℝ (fun w ↦ fderiv ℝ v w d) z d : ℝ) : ℂ) := by
    have heq : (fun w ↦ fderiv ℝ (fun y ↦ (v y : ℂ)) w d) =ᶠ[𝓝 z]
        fun w ↦ Complex.ofRealCLM (fderiv ℝ v w d) := by
      filter_upwards [hv.eventually (by norm_num)] with w hw
      have hdw : DifferentiableAt ℝ v w := hw.differentiableAt (by norm_num)
      rw [show (fun y ↦ (v y : ℂ)) = Complex.ofRealCLM ∘ v from rfl,
        fderiv_comp w Complex.ofRealCLM.differentiableAt hdw]
      simp
    rw [heq.fderiv_eq,
      show (fun w ↦ Complex.ofRealCLM (fderiv ℝ v w d)) =
        Complex.ofRealCLM ∘ (fun w ↦ fderiv ℝ v w d) from rfl,
      fderiv_comp z Complex.ofRealCLM.differentiableAt
        (hD.clm_apply (differentiableAt_const d))]
    simp
  rw [hcomp 1, hcomp I]

/-! ### Wirtinger derivatives of holomorphic conjugates and real compositions -/

/-- For a complex-differentiable function `q` at `z`, `∂(conj ∘ q)(z)(1) = 0`. -/
theorem wirtingerDeriv_conj_holomorphic {q : ℂ → ℂ} {z : ℂ} (hq : DifferentiableAt ℂ q z) :
    TauCeti.wirtingerDeriv (fun w ↦ conj (q w)) z 1 = 0 := by
  have hfd : HasFDerivAt (fun w ↦ conj (q w))
      (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ q z).restrictScalars ℝ)) z := by
    have hqR : HasFDerivAt q ((fderiv ℂ q z).restrictScalars ℝ) z :=
      (hq.hasFDerivAt).restrictScalars ℝ
    exact Complex.conjCLE.hasFDerivAt.comp z hqR
  rw [TauCeti.wirtingerDeriv_apply, hfd.fderiv]
  have hI : fderiv ℂ q z I = I * fderiv ℂ q z 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ q z).map_smul I (1 : ℂ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, mul_one, hI,
    map_mul, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]

/-- For a complex-differentiable function `q` at `z`, `∂̄(conj ∘ q)(z)(1) = conj (deriv q z)`. -/
theorem conjWirtingerDeriv_conj_holomorphic {q : ℂ → ℂ} {z : ℂ} (hq : DifferentiableAt ℂ q z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ conj (q w)) z 1 = conj (deriv q z) := by
  have hfd : HasFDerivAt (fun w ↦ conj (q w))
      (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ q z).restrictScalars ℝ)) z := by
    have hqR : HasFDerivAt q ((fderiv ℂ q z).restrictScalars ℝ) z :=
      (hq.hasFDerivAt).restrictScalars ℝ
    exact Complex.conjCLE.hasFDerivAt.comp z hqR
  rw [TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
  have h1 : fderiv ℂ q z 1 = deriv q z := rfl
  have hI : fderiv ℂ q z I = I * deriv q z := by
    simpa only [smul_eq_mul, mul_one, h1] using (fderiv ℂ q z).map_smul I (1 : ℂ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, mul_one, h1, hI,
    map_mul, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Chain rule for `wirtingerDeriv` of a real function composed with a real-valued `g : ℂ → ℝ`. -/
theorem wirtingerDeriv_ofReal_comp_real {φ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ (g z)) (hg : DifferentiableAt ℝ g z) :
    TauCeti.wirtingerDeriv (fun w ↦ (φ (g w) : ℂ)) z 1 =
      ((deriv φ (g z) : ℝ) : ℂ) * TauCeti.wirtingerDeriv (fun w ↦ (g w : ℂ)) z 1 := by
  have h1 : fderiv ℝ (fun w ↦ (φ (g w) : ℂ)) z =
      Complex.ofRealCLM.comp ((fderiv ℝ φ (g z)).comp (fderiv ℝ g z)) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hφ.hasFDerivAt.comp z hg.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun w ↦ (g w : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ g z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, h1, h2]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    fderiv_eq_smul_deriv, Complex.ofReal_mul]
  ring

/-- Chain rule for `conjWirtingerDeriv` of a real function composed with a real-valued
`g : ℂ → ℝ`. -/
theorem conjWirtingerDeriv_ofReal_comp_real {φ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ (g z)) (hg : DifferentiableAt ℝ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (φ (g w) : ℂ)) z 1 =
      ((deriv φ (g z) : ℝ) : ℂ) * TauCeti.conjWirtingerDeriv (fun w ↦ (g w : ℂ)) z 1 := by
  have h1 : fderiv ℝ (fun w ↦ (φ (g w) : ℂ)) z =
      Complex.ofRealCLM.comp ((fderiv ℝ φ (g z)).comp (fderiv ℝ g z)) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hφ.hasFDerivAt.comp z hg.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun w ↦ (g w : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ g z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, h1, h2]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    fderiv_eq_smul_deriv, Complex.ofReal_mul]
  ring

/-! ### Laplacian of `‖f‖^2` and `(‖q‖^2 + ε^2)^p` for holomorphic functions -/

/-- For a holomorphic function `f` on an open neighbourhood of `z`,
`Δ (‖f ·‖^2) z = 4 * ‖f' z‖^2`. -/
theorem laplacian_norm_sq_holomorphic {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    Δ (fun w ↦ ‖f w‖ ^ 2) z = 4 * ‖deriv f z‖ ^ 2 := by
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hf_cd : ContDiffAt ℝ 2 f z := (han z hz).contDiffAt.restrict_scalars ℝ
  have hnorm_eq : (fun w ↦ ((‖f w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ f w * conj (f w) := by
    funext w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hv_cd : ContDiffAt ℝ 2 (fun w ↦ ‖f w‖ ^ 2) z := by
    have hre : (fun w ↦ ‖f w‖ ^ 2) = fun w ↦ Complex.reCLM (f w * conj (f w)) := by
      funext w
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre]
    exact Complex.reCLM.contDiff.contDiffAt.comp z
      (hf_cd.mul (Complex.conjCLE.contDiff.contDiffAt.comp z hf_cd))
  have hvC_cd : ContDiffAt ℝ 2 (fun w ↦ ((‖f w‖ ^ 2 : ℝ) : ℂ)) z :=
    by simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.contDiffAt.comp z hv_cd
  have hC : ((Δ (fun w ↦ ‖f w‖ ^ 2) z : ℝ) : ℂ) = ((4 * ‖deriv f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← laplacian_ofReal_comp hv_cd,
      ← four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hvC_cd]
    have hbar_ev : (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ)) w 1) =ᶠ[𝓝 z]
        fun w ↦ f w * conj (deriv f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hfw : DifferentiableAt ℂ f w := hf.differentiableAt (hU.mem_nhds hw)
      have hfwR : DifferentiableAt ℝ f w := hfw.restrictScalars ℝ
      have hcR : DifferentiableAt ℝ (fun y ↦ conj (f y)) w :=
        Complex.conjCLE.differentiableAt.comp w hfwR
      rw [hnorm_eq, TauCeti.conjWirtingerDeriv_fun_mul hfwR hcR]
      simp [hfw.conjWirtingerDeriv_eq_zero, conjWirtingerDeriv_conj_holomorphic hfw]
    rw [hbar_ev.wirtingerDeriv_eq]
    have hfz : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
    have hdfz : DifferentiableAt ℂ (deriv f) z := (han z hz).deriv.differentiableAt
    have hmul := TauCeti.wirtingerDeriv_smul_apply (c := f) (g := fun w ↦ conj (deriv f w))
      (hfz.restrictScalars ℝ) (Complex.conjCLE.differentiableAt.comp z (hdfz.restrictScalars ℝ)) 1
    simp only [smul_eq_mul] at hmul
    have h1 : fderiv ℂ f z 1 = deriv f z := rfl
    rw [hmul, wirtingerDeriv_conj_holomorphic hdfz, hfz.wirtingerDeriv_eq_fderiv,
      h1, mul_zero, zero_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  exact Complex.ofReal_injective hC

/-- Smoothness of `w ↦ (‖q w‖ ^ 2 + ε ^ 2) ^ p` on an open set `U` where `q` is holomorphic and
`ε ≠ 0`. -/
theorem contDiffOn_norm_sq_add_rpow {q : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hq : DifferentiableOn ℂ q U) {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) :
    ContDiffOn ℝ 2 (fun w ↦ (‖q w‖ ^ 2 + ε ^ 2) ^ p) U := by
  intro z hz
  have hq_cd : ContDiffAt ℝ 2 q z := ((hq.analyticOnNhd hU z hz).contDiffAt).restrict_scalars ℝ
  have hr_cd : ContDiffAt ℝ 2 (fun w ↦ ‖q w‖ ^ 2 + ε ^ 2) z := by
    have hre : (fun w ↦ ‖q w‖ ^ 2 + ε ^ 2) = fun w ↦ Complex.reCLM (q w * conj (q w)) + ε ^ 2 := by
      funext w
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre]
    exact (Complex.reCLM.contDiff.contDiffAt.comp z
      (hq_cd.mul (Complex.conjCLE.contDiff.contDiffAt.comp z hq_cd))).add contDiffAt_const
  have hpos : 0 < ‖q z‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  exact ((Real.contDiffAt_rpow_const (p := p) (x := ‖q z‖ ^ 2 + ε ^ 2)
    (Or.inl hpos.ne')).comp z hr_cd).contDiffWithinAt

/-- Unified Laplacian formula for `(‖q w‖ ^ 2 + ε ^ 2) ^ p` where `q` is holomorphic on open `U`
and `ε ≠ 0`:
$$\Delta\big((\|q\|^2 + \varepsilon^2)^p\big)(z) =
  4 p (\|q(z)\|^2 + \varepsilon^2)^{p - 2} \|q'(z)\|^2 (p \|q(z)\|^2 + \varepsilon^2).$$ -/
theorem laplacian_norm_sq_add_rpow {q : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hq : DifferentiableOn ℂ q U) {ε : ℝ} (hε : ε ≠ 0) (p : ℝ) {z : ℂ} (hz : z ∈ U) :
    Δ (fun w ↦ (‖q w‖ ^ 2 + ε ^ 2) ^ p) z =
      4 * p * (‖q z‖ ^ 2 + ε ^ 2) ^ (p - 2) * ‖deriv q z‖ ^ 2 * (p * ‖q z‖ ^ 2 + ε ^ 2) := by
  let r : ℂ → ℝ := fun w ↦ ‖q w‖ ^ 2 + ε ^ 2
  have hr_pos : ∀ w, 0 < r w := fun w ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have han : AnalyticOnNhd ℂ q U := hq.analyticOnNhd hU
  have hr_cd : ∀ w ∈ U, ContDiffAt ℝ 2 r w := fun w hw ↦ by
    have hq_cd : ContDiffAt ℝ 2 q w := ((han w hw).contDiffAt).restrict_scalars ℝ
    have hre : r = fun y ↦ Complex.reCLM (q y * conj (q y)) + ε ^ 2 := by
      funext y
      simp only [r]
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre]
    exact (Complex.reCLM.contDiff.contDiffAt.comp w
      (hq_cd.mul (Complex.conjCLE.contDiff.contDiffAt.comp w hq_cd))).add contDiffAt_const
  have hrC_eq : (fun w ↦ (r w : ℂ)) = (fun w ↦ q w * conj (q w)) + fun _ ↦ (ε : ℂ) ^ 2 := by
    funext w; simp only [r, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbar_r : ∀ w ∈ U, TauCeti.conjWirtingerDeriv (fun y ↦ (r y : ℂ)) w 1 =
      q w * conj (deriv q w) := by
    intro w hw
    have hqw : DifferentiableAt ℂ q w := hq.differentiableAt (hU.mem_nhds hw)
    have hqwR : DifferentiableAt ℝ q w := hqw.restrictScalars ℝ
    have hcR : DifferentiableAt ℝ (fun y ↦ conj (q y)) w :=
      Complex.conjCLE.differentiableAt.comp w hqwR
    rw [hrC_eq, TauCeti.conjWirtingerDeriv_add (g₁ := fun w ↦ q w * conj (q w))
      (g₂ := fun _ ↦ (ε : ℂ) ^ 2) (hqwR.mul hcR) (differentiableAt_const _)]
    have hconst : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ ((ε : ℂ) ^ 2)) w 1 = 0 := by
      simp
    rw [add_apply, hconst, add_zero, TauCeti.conjWirtingerDeriv_fun_mul hqwR hcR]
    simp [hqw.conjWirtingerDeriv_eq_zero, conjWirtingerDeriv_conj_holomorphic hqw]
  have hdel_r : ∀ w ∈ U, TauCeti.wirtingerDeriv (fun y ↦ (r y : ℂ)) w 1 =
      deriv q w * conj (q w) := by
    intro w hw
    have hqw : DifferentiableAt ℂ q w := hq.differentiableAt (hU.mem_nhds hw)
    have hqwR : DifferentiableAt ℝ q w := hqw.restrictScalars ℝ
    have hcR : DifferentiableAt ℝ (fun y ↦ conj (q y)) w :=
      Complex.conjCLE.differentiableAt.comp w hqwR
    rw [hrC_eq, TauCeti.wirtingerDeriv_add (g₁ := fun w ↦ q w * conj (q w))
      (g₂ := fun _ ↦ (ε : ℂ) ^ 2) (hqwR.mul hcR) (differentiableAt_const _)]
    have hconst : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ ((ε : ℂ) ^ 2)) w 1 = 0 := by
      simp
    rw [add_apply, hconst, add_zero]
    have hmul := TauCeti.wirtingerDeriv_smul_apply (c := q) (g := fun y ↦ conj (q y)) hqwR hcR 1
    simp only [smul_eq_mul] at hmul
    have h1 : fderiv ℂ q w 1 = deriv q w := rfl
    rw [hmul, wirtingerDeriv_conj_holomorphic hqw, hqw.wirtingerDeriv_eq_fderiv, h1]
    ring
  have hv_cd : ContDiffAt ℝ 2 (fun w ↦ (r w) ^ p) z :=
    (contDiffOn_norm_sq_add_rpow hU hq hε p).contDiffAt (hU.mem_nhds hz)
  have hvC_cd : ContDiffAt ℝ 2 (fun w ↦ ((r w ^ p : ℝ) : ℂ)) z :=
    by simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.contDiffAt.comp z hv_cd
  have hC : ((Δ (fun w ↦ (r w) ^ p) z : ℝ) : ℂ) =
      ((4 * p * (r z) ^ (p - 2) * ‖deriv q z‖ ^ 2 * (p * ‖q z‖ ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← laplacian_ofReal_comp hv_cd,
      ← four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian hvC_cd]
    have hbar_ev : (fun w ↦ TauCeti.conjWirtingerDeriv (fun y ↦ ((r y ^ p : ℝ) : ℂ)) w 1) =ᶠ[𝓝 z]
        fun w ↦ ((p * (r w) ^ (p - 1) : ℝ) : ℂ) * (q w * conj (deriv q w)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hφ : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * (r w) ^ (p - 1)) (r w) :=
        Real.hasDerivAt_rpow_const (Or.inl (hr_pos w).ne')
      rw [conjWirtingerDeriv_ofReal_comp_real hφ.differentiableAt
        ((hr_cd w hw).differentiableAt (by norm_num)), hφ.deriv, hbar_r w hw]
    rw [hbar_ev.wirtingerDeriv_eq]
    have hqz : DifferentiableAt ℂ q z := hq.differentiableAt (hU.mem_nhds hz)
    have hdqz : DifferentiableAt ℂ (deriv q) z := (han z hz).deriv.differentiableAt
    have hrz_diff : DifferentiableAt ℝ r z := (hr_cd z hz).differentiableAt (by norm_num)
    have hφ2 : HasDerivAt (fun t : ℝ ↦ p * t ^ (p - 1))
        (p * ((p - 1) * (r z) ^ (p - 1 - 1))) (r z) :=
      (Real.hasDerivAt_rpow_const (Or.inl (hr_pos z).ne')).const_mul p
    have hc_diff : DifferentiableAt ℝ (fun w ↦ ((p * (r w) ^ (p - 1) : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z (hφ2.differentiableAt.comp z hrz_diff)
    have hg_diff : DifferentiableAt ℝ (fun w ↦ q w * conj (deriv q w)) z :=
      (hqz.restrictScalars ℝ).mul
        (Complex.conjCLE.differentiableAt.comp z (hdqz.restrictScalars ℝ))
    have hprod := TauCeti.wirtingerDeriv_smul_apply
      (c := fun w ↦ ((p * (r w) ^ (p - 1) : ℝ) : ℂ))
      (g := fun w ↦ q w * conj (deriv q w)) hc_diff hg_diff 1
    simp only [smul_eq_mul] at hprod
    rw [hprod]
    have hdel_c : TauCeti.wirtingerDeriv (fun w ↦ ((p * (r w) ^ (p - 1) : ℝ) : ℂ)) z 1 =
        ((p * ((p - 1) * (r z) ^ (p - 2)) : ℝ) : ℂ) * (deriv q z * conj (q z)) := by
      rw [wirtingerDeriv_ofReal_comp_real hφ2.differentiableAt hrz_diff, hφ2.deriv, hdel_r z hz]
      congr 2; ring_nf
    have hdel_g : TauCeti.wirtingerDeriv (fun w ↦ q w * conj (deriv q w)) z 1 =
        ((‖deriv q z‖ ^ 2 : ℝ) : ℂ) := by
      have hm := TauCeti.wirtingerDeriv_smul_apply (c := q) (g := fun w ↦ conj (deriv q w))
        (hqz.restrictScalars ℝ)
        (Complex.conjCLE.differentiableAt.comp z (hdqz.restrictScalars ℝ)) 1
      simp only [smul_eq_mul] at hm
      have h1 : fderiv ℂ q z 1 = deriv q z := rfl
      rw [hm, wirtingerDeriv_conj_holomorphic hdqz, hqz.wirtingerDeriv_eq_fderiv,
        h1, mul_zero, zero_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hdel_c, hdel_g]
    have hq_conj : (deriv q z * conj (q z)) * (q z * conj (deriv q z)) =
        ((‖q z‖ ^ 2 * ‖deriv q z‖ ^ 2 : ℝ) : ℂ) := by
      calc (deriv q z * conj (q z)) * (q z * conj (deriv q z))
          = (q z * conj (q z)) * (deriv q z * conj (deriv q z)) := by ring
        _ = ((‖q z‖ ^ 2 * ‖deriv q z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq]
          push_cast; ring
    have hrpow : (r z) ^ (p - 1) = (r z) ^ (p - 2) * r z := by
      rw [← Real.rpow_add_one (hr_pos z).ne']
      congr 1; ring
    rw [mul_assoc _ (deriv q z * conj (q z)), hq_conj, hrpow]
    simp only [r, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  exact Complex.ofReal_injective hC

/-! ### Wolff's `L¹` Littlewood–Paley energy bound (`p = 1/2`) -/

/-- **Wolff's `L¹` Littlewood–Paley energy bound.**
For `q` holomorphic on `ball 0 R` (`1 < R`) with `q 0 = 0`, and any `ε > 0`,
$$\iint_{\mathbb{D}} \frac{\|q'(z)\|^2}{\sqrt{\|q(z)\|^2 + \varepsilon^2}}
  \log\frac{1}{\|z\|}\, dA(z) \le 2\pi \cdot \mathrm{circleAverage}\ \|q\|\ 0\ 1.$$ -/
theorem littlewood_paley_energy_le {q : ℂ → ℂ} {R ε : ℝ} (hR : 1 < R)
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R)) (hq0 : q 0 = 0) (hε : 0 < ε) :
    (∫ z in ball (0 : ℂ) 1,
        ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) * Real.log (1 / ‖z‖)) ≤
      2 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
  let u : ℂ → ℝ := fun w ↦ (‖q w‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)
  have hu_cd : ContDiffOn ℝ 2 u (ball (0 : ℂ) R) :=
    contDiffOn_norm_sq_add_rpow isOpen_ball hq hε.ne' (1 / 2)
  have hgreen := integral_laplacian_mul_log_inv_eq hR hu_cd
  simp only [smul_eq_mul] at hgreen
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) ≤ Δ u z := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hz
    rw [laplacian_norm_sq_add_rpow isOpen_ball hq hε.ne' (1 / 2) hzR]
    set s := ‖q z‖ ^ 2 + ε ^ 2
    have hs_pos : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    have hsqrt : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
    have hpow : s ^ ((1 / 2 : ℝ) - 2) * s = (Real.sqrt s)⁻¹ := by
      rw [hsqrt, ← Real.rpow_add_one hs_pos.ne', ← Real.rpow_neg hs_pos.le]
      congr 1; ring
    have hineq : s ≤ 2 * ((1 / 2 : ℝ) * ‖q z‖ ^ 2 + ε ^ 2) := by
      simp only [s]; nlinarith [sq_nonneg ε]
    calc ‖deriv q z‖ ^ 2 / Real.sqrt s
        = ‖deriv q z‖ ^ 2 * (Real.sqrt s)⁻¹ := div_eq_mul_inv _ _
      _ = ‖deriv q z‖ ^ 2 * (s ^ ((1 / 2 : ℝ) - 2) * s) := by rw [hpow]
      _ ≤ ‖deriv q z‖ ^ 2 * (s ^ ((1 / 2 : ℝ) - 2) * (2 * ((1 / 2 : ℝ) * ‖q z‖ ^ 2 + ε ^ 2))) := by
          gcongr
      _ = 4 * (1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 2) * ‖deriv q z‖ ^ 2 *
            ((1 / 2 : ℝ) * ‖q z‖ ^ 2 + ε ^ 2) := by ring
  have hcont_lhs : ContinuousOn (fun z ↦ ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2))
      (closedBall (0 : ℂ) 1) := by
    have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
    have hq_cont : ContinuousOn q (closedBall (0 : ℂ) 1) := hq.continuousOn.mono hcl
    have hdq_cont : ContinuousOn (deriv q) (closedBall (0 : ℂ) 1) :=
      ((hq.analyticOnNhd isOpen_ball).deriv.continuousOn).mono hcl
    refine (hdq_cont.norm.pow 2).div
      ((hq_cont.norm.pow 2).add continuousOn_const).sqrt fun z _ ↦ ?_
    exact (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))).ne'
  have hint_lhs : IntegrableOn
      (fun z ↦ ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) * Real.log (1 / ‖z‖))
      (ball (0 : ℂ) 1) := by
    simpa [smul_eq_mul, mul_comm] using integrableOn_log_inv_norm_smul_of_continuousOn hcont_lhs
  have hΔ_cl : ContinuousOn (Δ u) (closedBall (0 : ℂ) 1) := by
    have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
    have hq_cont : ContinuousOn q (closedBall (0 : ℂ) 1) := hq.continuousOn.mono hcl
    have hdq_cont : ContinuousOn (deriv q) (closedBall (0 : ℂ) 1) :=
      ((hq.analyticOnNhd isOpen_ball).deriv.continuousOn).mono hcl
    have hform : ContinuousOn
        (fun z ↦ 4 * (1 / 2 : ℝ) * (‖q z‖ ^ 2 + ε ^ 2) ^ ((1 / 2 : ℝ) - 2) *
          ‖deriv q z‖ ^ 2 * ((1 / 2 : ℝ) * ‖q z‖ ^ 2 + ε ^ 2)) (closedBall (0 : ℂ) 1) :=
      (((continuousOn_const.mul
        (((hq_cont.norm.pow 2).add continuousOn_const).rpow_const fun z _ ↦
          Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne')).mul
        (hdq_cont.norm.pow 2)).mul
        ((continuousOn_const.mul (hq_cont.norm.pow 2)).add continuousOn_const))
    exact hform.congr fun z hz ↦
      laplacian_norm_sq_add_rpow isOpen_ball hq hε.ne' (1 / 2) (hcl hz)
  have hint_rhs : IntegrableOn (fun z ↦ Real.log (1 / ‖z‖) * Δ u z) (ball (0 : ℂ) 1) := by
    simpa [smul_eq_mul] using integrableOn_log_inv_norm_smul_of_continuousOn hΔ_cl
  have hmono : (∫ z in ball (0 : ℂ) 1,
        ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) * Real.log (1 / ‖z‖)) ≤
      ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) * Δ u z := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball fun z hz ↦ ?_
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
      · simp [← h0]
      · exact Real.log_nonneg ((one_le_div hpos).mpr (mem_ball_zero_iff.mp hz).le)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hpt z hz) hlog_nn
  have hu0 : u 0 = ε := by
    simp only [u, hq0, norm_zero, zero_pow two_ne_zero, zero_add, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hε.le]
  have hu_le : ∀ ζ ∈ sphere (0 : ℂ) 1, u ζ ≤ ‖q ζ‖ + ε := fun ζ _ ↦ by
    simp only [u, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (q ζ), hε.le]
  have hcl : sphere (0 : ℂ) |1| ⊆ ball (0 : ℂ) R := by
    rw [abs_one]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hR)
  have hci_u : CircleIntegrable u 0 1 :=
    (hu_cd.continuousOn.mono hcl).circleIntegrable'
  have hci_q0 : CircleIntegrable (fun ζ ↦ ‖q ζ‖) 0 1 :=
    ((hq.continuousOn.mono hcl).norm).circleIntegrable'
  have havg : Real.circleAverage u 0 1 - u 0 ≤ Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
    have h1 := Real.circleAverage_mono hci_u (hci_q0.add (continuousOn_const.circleIntegrable'))
      (by simpa [abs_one] using hu_le)
    rw [Real.circleAverage_add hci_q0 (continuousOn_const.circleIntegrable'),
      Real.circleAverage_const] at h1
    linarith [hu0]
  calc (∫ z in ball (0 : ℂ) 1,
          ‖deriv q z‖ ^ 2 / Real.sqrt (‖q z‖ ^ 2 + ε ^ 2) * Real.log (1 / ‖z‖))
      ≤ ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) * Δ u z := hmono
    _ = 2 * π * (Real.circleAverage u 0 1 - u 0) := hgreen
    _ ≤ 2 * π * Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 :=
        mul_le_mul_of_nonneg_left havg two_pi_pos.le

/-! ### Subharmonic Poisson majorization for `√‖q‖` (`p = 1/4`) -/

/-- **Subharmonic Poisson majorization.**
For `q` holomorphic on `ball 0 R` (`1 < R`) and every `z ∈ ball 0 1`,
$$\sqrt{\|q(z)\|} \le
  \mathrm{planarPoissonIntegral}\ (\zeta \mapsto \sqrt{\|q(\zeta)\|})\ 0\ 1\ z.$$ -/
theorem sqrt_norm_le_planarPoissonIntegral {q : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.sqrt ‖q z‖ ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z := by
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hsph : sphere (0 : ℂ) |(1 : ℝ)| ⊆ ball (0 : ℂ) R := by
    rw [abs_one]; exact sphere_subset_closedBall.trans hcl
  have hstep : ∀ ε : ℝ, 0 < ε →
      Real.sqrt ‖q z‖ ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z +
        Real.sqrt ε := by
    intro ε hε
    classical
    let u : ℂ → ℝ := fun w ↦ (‖q w‖ ^ 2 + ε ^ 2) ^ (1 / 4 : ℝ)
    let P_ext : ℂ → ℝ := fun w ↦
      if w ∈ ball (0 : ℂ) 1 then TauCeti.planarPoissonIntegral u 0 1 w else u w
    have hu_cd : ContDiffOn ℝ 2 u (ball (0 : ℂ) R) :=
      contDiffOn_norm_sq_add_rpow isOpen_ball hq hε.ne' (1 / 4)
    have hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1) := hu_cd.continuousOn.mono hcl
    have hu_sph : ContinuousOn u (sphere (0 : ℂ) |(1 : ℝ)|) := hu_cd.continuousOn.mono hsph
    have hP_harm : HarmonicOnNhd (TauCeti.planarPoissonIntegral u 0 1) (ball (0 : ℂ) 1) :=
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hu_sph.circleIntegrable').mono
        (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball))
    have hP_cont : ContinuousOn P_ext (closedBall (0 : ℂ) 1) := by
      intro w hw
      by_cases hwb : w ∈ ball (0 : ℂ) 1
      · have heq : P_ext =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral u 0 1 := by
          filter_upwards [isOpen_ball.mem_nhds hwb] with y hy
          simp only [P_ext, hy, ↓reduceIte]
        exact ((hP_harm w hwb).1.continuousAt.congr heq.symm).continuousWithinAt
      · have hws : w ∈ sphere (0 : ℂ) |(1 : ℝ)| := by
          rw [abs_one, mem_sphere_zero_iff_norm]
          exact le_antisymm (mem_closedBall_zero_iff.mp hw)
            (not_lt.mp (by simpa [mem_ball_zero_iff] using hwb))
        have hPw : P_ext w = u w := by simp only [P_ext, hwb, ↓reduceIte]
        have hlim_ball : Tendsto P_ext (nhdsWithin w (ball (0 : ℂ) 1)) (𝓝 (u w)) := by
          have h0 := TauCeti.tendsto_planarPoissonIntegral hu_sph hws
          rw [abs_one] at h0
          refine h0.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          simp only [P_ext, hy, ↓reduceIte]
        have hlim_sph : Tendsto P_ext (nhdsWithin w (sphere (0 : ℂ) 1)) (𝓝 (u w)) := by
          have hu_ws : Tendsto u (nhdsWithin w (sphere (0 : ℂ) 1)) (𝓝 (u w)) :=
            (hu_sph w hws).mono_left (by simp [abs_one])
          refine hu_ws.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hnot : y ∉ ball (0 : ℂ) 1 := by
            simp [mem_sphere_zero_iff_norm.mp hy]
          simp only [P_ext, hnot, ↓reduceIte]
        have hunion : closedBall (0 : ℂ) 1 = ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1 := by
          ext y; simp [le_iff_lt_or_eq]
        rw [ContinuousWithinAt, hPw, hunion, nhdsWithin_union, tendsto_sup]
        exact ⟨hlim_ball, hlim_sph⟩
    have hint_eq : interior (closedBall (0 : ℂ) 1) = ball (0 : ℂ) 1 :=
      interior_closedBall (0 : ℂ) one_ne_zero
    have hfront_eq : frontier (closedBall (0 : ℂ) 1) = sphere (0 : ℂ) 1 :=
      frontier_closedBall (0 : ℂ) one_ne_zero
    have hcomp := TauCeti.le_of_laplacian_le_of_le_frontier
      (isCompact_closedBall (0 : ℂ) 1) hu_cont hP_cont
      (fun w hw ↦ hu_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le (hint_eq ▸ hw))))
      (fun w hw ↦ by
        have hwb : w ∈ ball (0 : ℂ) 1 := hint_eq ▸ hw
        have heq : P_ext =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral u 0 1 := by
          filter_upwards [isOpen_ball.mem_nhds hwb] with y hy
          simp only [P_ext, hy, ↓reduceIte]
        exact (hP_harm w hwb).1.congr_of_eventuallyEq heq)
      (fun w hw ↦ by
        have hwb : w ∈ ball (0 : ℂ) 1 := hint_eq ▸ hw
        have heq : P_ext =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral u 0 1 := by
          filter_upwards [isOpen_ball.mem_nhds hwb] with y hy
          simp only [P_ext, hy, ↓reduceIte]
        have hΔP : Δ P_ext w = 0 := by
          have hh : HarmonicAt P_ext w := (harmonicAt_congr_nhds heq).mpr (hP_harm w hwb)
          simpa using hh.2.self_of_nhds
        rw [hΔP, laplacian_norm_sq_add_rpow isOpen_ball hq hε.ne' (1 / 4)
          (ball_subset_ball hR.le hwb)]
        positivity)
      (fun w hw ↦ by
        have hnot : w ∉ ball (0 : ℂ) 1 := by
          simp [mem_sphere_zero_iff_norm.mp (hfront_eq ▸ hw)]
        simp only [P_ext, hnot, ↓reduceIte, le_rfl])
      (ball_subset_closedBall hz)
    simp only [P_ext, hz, ↓reduceIte] at hcomp
    have hleft : Real.sqrt ‖q z‖ ≤ u z := by
      have hsq : ‖q z‖ ^ 2 ≤ ‖q z‖ ^ 2 + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)
      have h1 : Real.sqrt ‖q z‖ = (‖q z‖ ^ 2) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ‖q z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
    have hright : ∀ ζ ∈ sphere (0 : ℂ) |(1 : ℝ)|, u ζ ≤ Real.sqrt ‖q ζ‖ + Real.sqrt ε := by
      intro ζ _
      have h1 : u ζ = Real.sqrt (Real.sqrt (‖q ζ‖ ^ 2 + ε ^ 2)) := by
        simp only [u, Real.sqrt_eq_rpow, ← Real.rpow_mul
          (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        norm_num
      rw [h1]
      have hinner : Real.sqrt (‖q ζ‖ ^ 2 + ε ^ 2) ≤ ‖q ζ‖ + ε := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [norm_nonneg (q ζ), hε.le]
      refine (Real.sqrt_le_sqrt hinner).trans ?_
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have ha : Real.sqrt ‖q ζ‖ ^ 2 = ‖q ζ‖ := Real.sq_sqrt (norm_nonneg _)
      have hb : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      nlinarith [Real.sqrt_nonneg ‖q ζ‖, Real.sqrt_nonneg ε, ha, hb]
    have hq_sqrt_ci : CircleIntegrable (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 :=
      ((hq.continuousOn.mono hsph).norm.sqrt).circleIntegrable'
    have hP_mono := TauCeti.planarPoissonIntegral_mono hu_sph.circleIntegrable'
      (hq_sqrt_ci.add (continuousOn_const.circleIntegrable')) (by simpa [abs_one] using hz) hright
    have hP_add := TauCeti.planarPoissonIntegral_add hq_sqrt_ci
      (g₂ := fun _ ↦ Real.sqrt ε) (continuousOn_const.circleIntegrable')
      (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hz)
    have hP_const := TauCeti.planarPoissonIntegral_const (c := (0 : ℂ)) (R := 1)
      (by simpa [abs_one] using hz) (Real.sqrt ε)
    have hsum_eq : TauCeti.planarPoissonIntegral ((fun ζ ↦ Real.sqrt ‖q ζ‖) + fun _ ↦ Real.sqrt ε)
        0 1 z = TauCeti.planarPoissonIntegral (fun ζ ↦ Real.sqrt ‖q ζ‖) 0 1 z + Real.sqrt ε := by
      rw [hP_add, hP_const]
    exact (hleft.trans hcomp).trans (hP_mono.trans_eq hsum_eq)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h := hstep (δ ^ 2) (sq_pos_of_pos hδ)
  rwa [Real.sqrt_sq hδ.le] at h

/-! ### Complex-valued Poisson integral formula for holomorphic functions -/

/-- **Complex Poisson integral representation.** If `g : ℂ → ℂ` is holomorphic on `ball 0 R`
with `1 < R`, then for every `z ∈ ball 0 1`,
$$g(z) = \mathrm{circleAverage}\ (\zeta \mapsto P(0, z, \zeta) \cdot g(\zeta))\ 0\ 1.$$ -/
theorem holomorphic_eq_circleAverage_poissonKernel_smul {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    g z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • g ζ) 0 1 := by
  have han : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := hg.analyticOnNhd isOpen_ball
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hre_harm : HarmonicOnNhd (fun w ↦ (g w).re) (closedBall (0 : ℂ) 1) :=
    fun w hw ↦ (han w (hcl hw)).harmonicAt_re
  have him_harm : HarmonicOnNhd (fun w ↦ (g w).im) (closedBall (0 : ℂ) 1) :=
    fun w hw ↦ (han w (hcl hw)).harmonicAt_im
  have hK_cont : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |(1 : ℝ)|) :=
    TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_one] using sphere_disjoint_ball) hz)
  have hint : CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ • g ζ) 0 1 :=
    (hK_cont.smul (hg.continuousOn.mono
      (by rw [abs_one]; exact sphere_subset_closedBall.trans hcl))).circleIntegrable'
  apply Complex.ext
  · have hre := hre_harm.circleAverage_poissonKernel_smul hz
    rw [← hre, ← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hint]
    refine Real.circleAverage_congr_sphere fun ζ _ ↦ ?_
    simp [Complex.reCLM_apply]
  · have him := him_harm.circleAverage_poissonKernel_smul hz
    rw [← him, ← Complex.imCLM_apply, ← Complex.imCLM.circleAverage_comp_comm hint]
    refine Real.circleAverage_congr_sphere fun ζ _ ↦ ?_
    simp [Complex.imCLM_apply]

end Complex

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.RieszProjection

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Szegő–Cauchy Kernels in $H^p(\mathbb{D})$ ($1 \le p < \infty$)

Constructs the Szegő–Cauchy kernel functions
$k_w(z) = (1 - \overline{w} z)^{-1}$ ($w \in \mathbb{D}$) in `Complex.DiskHardySpace p` for
$1 \le p < \infty$, establishes their geometric series expansion, Taylor coefficients,
boundary radial values, $H^2$ norm and reproducing property, and norm-density of their linear span.

## Main declarations

- `Complex.DiskHardySpace.cauchyKernel`,
  `Complex.DiskHardySpace.cauchyKernel_apply_of_mem`,
  `Complex.DiskHardySpace.cauchyKernel_apply_of_notMem`: Szegő–Cauchy kernel $k_w \in H^p$.
- `Complex.DiskHardySpace.hasSum_cauchyKernel`,
  `Complex.DiskHardySpace.taylorCoeffCLM_cauchyKernel`: norm-convergent expansion
  $\sum_{n=0}^\infty \overline{w}^n z^n$ and Taylor coefficients $\overline{w}^n$.
- `Complex.DiskHardySpace.hasSum_boundaryLp_cauchyKernel`,
  `Complex.DiskHardySpace.boundaryLp_cauchyKernel_ae`: boundary series and a.e. radial value.
- `Complex.DiskHardySpace.norm_cauchyKernel_two_sq`,
  `Complex.DiskHardySpace.integral_star_boundaryLp_cauchyKernel_two`: $H^2$ norm and reproducing
  identity $\langle k_w^*, f^* \rangle_{L^2} = f(w)$.
- `Complex.DiskHardySpace.dense_span_cauchyKernel`: norm-density of the linear span of
  Cauchy kernels in `DiskHardySpace p` ($1 \le p < \infty$).

## References

* Javad Mashreghi, William Verreault, *Nonlinear expansions in reproducing kernel Hilbert
  spaces*, arXiv:2310.01269 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex.DiskHardySpace

section CauchyKernel

private lemma one_sub_star_mul_ne_zero {w z : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : 1 - star w * z ≠ 0 := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  intro h
  have hmul : ‖star w * z‖ = 1 := by
    rw [show star w * z = 1 from (sub_eq_zero.mp h).symm, norm_one]
  have hle : ‖star w * z‖ ≤ ‖w‖ := by
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg w) hz1
  linarith

private lemma one_sub_norm_le_norm_one_sub_star_mul {w z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := by
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have htri : ‖(1 : ℂ)‖ - ‖star w * z‖ ≤ ‖(1 : ℂ) - star w * z‖ := norm_sub_norm_le _ _
  have hmul : ‖star w * z‖ ≤ ‖w‖ := by
    rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg w) hz1
  rw [norm_one] at htri; linarith

private lemma differentiableOn_cauchyKernelFun {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - star w * z)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  refine (((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_const (star w)).mul differentiableAt_id)).inv
      (one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz))).differentiableWithinAt

private lemma satisfiesHardyBound_cauchyKernelFun (p : ℝ) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    SatisfiesHardyBound p (fun z : ℂ ↦ (1 - star w * z)⁻¹) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have hp0 : (0 : ℝ) ≤ p := (Fact.out : (1 : ℝ) ≤ p).trans' zero_le_one
  refine (satisfiesHardyBound_iff p _).mpr ⟨((1 - ‖w‖)⁻¹) ^ p, fun r hr ↦ ?_⟩
  rw [radialMean_def]
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ‖(1 - star w * ((r : ℂ) * circleChar θ))⁻¹‖ ^ p ≤ ((1 - ‖w‖)⁻¹) ^ p := fun θ ↦ by
    have hz : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
      exact hr.2.le
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0
    rw [norm_inv]
    exact inv_anti₀ hpos (one_sub_norm_le_norm_one_sub_star_mul hz)
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖(1 - star w * ((r : ℂ) * circleChar θ))⁻¹‖ ^ p := by
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hp0)
    refine Continuous.norm (Continuous.inv₀ ?_ fun θ ↦ one_sub_star_mul_ne_zero hw ?_)
    · exact continuous_const.sub (continuous_const.mul (continuous_const.mul continuous_circleChar))
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
      exact hr.2.le
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hint : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖(1 - star w * ((r : ℂ) * circleChar θ))⁻¹‖ ^ p) unitCircleMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hint (integrable_const _) hpt).trans_eq ?_
  rw [integral_const, unitCircleMeasure_def, MeasureTheory.probReal_univ, one_smul]

/-- The Szegő–Cauchy kernel $k_w(z) = (1 - \overline{w} z)^{-1}$ in `DiskHardySpace p` for
`w ∈ Metric.ball (0 : ℂ) 1` and `1 ≤ p < ∞`. -/
def cauchyKernel (p : ℝ) [Fact (1 ≤ p)] (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    DiskHardySpace p :=
  mkOfDifferentiableOn (fun z : ℂ ↦ (1 - star w * z)⁻¹)
    (differentiableOn_cauchyKernelFun hw) (satisfiesHardyBound_cauchyKernelFun p hw)

/-- Pointwise evaluation of `cauchyKernel p w hw` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem cauchyKernel_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {w z : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cauchyKernel p w hw z = (1 - star w * z)⁻¹ :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `cauchyKernel p w hw` vanishes by convention. -/
@[simp]
theorem cauchyKernel_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {w z : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    cauchyKernel p w hw z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Norm-convergent geometric series expansion of `cauchyKernel p w hw` in `DiskHardySpace p`:
$\sum_{n=0}^\infty \overline{w}^n z^n = k_w$ in $H^p(\mathbb{D})$. -/
theorem hasSum_cauchyKernel (p : ℝ) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (star w) ^ n • monomial p n) (cauchyKernel p w hw) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnorm_sum : Summable fun n : ℕ ↦ ‖(star w) ^ n • monomial p n‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg w) hw1).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, norm_pow, norm_star, norm_monomial, mul_one]
  have hsum := hnorm_sum.of_norm.hasSum
  have heq : (∑' n : ℕ, (star w) ^ n • monomial p n) = cauchyKernel p w hw := by
    refine ext fun z hz ↦ ?_
    have hev := (hsum.map (evalCLM p z hz) (evalCLM p z hz).continuous).tsum_eq
    change (∑' n : ℕ, evalCLM p z hz ((star w) ^ n • monomial p n)) = _ at hev
    rw [evalCLM_apply] at hev
    rw [← hev, cauchyKernel_apply_of_mem p hw hz]
    have hpt : (fun n : ℕ ↦ evalCLM p z hz ((star w) ^ n • monomial p n)) =
        fun n : ℕ ↦ (star w * z) ^ n := funext fun n ↦ by
      rw [evalCLM_apply, smul_apply, monomial_apply_of_mem n hz, mul_pow]
    rw [hpt]
    exact (hasSum_geometric_of_norm_lt_one (by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg w, norm_nonneg z, hw1, mem_ball_zero_iff.mp hz])).tsum_eq
  exact heq ▸ hsum

/-- The $n$-th Taylor coefficient of `cauchyKernel p w hw` is $\overline{w}^n$. -/
@[simp]
theorem taylorCoeffCLM_cauchyKernel (p : ℝ) [Fact (1 ≤ p)] (n : ℕ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    taylorCoeffCLM p n (cauchyKernel p w hw) = (star w) ^ n := by
  have hmap := ((hasSum_cauchyKernel p hw).map (taylorCoeffCLM p n)
    (taylorCoeffCLM p n).continuous).tsum_eq
  change (∑' k : ℕ, taylorCoeffCLM p n ((star w) ^ k • monomial p k)) =
    taylorCoeffCLM p n (cauchyKernel p w hw) at hmap
  rw [← hmap]
  have hpt : (fun k : ℕ ↦ taylorCoeffCLM p n ((star w) ^ k • monomial p k)) =
      fun k : ℕ ↦ if k = n then (star w) ^ n else 0 := funext fun k ↦ by
    rw [map_smul, taylorCoeffCLM_monomial, smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkn, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
  rw [hpt, tsum_ite_eq]

/-- Norm-convergent Fourier-monomial expansion of `boundaryLp p (cauchyKernel p w hw)` in
$L^p(\mathbb{T})$. -/
theorem hasSum_boundaryLp_cauchyKernel (p : ℝ) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (star w) ^ n • AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ))
      (boundaryLp p (cauchyKernel p w hw)) := by
  have h := (hasSum_cauchyKernel p hw).map (boundaryLp p).toContinuousLinearMap
    (boundaryLp p).continuous
  refine h.congr_fun fun n ↦ Eq.symm ?_
  change (boundaryLp p) ((star w) ^ n • monomial p n) =
    (star w) ^ n • AddCircle.fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ)
  rw [map_smul, boundaryLp_monomial]; rfl

/-- Almost-everywhere radial boundary value of `cauchyKernel p w hw` on $\mathbb{T}$. -/
theorem boundaryLp_cauchyKernel_ae (p : ℝ) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (boundaryLp p (cauchyKernel p w hw) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ (1 - star w * circleChar θ)⁻¹ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have hcircle : ∀ θ : AddCircle (1 : ℝ), circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_closedBall_zero_iff, norm_circleChar]
  let gC : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun θ ↦ (1 - star w * circleChar θ)⁻¹,
      Continuous.inv₀ (continuous_const.sub (continuous_const.mul continuous_circleChar))
        fun θ ↦ one_sub_star_mul_ne_zero hw (hcircle θ)⟩
  let gLp : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p) unitCircleMeasure ℂ gC
  have htend : Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        radialSliceLp p r hr.1 hr.2 (cauchyKernel p w hw) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C : ℝ := ‖w‖ / (1 - ‖w‖) ^ 2
    have hC0 : 0 ≤ C := by positivity
    have hr_lim : Tendsto (fun r : ℝ ↦ C * |r - 1|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ C * |r - 1|) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hr_lim
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr]
    have hae : ((radialSliceLp p r hr.1 hr.2 (cauchyKernel p w hw) - gLp :
        Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun θ ↦ (1 - star w * ((r : ℂ) * circleChar θ))⁻¹ - (1 - star w * circleChar θ)⁻¹ := by
      filter_upwards [Lp.coeFn_sub (radialSliceLp p r hr.1 hr.2 (cauchyKernel p w hw)) gLp,
        radialSliceLp_ae_eq r hr.1 hr.2 (cauchyKernel p w hw),
        ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (𝕜 := ℂ) unitCircleMeasure gC] with
          θ h1 h2 h3
      have hmem : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
        exact hr.2
      rw [h1, Pi.sub_apply, h2, cauchyKernel_apply_of_mem p hw hmem, h3]
      rfl
    have hbound : ∀ θ : AddCircle (1 : ℝ),
        ‖(1 - star w * ((r : ℂ) * circleChar θ))⁻¹ - (1 - star w * circleChar θ)⁻¹‖ ≤
          C * |r - 1| := fun θ ↦ by
      have hrθ : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
        exact hr.2.le
      set a : ℂ := 1 - star w * ((r : ℂ) * circleChar θ)
      set b : ℂ := 1 - star w * circleChar θ
      have ha0 : a ≠ 0 := one_sub_star_mul_ne_zero hw hrθ
      have hb0 : b ≠ 0 := one_sub_star_mul_ne_zero hw (hcircle θ)
      have ha_ge : 1 - ‖w‖ ≤ ‖a‖ := one_sub_norm_le_norm_one_sub_star_mul hrθ
      have hb_ge : 1 - ‖w‖ ≤ ‖b‖ := one_sub_norm_le_norm_one_sub_star_mul (hcircle θ)
      have hdiff : a⁻¹ - b⁻¹ = (star w * circleChar θ * ((r : ℂ) - 1)) / (a * b) := by
        field_simp [ha0, hb0]; dsimp [a, b]; ring
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, norm_star, norm_circleChar, mul_one,
        show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
      calc ‖w‖ * |r - 1| / (‖a‖ * ‖b‖)
          ≤ ‖w‖ * |r - 1| / ((1 - ‖w‖) * (1 - ‖w‖)) := by gcongr
        _ = C * |r - 1| := by dsimp [C]; ring
    have hconst_le : ‖radialSliceLp p r hr.1 hr.2 (cauchyKernel p w hw) - gLp‖ ≤ C * |r - 1| := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
      have hle_e := eLpNorm_le_of_ae_bound (μ := unitCircleMeasure) (p := ENNReal.ofReal p)
        ((Lp.aestronglyMeasurable _).congr hae) (Eventually.of_forall hbound)
      have hμ : unitCircleMeasure Set.univ = 1 := by
        rw [unitCircleMeasure_def, MeasureTheory.measure_univ]
      rw [hμ, ENNReal.one_rpow, one_mul] at hle_e
      have hle_to := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC0 (abs_nonneg _))] at hle_to
    exact hconst_le
  have hbd_eq : boundaryLp p (cauchyKernel p w hw) = gLp :=
    tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp p (cauchyKernel p w hw)) htend
  rw [hbd_eq]
  exact ContinuousMap.coeFn_toLp (p := ENNReal.ofReal p) (𝕜 := ℂ) unitCircleMeasure gC

/-- Squared $H^2$ norm of `cauchyKernel 2 w hw`: `‖k_w‖_{H^2}^2 = (1 - ‖w‖^2)⁻¹`. -/
theorem norm_cauchyKernel_two_sq {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖cauchyKernel 2 w hw‖ ^ 2 = (1 - ‖w‖ ^ 2)⁻¹ := by
  have hparse := parseval_diskHardySpace_two (cauchyKernel 2 w hw)
  have hpt : (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n (cauchyKernel 2 w hw)‖ ^ 2) =
      fun n : ℕ ↦ (‖w‖ ^ 2) ^ n := funext fun n ↦ by
    rw [taylorCoeffCLM_cauchyKernel, norm_pow, norm_star, ← pow_mul, mul_comm n 2, pow_mul]
  rw [hpt] at hparse
  have hgeo := hasSum_geometric_of_lt_one (sq_nonneg ‖w‖) (by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    nlinarith [norm_nonneg w])
  exact hparse.unique hgeo

/-- **Reproducing property in $L^2(\mathbb{T})$** for `cauchyKernel 2 w hw`:
$\int_{\mathbb{T}} \overline{k_w^*(\theta)} f^*(\theta) \, d\theta = f(w)$ for every
$f \in H^2(\mathbb{D})$. -/
theorem integral_star_boundaryLp_cauchyKernel_two {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace 2) :
    ∫ θ : AddCircle (1 : ℝ),
        star ((boundaryLp 2 (cauchyKernel 2 w hw) : AddCircle (1 : ℝ) → ℂ) θ) *
          (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure = f w := by
  have heq_p : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := (ENNReal.ofReal_ofNat (n := 2)).symm
  let toL2 : Lp ℂ (ENNReal.ofReal (2 : ℝ)) unitCircleMeasure →L[ℂ]
      Lp ℂ 2 unitCircleMeasure :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ((Lp.memLp g).mono_exponent heq_p.le).toLp g
        map_add' := fun g₁ g₂ ↦ Lp.ext <| by
          have h1 := MemLp.coeFn_toLp ((Lp.memLp (g₁ + g₂)).mono_exponent heq_p.le)
          have h2 := MemLp.coeFn_toLp ((Lp.memLp g₁).mono_exponent heq_p.le)
          have h3 := MemLp.coeFn_toLp ((Lp.memLp g₂).mono_exponent heq_p.le)
          filter_upwards [h1, h2, h3, Lp.coeFn_add (((Lp.memLp g₁).mono_exponent heq_p.le).toLp g₁)
            (((Lp.memLp g₂).mono_exponent heq_p.le).toLp g₂), Lp.coeFn_add g₁ g₂] with
              θ a1 a2 a3 a4 a5
          rw [a1, a4, Pi.add_apply, a2, a3, a5, Pi.add_apply]
        map_smul' := fun c g ↦ Lp.ext <| by
          have h1 := MemLp.coeFn_toLp ((Lp.memLp (c • g)).mono_exponent heq_p.le)
          have h2 := MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent heq_p.le)
          filter_upwards [h1, h2, Lp.coeFn_smul c (((Lp.memLp g).mono_exponent heq_p.le).toLp g),
            Lp.coeFn_smul c g] with θ a1 a2 a3 a4
          rw [RingHom.id_apply, a1, a3, Pi.smul_apply, a2, a4, Pi.smul_apply] }
      1 fun g ↦ by
        change ‖((Lp.memLp g).mono_exponent heq_p.le).toLp g‖ ≤ 1 * ‖g‖
        rw [one_mul, Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent heq_p.le))]
        conv_lhs => rw [heq_p]
  let L : DiskHardySpace 2 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟪toL2 (boundaryLp 2 f), toL2 (boundaryLp 2 g)⟫_ℂ
        map_add' := fun g₁ g₂ ↦ by simp only [map_add, inner_add_right]
        map_smul' := fun c g ↦ by
          simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      ‖toL2 (boundaryLp 2 f)‖ fun g ↦ by
        change ‖⟪toL2 (boundaryLp 2 f), toL2 (boundaryLp 2 g)⟫_ℂ‖ ≤
          ‖toL2 (boundaryLp 2 f)‖ * ‖g‖
        refine (norm_inner_le_norm _ _).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((toL2.le_opNorm _).trans
            ((mul_le_of_le_one_left (norm_nonneg _)
              (LinearMap.mkContinuous_norm_le _ zero_le_one _)).trans_eq
              ((boundaryLp 2).norm_map _)))
          (norm_nonneg _)
  have hsum : HasSum (fun n : ℕ ↦ (star w) ^ n • monomial 2 n) (cauchyKernel 2 w hw) :=
    hasSum_cauchyKernel 2 hw
  have hmap := hsum.map L L.continuous
  have hinner_lhs : L (cauchyKernel 2 w hw) =
      star (∫ θ : AddCircle (1 : ℝ),
        star ((boundaryLp 2 (cauchyKernel 2 w hw) : AddCircle (1 : ℝ) → ℂ) θ) *
          (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ ∂unitCircleMeasure) := by
    change ⟪toL2 (boundaryLp 2 f), toL2 (boundaryLp 2 (cauchyKernel 2 w hw))⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def, Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (boundaryLp 2 f)).mono_exponent heq_p.le),
      MemLp.coeFn_toLp
        ((Lp.memLp (boundaryLp 2 (cauchyKernel 2 w hw))).mono_exponent heq_p.le)] with θ h1 h2
    have h1' : (toL2 (boundaryLp 2 f) : AddCircle (1 : ℝ) → ℂ) θ =
        (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ := h1
    have h2' : (toL2 (boundaryLp 2 (cauchyKernel 2 w hw)) : AddCircle (1 : ℝ) → ℂ) θ =
        (boundaryLp 2 (cauchyKernel 2 w hw) : AddCircle (1 : ℝ) → ℂ) θ := h2
    rw [h1', h2', RCLike.inner_apply, starRingEnd_apply]
    simp only [Complex.star_def, map_mul, starRingEnd_self_apply, mul_comm]
  have hL_mono : ∀ n : ℕ, L ((star w) ^ n • monomial 2 n) =
      star (taylorCoeffCLM 2 n f * w ^ n) := fun n ↦ by
    rw [map_smul, smul_eq_mul]
    have hLn : L (monomial 2 n) = star (taylorCoeffCLM 2 n f) := by
      let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      change ⟪toL2 (boundaryLp 2 f), toL2 (boundaryLp 2 (monomial 2 n))⟫_ℂ = _
      rw [MeasureTheory.L2.inner_def, boundaryLp_monomial, ← integral_boundaryLp_mul_star_fourier,
        Complex.star_def, ← integral_conj]
      refine integral_congr_ae ?_
      have hfour : (AddCircle.fourierLp (T :=
          1) (ENNReal.ofReal 2) (n : ℤ) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
          unitCircleMeasure] ⇑(AddCircle.fourier (T := 1) (n : ℤ)) := by
        rw [unitCircleMeasure_def]
        exact AddCircle.coeFn_fourierLp (T := 1) (ENNReal.ofReal 2) (n : ℤ)
      have hmem_four : MemLp ((AddCircle.fourierLp (T := 1) (ENNReal.ofReal 2) (n : ℤ) :
          Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) 2
          unitCircleMeasure :=
        (Lp.memLp _).mono_exponent heq_p.le
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (boundaryLp 2 f)).mono_exponent heq_p.le),
        MemLp.coeFn_toLp hmem_four, hfour] with θ h1 h2 h3
      have h1' : (toL2 (boundaryLp 2 f) : AddCircle (1 : ℝ) → ℂ) θ =
          (boundaryLp 2 f : AddCircle (1 : ℝ) → ℂ) θ := h1
      have h2' : (toL2 (AddCircle.fourierLp (T := 1) (ENNReal.ofReal 2) (n : ℤ)) :
          AddCircle (1 : ℝ) → ℂ) θ =
          (AddCircle.fourierLp (T := 1) (ENNReal.ofReal 2) (n : ℤ) : AddCircle (1 : ℝ) → ℂ) θ := h2
      rw [h1', h2', h3, RCLike.inner_apply, starRingEnd_apply]
      simp only [Complex.star_def, map_mul, starRingEnd_self_apply, mul_comm]
    rw [hLn, star_mul, star_pow, mul_comm]
  have hsum_rhs : HasSum (fun n : ℕ ↦ star (taylorCoeffCLM 2 n f * w ^ n)) (star (f w)) :=
    (hasSum_taylorCoeffCLM_mul_pow f hw).map (starRingEnd ℂ) continuous_star
  have heq_star := (hmap.congr_fun fun n ↦ (hL_mono n).symm).unique hsum_rhs
  rw [hinner_lhs] at heq_star
  exact star_injective heq_star

private lemma fourier_pow_nat (m : ℤ) (k : ℕ) (θ : AddCircle (1 : ℝ)) :
    (AddCircle.fourier (T := 1) m θ : ℂ) ^ k = (AddCircle.fourier (T :=
        1) ((k : ℤ) * m) θ : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← AddCircle.fourier_add]
    congr 2; push_cast; ring

private lemma circleChar_pow_mul_half_star_pow (m k : ℕ) (θ : AddCircle (1 : ℝ)) :
    (1 / 2 : ℂ) ^ k * (AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ) =
      circleChar θ ^ m * (star (((1 / 2 : ℝ) : ℂ) * circleChar θ)) ^ k := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hsc : star (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by simp
  have hfc : star (circleChar θ) = (AddCircle.fourier (T := 1) (-1 : ℤ) θ : ℂ) := by
    rw [circleChar_def, Complex.star_def, ← AddCircle.fourier_neg]
  rw [star_mul, hsc, hfc, mul_pow, circleChar_pow, fourier_pow_nat]
  have hadd : (AddCircle.fourier (T := 1) (m : ℤ) θ : ℂ) *
      (AddCircle.fourier (T := 1) ((k : ℤ) * (-1)) θ : ℂ) =
      (AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ) := by
    rw [← AddCircle.fourier_add]; congr 2; omega
  rw [← hadd]; ring

private lemma integral_fourier_nat_sub_eq (m k : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier (T :=
        1) ((m : ℤ) - (k : ℤ)) θ : ℂ) ∂unitCircleMeasure =
      if k = m then 1 else 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [unitCircleMeasure_def]
  by_cases hkm : k = m
  · subst hkm; simp
  · have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-((m : ℤ) - (k : ℤ)))
    rw [Pi.single_eq_of_ne (by omega)] at hc
    have h0 : ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ)
        ∂AddCircle.haarAddCircle = 0 := by
      simpa [AddCircle.fourierCoeff, AddCircle.fourier_neg, smul_eq_mul] using hc
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm, h0]

/-- **Norm-density of Cauchy kernels**: the complex linear span of `{k_w : w ∈ ball 0 1}` is
dense in `DiskHardySpace p` for every `1 ≤ p < ∞`. -/
theorem dense_span_cauchyKernel (p : ℝ) [Fact (1 ≤ p)] :
    Dense (Submodule.span ℂ {cauchyKernel p w hw |
      (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)} : Set (DiskHardySpace p)) := by
  let S : Submodule ℂ (DiskHardySpace p) :=
    Submodule.span ℂ {cauchyKernel p w hw | (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)}
  rw [dense_iff_closure_eq]
  ext f
  simp only [Set.mem_univ, iff_true]
  have hne : (S : Set (DiskHardySpace p)).Nonempty := ⟨0, S.zero_mem⟩
  rw [Metric.mem_closure_iff_infDist_zero hne]
  obtain ⟨Λ, hΛ_S, hΛ_norm, hΛ_f⟩ := Submodule.exists_dual_eq_infDist S f
  have hΛ_ker : ∀ {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1), Λ (cauchyKernel p w hw) = 0 :=
    fun {w} hw ↦ hΛ_S _ (Submodule.subset_span ⟨w, hw, rfl⟩)
  have hΛ_sum : ∀ {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1),
      ∑' n : ℕ, (star w) ^ n * Λ (monomial p n) = 0 := fun {w} hw ↦ by
    have hm := (hasSum_cauchyKernel p hw).map Λ Λ.continuous
    simpa [map_smul, smul_eq_mul, hΛ_ker hw] using hm.tsum_eq
  have hΛ_mono : ∀ m : ℕ, Λ (monomial p m) = 0 := fun m ↦ by
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let w : AddCircle (1 : ℝ) → ℂ := fun θ ↦ ((1 / 2 : ℝ) : ℂ) * circleChar θ
    have hw_mem : ∀ θ : AddCircle (1 : ℝ), w θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        norm_circleChar, mul_one]
      norm_num
    let term : ℕ → AddCircle (1 : ℝ) → ℂ := fun k θ ↦
      ((1 / 2 : ℂ) ^ k * Λ (monomial p k)) *
        (AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ)
    have htsum_zero : ∀ θ : AddCircle (1 : ℝ), ∑' k : ℕ, term k θ = 0 := fun θ ↦ by
      have hterm_eq : (fun k : ℕ ↦ term k θ) =
          fun k : ℕ ↦ (circleChar θ ^ m) * ((star (w θ)) ^ k * Λ (monomial p k)) :=
        funext fun k ↦ by
          change (1 / 2 : ℂ) ^ k * Λ (monomial p k) *
              (AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ) = _
          rw [mul_right_comm ((1 / 2 : ℂ) ^ k), circleChar_pow_mul_half_star_pow]
          dsimp [w]; ring
      rw [hterm_eq, tsum_mul_left, hΛ_sum (hw_mem θ), mul_zero]
    have hnorm_le : ∀ k θ, ‖term k θ‖ ≤ (1 / 2 : ℝ) ^ k := fun k θ ↦ by
      change ‖(1 / 2 : ℂ) ^ k * Λ (monomial p k) *
          (AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ)‖ ≤ _
      have hfnorm : ‖(AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ)‖ = 1 := by
        rw [AddCircle.fourier_apply, Circle.norm_coe]
      rw [norm_mul, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
        hfnorm, mul_one]
      have hΛm : ‖Λ (monomial p k)‖ ≤ 1 := by
        calc ‖Λ (monomial p k)‖ ≤ ‖Λ‖ * ‖monomial p k‖ := Λ.le_opNorm _
          _ ≤ 1 * 1 := mul_le_mul hΛ_norm (norm_monomial p k).le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) k) hΛm
    have hsum_enorm : (∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂unitCircleMeasure) ≠ ∞ := by
      have hle_k : ∀ k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂unitCircleMeasure ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
        have h1 : ∫⁻ θ, ‖term k θ‖ₑ ∂unitCircleMeasure ≤
            ∫⁻ _ : AddCircle (1 : ℝ), ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ∂unitCircleMeasure :=
          lintegral_mono fun θ ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm_le k θ)
        refine h1.trans_eq ?_
        rw [lintegral_const, unitCircleMeasure_def, MeasureTheory.measure_univ, mul_one]
      refine ne_top_of_le_ne_top
        (b := ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k)) ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by norm_num) k)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact tsum_le_tsum hle_k
    have hint_tsum : ∫ θ : AddCircle (1 : ℝ), (∑' k : ℕ, term k θ) ∂unitCircleMeasure =
        ∑' k : ℕ, ∫ θ : AddCircle (1 : ℝ), term k θ ∂unitCircleMeasure :=
      integral_tsum
        (fun k ↦ (continuous_const.mul (AddCircle.fourier (T :=
            1) _).continuous).aestronglyMeasurable)
        hsum_enorm
    have h0_sum : ∑' k : ℕ, ∫ θ : AddCircle (1 : ℝ), term k θ ∂unitCircleMeasure = 0 := by
      rw [← hint_tsum]
      simp_rw [htsum_zero, integral_zero]
    have hsingle : ∀ k : ℕ, ∫ θ : AddCircle (1 : ℝ), term k θ ∂unitCircleMeasure =
        if k = m then (1 / 2 : ℂ) ^ m * Λ (monomial p m) else 0 := fun k ↦ by
      change ∫ θ : AddCircle (1 : ℝ), ((1 / 2 : ℂ) ^ k * Λ (monomial p k)) *
          (AddCircle.fourier (T := 1) ((m : ℤ) - (k : ℤ)) θ : ℂ) ∂unitCircleMeasure = _
      rw [integral_const_mul, integral_fourier_nat_sub_eq]
      split_ifs with hkm
      · subst hkm; rw [mul_one]
      · rw [mul_zero]
    simp_rw [hsingle, tsum_ite_eq] at h0_sum
    exact mul_eq_zero.mp h0_sum |>.resolve_left (pow_ne_zero m (by norm_num))
  have hΛ_zero : Λ = 0 := by
    refine ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on (dense_span_monomial p)
      Λ.continuous continuous_zero fun x hx ↦ ?_) g
    induction hx using Submodule.span_induction with
    | mem _ hm => obtain ⟨m, rfl⟩ := hm; exact hΛ_mono m
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Pi.zero_apply] at ha hb ⊢; rw [map_add, ha, hb, add_zero]
    | smul c a _ ha =>
      simp only [Pi.zero_apply] at ha ⊢; rw [map_smul, ha, smul_zero]
  have hre : (Metric.infDist f (S : Set (DiskHardySpace p)) : ℂ) = 0 :=
    calc (Metric.infDist f (S : Set (DiskHardySpace p)) : ℂ) = Λ f := hΛ_f.symm
      _ = (0 : StrongDual ℂ (DiskHardySpace p)) f := by rw [hΛ_zero]
      _ = 0 := rfl
  exact Complex.ofReal_eq_zero.mp hre

end CauchyKernel

end Complex.DiskHardySpace

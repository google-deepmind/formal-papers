/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Wave.VariableSpeed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Backward Light-Cone Vanishing and Finite Speed of Propagation for Scalar Variable-Speed Waves

Unconditional backward light-cone vanishing, finite speed of propagation, and unconditional
energy conservation for compactly supported Cauchy data of the scalar divergence-form wave
equation `∂ₜ² u - div (K ∇ u) = 0` on any finite-dimensional real inner product space `E`.

## Main declarations

- `VariableWave.abs_divWaveFlux_le`: pointwise energy-flux bound
  `|K x * v * ⟪∇ u x, nu⟫_ℝ| ≤ c * waveEnergyDensity K u (fun _ ↦ v) x` for `‖nu‖ = 1` and
  `0 ≤ K x ≤ c ^ 2`.
- `VariableWave.eqOn_Icc_cone_of_eq_zero_on_ball`,
  `VariableWave.eq_zero_on_cone_of_eq_zero_on_ball`: unconditional backward light-cone vanishing
  when `0 ≤ K x ≤ c ^ 2` on `closedBall x₀ (c * t₀ + r₀)`.
- `VariableWave.eq_zero_of_lt_norm_nonneg`: finite speed of propagation
  (`u t x = 0` for `0 ≤ t` and `c * t + L < ‖x‖`).
- `VariableWave.eq_zero_timeAntideriv_of_lt_norm_nonneg`: finite speed of propagation for
  `timeAntideriv u`.
- `VariableWave.waveEnergy_eq_initial_of_compact_support`: unconditional energy conservation
  from compactly supported initial data.
- `VariableWave.waveEnergy_timeAntideriv_eq_of_compact_support`: unconditional energy identity for
  `timeAntideriv u` from compactly supported initial data.

## References

* Ryo Ikehata, *Local energy decay for 2-D wave equations with variable coefficients*,
  arXiv:2509.13640 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace VariableWave

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

section ConeFlux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise cone-flux bound for scalar variable-speed waves: if `0 < c`, `0 ≤ K x ≤ c ^ 2`,
and `‖nu‖ = 1`, then `|K x * v * ⟪∇ u x, nu⟫_ℝ| ≤ c * waveEnergyDensity K u (fun _ ↦ v) x`. -/
theorem abs_divWaveFlux_le {c : ℝ} (hc : 0 < c) {K u : E → ℝ} {nu x : E} (v : ℝ)
    (hnu : ‖nu‖ = 1) (hK0 : 0 ≤ K x) (hKc : K x ≤ c ^ 2) :
    |K x * v * ⟪∇ u x, nu⟫_ℝ| ≤ c * waveEnergyDensity K u (fun _ ↦ v) x := by
  have hcs : |⟪∇ u x, nu⟫_ℝ| ≤ ‖∇ u x‖ := by
    calc |⟪∇ u x, nu⟫_ℝ| ≤ ‖∇ u x‖ * ‖nu‖ := abs_real_inner_le_norm _ _
      _ = ‖∇ u x‖ := by rw [hnu, mul_one]
  have hsqrt_le : Real.sqrt (K x) ≤ c := Real.sqrt_le_iff.mpr ⟨hc.le, hKc⟩
  have ham : 2 * |v| * (Real.sqrt (K x) * ‖∇ u x‖) ≤ v ^ 2 + K x * ‖∇ u x‖ ^ 2 := by
    have hsq : 0 ≤ (|v| - Real.sqrt (K x) * ‖∇ u x‖) ^ 2 := sq_nonneg _
    have hKsq : (Real.sqrt (K x) * ‖∇ u x‖) ^ 2 = K x * ‖∇ u x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK0]
    nlinarith [sq_abs v]
  calc |K x * v * ⟪∇ u x, nu⟫_ℝ|
      = K x * |v| * |⟪∇ u x, nu⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hK0]
    _ ≤ K x * |v| * ‖∇ u x‖ := by gcongr
    _ = Real.sqrt (K x) * (|v| * (Real.sqrt (K x) * ‖∇ u x‖)) := by
        have hsq := Real.mul_self_sqrt hK0
        calc K x * |v| * ‖∇ u x‖
            = (Real.sqrt (K x) * Real.sqrt (K x)) * |v| * ‖∇ u x‖ := by rw [hsq]
          _ = Real.sqrt (K x) * (|v| * (Real.sqrt (K x) * ‖∇ u x‖)) := by ring
    _ ≤ Real.sqrt (K x) * waveEnergyDensity K u (fun _ ↦ v) x := by
        rw [waveEnergyDensity_def]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ ≤ c * waveEnergyDensity K u (fun _ ↦ v) x :=
        mul_le_mul_of_nonneg_right hsqrt_le (waveEnergyDensity_nonneg hK0)

end ConeFlux

section ConeVanishing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def coneTimeClamp (c t₁ r₀ s : ℝ) : ℝ :=
  t₁ - (t₁ - s) * (1 - Real.smoothTransition ((s - t₁) / (r₀ / (4 * c))))

private def coneRadius (c t₁ r₀ s : ℝ) : ℝ :=
  c * (t₁ - coneTimeClamp c t₁ r₀ s) + r₀

private def coneCutoff (c t₁ r₀ : ℝ) (x₀ : E) (s : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((coneRadius c t₁ r₀ s - ‖x - x₀‖) / (r₀ / 4))

private lemma contDiff_coneTimeClamp {c t₁ r₀ : ℝ} :
    ContDiff ℝ ∞ (coneTimeClamp c t₁ r₀) := by
  unfold coneTimeClamp; fun_prop

private lemma coneTimeClamp_eq_of_le {c t₁ r₀ s : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hs : s ≤ t₁) : coneTimeClamp c t₁ r₀ s = s := by
  have hη : 0 < r₀ / (4 * c) := by positivity
  simp [coneTimeClamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hη.le)]

private lemma coneTimeClamp_sub_le {c t₁ r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (s : ℝ) :
    coneTimeClamp c t₁ r₀ s - t₁ ≤ r₀ / (4 * c) := by
  set η := r₀ / (4 * c); have hη : 0 < η := by positivity
  rcases le_or_gt s t₁ with hs | hs
  · rw [coneTimeClamp_eq_of_le hc hr₀ hs]; linarith
  · rcases le_or_gt s (t₁ + η) with hsη | hsη
    · have h0 := sub_nonneg.mpr (Real.smoothTransition.le_one ((s - t₁) / η))
      have h1 := sub_le_self (1 : ℝ) (Real.smoothTransition.nonneg ((s - t₁) / η))
      calc coneTimeClamp c t₁ r₀ s - t₁
          = (s - t₁) * (1 - Real.smoothTransition ((s - t₁) / η)) := by
            simp only [coneTimeClamp]; ring
        _ ≤ η * 1 := mul_le_mul (by linarith) h1 h0 hη.le
        _ = η := mul_one _
    · have hge : 1 ≤ (s - t₁) / η := (one_le_div hη).mpr (by linarith)
      simp [coneTimeClamp, η, Real.smoothTransition.one_of_one_le hge, hη.le]

private lemma coneTimeClamp_ge_of_gt {c t₁ r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {s : ℝ} (hs : -1 < s) (ht₁ : 0 < t₁) : -1 < coneTimeClamp c t₁ r₀ s := by
  rcases le_or_gt s t₁ with hst | hst
  · rwa [coneTimeClamp_eq_of_le hc hr₀ hst]
  · have h0 := sub_nonneg.mpr (Real.smoothTransition.le_one ((s - t₁) / (r₀ / (4 * c))))
    have hge : t₁ ≤ coneTimeClamp c t₁ r₀ s := by
      calc t₁ = t₁ + 0 := (add_zero _).symm
        _ ≤ t₁ + (s - t₁) * (1 - Real.smoothTransition ((s - t₁) / (r₀ / (4 * c)))) :=
          add_le_add_right (mul_nonneg (sub_pos.mpr hst).le h0) t₁
        _ = coneTimeClamp c t₁ r₀ s := by simp only [coneTimeClamp]; ring
    linarith

omit [FiniteDimensional ℝ E] in
private lemma contDiff_coneCutoff {c t₁ r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (x₀ : E) :
    ContDiff ℝ ∞ (Function.uncurry (coneCutoff c t₁ r₀ x₀)) := by
  set δ := r₀ / 4; have hδ : 0 < δ := by positivity
  have hR_cd : ContDiff ℝ ∞ (coneRadius c t₁ r₀) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_coneTimeClamp)).add contDiff_const
  have hR_ge : ∀ s : ℝ, (3 / 4 : ℝ) * r₀ ≤ coneRadius c t₁ r₀ s := fun s ↦ by
    have h1 : -(r₀ / (4 * c)) ≤ t₁ - coneTimeClamp c t₁ r₀ s := by
      linarith [coneTimeClamp_sub_le (t₁ := t₁) hc hr₀ s]
    have h2 : -(r₀ / 4) ≤ c * (t₁ - coneTimeClamp c t₁ r₀ s) := by
      have hc0 : c ≠ 0 := hc.ne'
      calc -(r₀ / 4) = c * (-(r₀ / (4 * c))) := by field_simp
        _ ≤ c * (t₁ - coneTimeClamp c t₁ r₀ s) := mul_le_mul_of_nonneg_left h1 hc.le
    rw [coneRadius]; linarith
  rw [contDiff_iff_contDiffAt]; rintro ⟨t, x⟩
  rcases lt_or_ge ‖x - x₀‖ (r₀ / 2) with hx | hx
  · have hopen := (isOpen_univ (X := ℝ)).prod (Metric.isOpen_ball (x := x₀) (ε := r₀ / 2))
    have hev : Function.uncurry (coneCutoff c t₁ r₀ x₀) =ᶠ[𝓝 (t, x)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds ⟨Set.mem_univ t,
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hx)⟩] with ⟨s, y⟩ ⟨_, hy⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact Real.smoothTransition.one_of_one_le
        ((one_le_div hδ).mpr (by have hRs := hR_ge s; dsimp only [δ]; linarith))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x - x₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let g : ℝ × E → ℝ := fun q ↦ ⟪q.2 - x₀, q.2 - x₀⟫_ℝ
    have hg_cd : ContDiff ℝ ∞ g :=
      ((contDiff_snd (E := ℝ) (F := E)).sub contDiff_const).inner ℝ
        ((contDiff_snd (E := ℝ) (F := E)).sub contDiff_const)
    have hg_ne : g (t, x) ≠ 0 := by
      dsimp only [g]; rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hnorm_cd : ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ ‖q.2 - x₀‖) (t, x) := by
      rw [show (fun q : ℝ × E ↦ ‖q.2 - x₀‖) = fun q ↦ Real.sqrt (g q) from
        funext fun q ↦ norm_eq_sqrt_real_inner (q.2 - x₀)]
      exact (Real.contDiffAt_sqrt hg_ne).comp (t, x) hg_cd.contDiffAt
    exact Real.smoothTransition.contDiff.contDiffAt.comp (t, x)
      (((hR_cd.contDiffAt.comp (t, x) contDiffAt_fst).sub hnorm_cd).div_const δ)

private lemma hasFDerivAt_norm_sub {x x₀ : E} (hne : x - x₀ ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y - x₀‖) (toDual ℝ E (‖x - x₀‖⁻¹ • (x - x₀))) x := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) (E := E) x).sub_const x₀
  have hsq : HasFDerivAt (fun y : E ↦ ⟪y - x₀, y - x₀⟫_ℝ)
      (toDual ℝ E ((2 : ℝ) • (x - x₀))) x := by
    refine (hsub.inner ℝ hsub).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, toDual_apply_apply]
    rw [real_inner_comm (x - x₀) v, two_smul, inner_add_left]
  have hg_ne : ⟪x - x₀, x - x₀⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hsqrt := ((Real.hasDerivAt_sqrt hg_ne).comp_hasFDerivAt x hsq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ norm_eq_sqrt_real_inner (y - x₀))
  refine hsqrt.congr_fderiv ?_; ext v
  have hsq_eq : Real.sqrt ⟪x - x₀, x - x₀⟫_ℝ = ‖x - x₀‖ := (norm_eq_sqrt_real_inner (x - x₀)).symm
  simp only [smul_apply, toDual_apply_apply, real_inner_smul_left,
    smul_eq_mul, hsq_eq]
  field_simp

private lemma coneRadius_hasDerivAt {c t₁ r₀ t : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (ht : t < t₁) :
    HasDerivAt (coneRadius c t₁ r₀) (-c) t := by
  have hev : coneRadius c t₁ r₀ =ᶠ[𝓝 t] fun r ↦ c * (t₁ - r) + r₀ := by
    filter_upwards [Iio_mem_nhds ht] with r hr
    simp only [coneRadius, coneTimeClamp_eq_of_le hc hr₀ (le_of_lt hr)]
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using ((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).const_mul c |>.add_const r₀)
    hev

private lemma coneCutoff_flux_nonpos {c r₀ t₁ t : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (ht : t ∈ Ioo 0 t₁) {x₀ x : E} {K u : E → ℝ} (hK0 : 0 ≤ K x) (hKc : K x ≤ c ^ 2)
    (w : ℝ) :
    deriv (fun r ↦ coneCutoff c t₁ r₀ x₀ r x) t * waveEnergyDensity K u (fun _ ↦ w) x -
      (K x * w) * ⟪∇ u x, ∇ (coneCutoff c t₁ r₀ x₀ t) x⟫_ℝ ≤ 0 := by
  set δ := r₀ / 4; have hδ : 0 < δ := by positivity
  set R := coneRadius c t₁ r₀; set χ := coneCutoff c t₁ r₀ x₀
  have hχ_deriv : deriv (fun r ↦ χ r x) t =
      -(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) * c := by
    simp only [χ, coneCutoff]
    rw [(((coneRadius_hasDerivAt hc hr₀ ht.2).sub_const ‖x - x₀‖).div_const
      δ).smoothTransition.deriv]
    ring
  rcases lt_or_ge ‖x - x₀‖ (r₀ / 2) with hx | hx
  · have hRt : R t = c * (t₁ - t) + r₀ := by
      simp only [R, coneRadius, coneTimeClamp_eq_of_le hc hr₀ ht.2.le]
    have hgt1 : 1 < (R t - ‖x - x₀‖) / δ := by
      rw [one_lt_div hδ, hRt]; dsimp only [δ]; nlinarith [ht.2]
    have hT1_0 : deriv (fun r ↦ χ r x) t = 0 := by
      rw [hχ_deriv, Real.smoothTransition.deriv_of_one_le hgt1.le]; simp
    have hgrad0 : ∇ (χ t) x = 0 := by
      have hx_ball : x ∈ Metric.ball x₀ (r₀ / 2) :=
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hx)
      have hev : χ t =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact Real.smoothTransition.one_of_one_le
          ((one_le_div hδ).mpr (by
            change δ ≤ R t - ‖y - x₀‖; rw [hRt]; dsimp only [δ]; nlinarith [ht.2]))
      rw [gradient, hev.fderiv_eq]; simp
    simp [hT1_0, hgrad0]
  · have hne : x - x₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let nu : E := ‖x - x₀‖⁻¹ • (x - x₀)
    have hnu_norm : ‖nu‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hgrad_eq : ∇ (χ t) x =
        -(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) • nu := by
      have hsub' := (hasFDerivAt_const (R t) x).sub (hasFDerivAt_norm_sub hne)
      have harg : HasFDerivAt (fun y ↦ (R t - ‖y - x₀‖) / δ)
          ((-δ⁻¹) • (toDual ℝ E nu : E →L[ℝ] ℝ)) x := by
        refine (hsub'.mul_const δ⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm) |>.congr_fderiv ?_
        ext v; simp [nu]
      simp only [χ]
      change (toDual ℝ E).symm
        (fderiv ℝ (fun y ↦ Real.smoothTransition ((R t - ‖y - x₀‖) / δ)) x) = _
      rw [harg.smoothTransition.fderiv, smul_smul, map_smul, LinearIsometryEquiv.symm_apply_apply]
      congr 1; ring
    have hT4_eq : -((K x * w) * ⟪∇ u x, ∇ (χ t) x⟫_ℝ) =
        (δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) *
          (K x * w * ⟪∇ u x, nu⟫_ℝ) := by
      rw [hgrad_eq, real_inner_smul_right]; ring
    have hflux' := (le_abs_self _).trans (abs_divWaveFlux_le hc (K := K) (u := u) w hnu_norm
      hK0 hKc)
    have hcoeff := mul_nonneg (inv_nonneg.mpr hδ.le)
      (Real.smoothTransition.monotone.deriv_nonneg (x := (R t - ‖x - x₀‖) / δ))
    rw [sub_eq_add_neg, hT4_eq, hχ_deriv]
    nlinarith

private lemma integrable_of_continuous_support_closedBall [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Continuous f)
    (x₀ : E) (R : ℝ) (hsupp : ∀ x ∉ Metric.closedBall x₀ R, f x = 0) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) fun x hx ↦
      by_contra fun h ↦ hx (hsupp x h))

private lemma continuousOn_integral_Icc_of_support [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : ℝ → E → ℝ}
    (hf : Continuous (Function.uncurry f)) {t R : ℝ}
    (hsupp : ∀ s ∈ Icc 0 t, ∀ x ∉ Metric.closedBall (0 : E) R, f s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, f s x ∂μ) (Icc 0 t) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := 0) (b := t)).prod
    (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hf.continuousOn
  let bound : E → ℝ := (Metric.closedBall (0 : E) R).indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  refine continuousOn_of_dominated (bound := bound)
    (fun s _ ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s hs ↦ Filter.Eventually.of_forall fun x ↦ ?_) hbound_int
    (Filter.Eventually.of_forall fun x ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn)
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · exact (Real.norm_eq_abs (f s x) ▸ hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0) |>.trans_eq
      (by simp [bound, hx])
  · rw [hsupp s hs x hx, norm_zero]; simp [bound, hx]

private lemma coneCutoff_energy_deriv_nonpos [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c r₀ t₁ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {x₀ : E} {K : E → ℝ}
    {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K)
    (hK_nn : ∀ x ∈ Metric.closedBall x₀ (c * t₁ + r₀), 0 ≤ K x)
    (hK_bd : ∀ x ∈ Metric.closedBall x₀ (c * t₁ + r₀), K x ≤ c ^ 2)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ t ∈ Ioo 0 t₁, ∀ x ∈ Metric.closedBall x₀ (c * t₁ + r₀),
      timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = 0)
    (hχ_supp_Icc : ∀ s ∈ Icc 0 t₁,
      Function.support (coneCutoff c t₁ r₀ x₀ s) ⊆ Metric.closedBall x₀ (c * t₁ + r₀))
    (hφ_supp_Ioo : ∀ s ∈ Ioo (-1) (t₁ + 1),
      Function.support (fun x ↦ coneCutoff c t₁ r₀ x₀ s x *
        waveEnergyDensity K (u s) (timeDeriv u s) x) ⊆
        Metric.closedBall 0 (‖x₀‖ + c * (t₁ + 1) + r₀))
    (Eχ : ℝ → ℝ)
    (hEχ_def : Eχ = fun s ↦ ∫ x, coneCutoff c t₁ r₀ x₀ s x *
      waveEnergyDensity K (u s) (timeDeriv u s) x ∂μ)
    {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    ∃ E' : ℝ, HasDerivAt Eχ E' t ∧ E' ≤ 0 := by
  subst hEχ_def
  set δ := r₀ / 4; have hδ : 0 < δ := by positivity
  set R := coneRadius c t₁ r₀; set χ := coneCutoff c t₁ r₀ x₀
  let e : ℝ → E → ℝ := fun s x ↦ waveEnergyDensity K (u s) (timeDeriv u s) x
  let φ : ℝ → E → ℝ := fun s x ↦ χ s x * e s x
  have hχ_cd := contDiff_coneCutoff (E := E) (t₁ := t₁) hc hr₀ x₀
  have he_cd := contDiff_uncurry_waveEnergyDensity hK_cd hu
  have hφ_cd : ContDiff ℝ 1 (Function.uncurry φ) :=
    (hχ_cd.of_le (by simp)).mul he_cd
  let Rmax := ‖x₀‖ + c * (t₁ + 1) + r₀
  have hnhds : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ Metric.closedBall 0 Rmax := by
    filter_upwards [Ioo_mem_nhds (a := -1) (b := t₁ + 1) (by linarith [ht.1])
      (by linarith [ht.2])] with s hs
    exact hφ_supp_Ioo s hs
  refine ⟨∫ x, deriv (fun r ↦ φ r x) t ∂μ,
    hasDerivAt_integral_of_support_subset μ hφ_cd hnhds, ?_⟩
  have htIcc : t ∈ Icc 0 t₁ := Ioo_subset_Icc_self ht
  have hχt_cd : ContDiff ℝ 1 (χ t) :=
    (hχ_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hχt_cs : HasCompactSupport (χ t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (c * t₁ + r₀))
      (hχ_supp_Icc t htIcc)
  have hχ_out : ∀ x ∉ Metric.closedBall x₀ (c * t₁ + r₀), χ t x = 0 := fun x hx ↦
    Function.notMem_support.mp fun h ↦ hx (hχ_supp_Icc t htIcc h)
  have hut_cd : ContDiff ℝ 2 (u t) := contDiff_slice hu t
  let w : E → ℝ := timeDeriv u t
  have hw_cd : ContDiff ℝ 1 w :=
    contDiff_slice (contDiff_uncurry_timeDeriv (n := 1) (hu.of_le (by norm_num))) t
  have hgreen := integral_mul_divWaveOp_mul_cutoff μ hK_cd hut_cd hw_cd hχt_cd hχt_cs
  let T₁ : E → ℝ := fun x ↦ deriv (fun r ↦ χ r x) t * e t x
  let T₂ : E → ℝ := fun x ↦ χ t x * (timeDeriv (timeDeriv u) t x * w x)
  let T₃ : E → ℝ := fun x ↦ χ t x * (K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ)
  let T₂' : E → ℝ := fun x ↦ -(divWaveOp K (u t) x * (χ t x * w x))
  let T₄ : E → ℝ := fun x ↦ -((K x * w x) * ⟪∇ (u t) x, ∇ (χ t) x⟫_ℝ)
  have hχ_deriv_eq : ∀ x, deriv (fun r ↦ χ r x) t =
      -(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) * c := fun x ↦ by
    simp only [χ, coneCutoff]
    rw [(((coneRadius_hasDerivAt hc hr₀ ht.2).sub_const ‖x - x₀‖).div_const
      δ).smoothTransition.deriv]
    ring
  have hT₁_int : Integrable T₁ μ := by
    have hderiv_cont : Continuous (fun x : E ↦
        deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) :=
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
        (((continuous_const (y := R t)).sub (continuous_id.sub
          (continuous_const (y := x₀))).norm).div_const δ)
    have he_t_cont : Continuous (fun x : E ↦ e t x) :=
      (he_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
    have hcont : Continuous T₁ := by
      simp_rw [T₁, hχ_deriv_eq]
      exact (((continuous_const (y := δ⁻¹)).mul hderiv_cont).neg.mul
        (continuous_const (y := c))).mul he_t_cont
    refine integrable_of_continuous_support_closedBall μ hcont x₀ (c * t₁ + r₀) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    have hRt : R t ≤ c * t₁ + r₀ := by
      simp only [R, coneRadius, coneTimeClamp_eq_of_le hc hr₀ ht.2.le]; nlinarith [ht.1]
    have hneg : (R t - ‖x - x₀‖) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
    simp [T₁, hχ_deriv_eq, Real.smoothTransition.deriv_of_nonpos hneg.le]
  have hT₂_int : Integrable T₂ μ := integrable_of_continuous_support_closedBall μ
    (hχt_cd.continuous.mul ((contDiff_slice (contDiff_uncurry_timeDeriv (n := 0)
      (contDiff_uncurry_timeDeriv (n := 1) (hu.of_le (by norm_num)))) t).continuous.mul
      hw_cd.continuous))
    x₀ (c * t₁ + r₀) fun x hx ↦ by simp [T₂, hχ_out x hx]
  have hT₂'_int : Integrable T₂' μ := by
    have hcont_div : Continuous (divWaveOp K (u t)) :=
      (continuous_uncurry_divWaveOp hK_cd hu).comp (continuous_const.prodMk continuous_id)
    exact integrable_of_continuous_support_closedBall μ
      (hcont_div.mul (hχt_cd.continuous.mul hw_cd.continuous)).neg x₀ (c * t₁ + r₀)
      fun x hx ↦ by simp [T₂', hχ_out x hx]
  have hT₄_int : Integrable T₄ μ := by
    have hGradChi := hχt_cd.continuous_gradient one_ne_zero
    have hcont : Continuous T₄ :=
      ((hK_cd.continuous.mul hw_cd.continuous).mul
        ((hut_cd.of_le one_le_two).continuous_gradient one_ne_zero |>.inner hGradChi)).neg
    refine hcont.integrable_of_hasCompactSupport (hχt_cs.mono' fun x hx ↦ ?_)
    by_contra hxn; apply hx
    have h0 : χ t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
    have hgrad0 : ∇ (χ t) x = 0 := by rw [gradient, h0.fderiv_eq]; simp
    simp only [T₄, hgrad0, inner_zero_right, mul_zero, neg_zero]
  have hT₃_eq : ∫ x, T₃ x ∂μ = (∫ x, T₂' x ∂μ) + ∫ x, T₄ x ∂μ := by
    dsimp only [T₃, T₂', T₄]
    have h1 : (fun x ↦ -(divWaveOp K (u t) x * (χ t x * w x))) =
        fun x ↦ -((χ t x * w x) * divWaveOp K (u t) x) := by
      ext x; ring
    have h2 : (fun x ↦ χ t x * (K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ)) =
        fun x ↦ χ t x * K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ := by
      ext x; ring
    rw [h1, h2, integral_neg, integral_neg, hgreen]; ring
  have hT₃_int : Integrable T₃ μ := integrable_of_continuous_support_closedBall μ
    (hχt_cd.continuous.mul (hK_cd.continuous.mul
      ((hut_cd.of_le one_le_two).continuous_gradient one_ne_zero |>.inner
        (hw_cd.continuous_gradient one_ne_zero))))
    x₀ (c * t₁ + r₀) fun x hx ↦ by simp [T₃, hχ_out x hx]
  have hderiv_split : (fun x ↦ deriv (fun r ↦ φ r x) t) = fun x ↦ T₁ x + (T₂ x + T₃ x) := by
    ext x
    have hχ_diff_t : DifferentiableAt ℝ (fun r ↦ χ r x) t :=
      ((hχ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t)
    have he_diff_t := hasDerivAt_waveEnergyDensity_time (K := K) hu t x
    have hprod : HasDerivAt (fun r ↦ φ r x)
        (deriv (fun r ↦ χ r x) t * e t x + χ t x * (timeDeriv (timeDeriv u) t x * w x +
          K x * ⟪∇ (u t) x, ∇ w x⟫_ℝ)) t := hχ_diff_t.hasDerivAt.mul he_diff_t
    rw [hprod.deriv]; dsimp only [T₁, T₂, T₃]; ring
  have h_int_eq : ∫ x, deriv (fun r ↦ φ r x) t ∂μ =
      ∫ x, (T₁ x + T₄ x) + (T₂ x + T₂' x) ∂μ := by
    have h23 : Integrable (fun x ↦ T₂ x + T₃ x) μ := hT₂_int.add hT₃_int
    have h14 : Integrable (fun x ↦ T₁ x + T₄ x) μ := hT₁_int.add hT₄_int
    have h22' : Integrable (fun x ↦ T₂ x + T₂' x) μ := hT₂_int.add hT₂'_int
    rw [hderiv_split, integral_add hT₁_int h23, integral_add hT₂_int hT₃_int, hT₃_eq,
      integral_add h14 h22', integral_add hT₁_int hT₄_int, integral_add hT₂_int hT₂'_int]
    ring
  have h_pt_le : ∀ x : E, (T₁ x + T₄ x) + (T₂ x + T₂' x) ≤ 0 := by
    intro x
    have h22_0 : T₂ x + T₂' x = 0 := by
      by_cases hx : x ∈ Metric.closedBall x₀ (c * t₁ + r₀)
      · have hpde_eq := hpde t ht x hx
        have hcalc : T₂ x + T₂' x =
            (χ t x * w x) * (timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x) := by
          dsimp only [T₂, T₂']; ring
        rw [hcalc, hpde_eq, mul_zero]
      · simp [T₂, T₂', hχ_out x hx]
    have h14_le : T₁ x + T₄ x ≤ 0 := by
      by_cases hx : x ∈ Metric.closedBall x₀ (c * t₁ + r₀)
      · have hle := coneCutoff_flux_nonpos hc hr₀ ht (x₀ := x₀) (hK_nn x hx) (hK_bd x hx)
          (u := u t) (w x)
        have he_eq : waveEnergyDensity K (u t) (fun _ ↦ w x) x = e t x := by
          dsimp only [e, w]; rw [waveEnergyDensity_def, waveEnergyDensity_def]
        rw [he_eq] at hle
        exact hle
      · have hev : (fun r ↦ χ r x) =ᶠ[𝓝 t] 0 := by
          have hx_out : c * t₁ + r₀ < ‖x - x₀‖ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
          have hRr : R r ≤ c * t₁ + r₀ := by
            simp only [R, coneRadius, coneTimeClamp_eq_of_le hc hr₀ hr.2.le]; nlinarith [hr.1]
          exact Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
        have hT1_0 : T₁ x = 0 := by simp [T₁, hev.deriv_eq]
        have hgrad0 : ∇ (χ t) x = 0 := by
          have hevx : χ t =ᶠ[𝓝 x] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
            exact hχ_out y hy
          rw [gradient, hevx.fderiv_eq]; simp
        rw [hT1_0]; simp only [T₄, hgrad0, inner_zero_right, mul_zero, neg_zero, add_zero]
        exact le_rfl
    linarith
  rw [h_int_eq]
  exact integral_nonpos h_pt_le

private lemma coneCutoff_energy_zero_at_zero [MeasurableSpace E] (μ : Measure E)
    {c r₀ t₁ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (ht₁ : 0 < t₁) {x₀ : E} {K : E → ℝ}
    {u : ℝ → E → ℝ}
    (hinit : ∀ y ∈ Metric.closedBall x₀ (c * t₁ + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    (∫ x, coneCutoff c t₁ r₀ x₀ 0 x *
      waveEnergyDensity K (u 0) (timeDeriv u 0) x ∂μ) = 0 := by
  have hδ : 0 < r₀ / 4 := by positivity
  have hφ0 : (fun x ↦ coneCutoff c t₁ r₀ x₀ 0 x *
      waveEnergyDensity K (u 0) (timeDeriv u 0) x) = 0 := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ (c * t₁ + r₀)
    · have hu0 : u 0 =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact (hinit y (Metric.ball_subset_closedBall hy)).1
      have hgrad0 : ∇ (u 0) x = 0 := by rw [gradient, hu0.fderiv_eq]; simp
      rw [waveEnergyDensity_def, hgrad0, (hinit x (Metric.ball_subset_closedBall hx)).2]
      simp
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
      have hR0 : coneRadius c t₁ r₀ 0 = c * t₁ + r₀ := by
        simp only [coneRadius, coneTimeClamp_eq_of_le hc hr₀ ht₁.le]; ring
      have hχ0 : coneCutoff c t₁ r₀ x₀ 0 x =
          Real.smoothTransition ((coneRadius c t₁ r₀ 0 - ‖x - x₀‖) / (r₀ / 4)) := rfl
      exact mul_eq_zero_of_left (hχ0.trans (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by rw [hR0]; linarith) hδ.le))) _
  simp [hφ0]

private lemma vel_eq_zero_at_center_of_coneCutoff_integral_zero [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c r₀ t₁ t Rmax : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (ht : t ∈ Icc 0 t₁)
    {x₀ : E} {K : E → ℝ} {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K)
    (hK_nn : ∀ x ∈ Metric.closedBall x₀ (c * t₁ + r₀), 0 ≤ K x)
    (hχ_supp : ∀ s ∈ Icc 0 t₁,
      Function.support (coneCutoff c t₁ r₀ x₀ s) ⊆ Metric.closedBall x₀ (c * t₁ + r₀))
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : Function.support (fun x ↦ coneCutoff c t₁ r₀ x₀ t x *
      waveEnergyDensity K (u t) (timeDeriv u t) x) ⊆ Metric.closedBall 0 Rmax)
    (hint0 : (∫ x, coneCutoff c t₁ r₀ x₀ t x *
      waveEnergyDensity K (u t) (timeDeriv u t) x ∂μ) = 0) :
    timeDeriv u t x₀ = 0 := by
  have hδ : 0 < r₀ / 4 := by positivity
  let ψ : E → ℝ := fun x ↦ coneCutoff c t₁ r₀ x₀ t x *
    waveEnergyDensity K (u t) (timeDeriv u t) x
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ (c * t₁ + r₀)
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (waveEnergyDensity_nonneg (hK_nn x hx))
    · have h0 : coneCutoff c t₁ r₀ x₀ t x = 0 :=
        Function.notMem_support.mp fun h ↦ hx (hχ_supp t ht h)
      simp [ψ, h0]
  have hψ_cont : Continuous ψ :=
    ((contDiff_coneCutoff (E := E) (t₁ := t₁) hc hr₀ x₀).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).continuous.mul
      ((contDiff_uncurry_waveEnergyDensity hK_cd hu).comp
        ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
  have hψ_int : Integrable ψ μ :=
    integrable_of_continuous_support_closedBall μ hψ_cont 0 Rmax fun x hx ↦
      Function.notMem_support.mp fun h ↦ hx (hsupp h)
  have hψ_all : ψ = 0 := (hψ_cont.ae_eq_iff_eq μ (continuous_const (y := (0 : ℝ)))).mp
    ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hψ_nn) hψ_int).mp hint0)
  have hχ_x₀ : coneCutoff c t₁ r₀ x₀ t x₀ = 1 := by
    have hRt : coneRadius c t₁ r₀ t = c * (t₁ - t) + r₀ := by
      simp only [coneRadius, coneTimeClamp_eq_of_le hc hr₀ ht.2]
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div hδ).mpr (by
        change r₀ / 4 ≤ coneRadius c t₁ r₀ t - ‖x₀ - x₀‖
        rw [sub_self, norm_zero, sub_zero, hRt]; nlinarith [ht.2]))
  have he0 : waveEnergyDensity K (u t) (timeDeriv u t) x₀ = 0 := by
    have hpt0 := congrFun hψ_all x₀
    dsimp only [ψ] at hpt0; rw [hχ_x₀, one_mul] at hpt0; exact hpt0
  rw [waveEnergyDensity_def] at he0
  have hKx₀ : 0 ≤ K x₀ := hK_nn x₀ (Metric.mem_closedBall_self (by nlinarith [ht.1, ht.2]))
  have hgrad_nn : 0 ≤ K x₀ * ‖∇ (u t) x₀‖ ^ 2 := mul_nonneg hKx₀ (sq_nonneg _)
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

private lemma eq_zero_on_cone_pos [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c r₀ t₁ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (ht₁ : 0 < t₁)
    {x₀ : E} {K : E → ℝ} {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K)
    (hK_nn : ∀ x ∈ Metric.closedBall x₀ (c * t₁ + r₀), 0 ≤ K x)
    (hK_bd : ∀ x ∈ Metric.closedBall x₀ (c * t₁ + r₀), K x ≤ c ^ 2)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ t ∈ Ioo 0 t₁, ∀ x ∈ Metric.closedBall x₀ (c * t₁ + r₀),
      timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = 0)
    (hinit : ∀ y ∈ Metric.closedBall x₀ (c * t₁ + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    ∀ t ∈ Icc 0 t₁, u t x₀ = 0 := by
  have hδ : 0 < r₀ / 4 := by positivity
  let Rmax := ‖x₀‖ + c * (t₁ + 1) + r₀
  have hχ_lt : ∀ s x, coneCutoff c t₁ r₀ x₀ s x ≠ 0 → ‖x - x₀‖ < coneRadius c t₁ r₀ s :=
    fun s x hx ↦ by
      have hpos : 0 < (coneRadius c t₁ r₀ s - ‖x - x₀‖) / (r₀ / 4) := by
        by_contra hle; exact hx (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
      linarith [(div_pos_iff_of_pos_right hδ).mp hpos]
  have hφ_supp_Ioo : ∀ s ∈ Ioo (-1) (t₁ + 1),
      Function.support (fun x ↦ coneCutoff c t₁ r₀ x₀ s x *
        waveEnergyDensity K (u s) (timeDeriv u s) x) ⊆ Metric.closedBall 0 Rmax := by
    intro s hs x hx
    have hlt := hχ_lt s x (left_ne_zero_of_mul hx)
    have hclamp := coneTimeClamp_ge_of_gt hc hr₀ hs.1 ht₁
    have hRs_le : coneRadius c t₁ r₀ s ≤ c * (t₁ + 1) + r₀ := by
      simp only [coneRadius]; nlinarith
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ Rmax := by dsimp only [Rmax]; linarith
  have hχ_supp_Icc : ∀ s ∈ Icc 0 t₁,
      Function.support (coneCutoff c t₁ r₀ x₀ s) ⊆ Metric.closedBall x₀ (c * t₁ + r₀) := by
    intro s hs x hx
    have hlt := hχ_lt s x hx
    have hRs_eq : coneRadius c t₁ r₀ s = c * (t₁ - s) + r₀ := by
      simp only [coneRadius, coneTimeClamp_eq_of_le hc hr₀ hs.2]
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le.trans (by rw [hRs_eq]; nlinarith [hs.1])
  let Eχ : ℝ → ℝ := fun s ↦ ∫ x, coneCutoff c t₁ r₀ x₀ s x *
    waveEnergyDensity K (u s) (timeDeriv u s) x ∂μ
  have hφ_cont : Continuous (Function.uncurry fun s x ↦ coneCutoff c t₁ r₀ x₀ s x *
      waveEnergyDensity K (u s) (timeDeriv u s) x) :=
    ((contDiff_coneCutoff (E := E) (t₁ := t₁) hc hr₀ x₀).continuous.mul
      (contDiff_uncurry_waveEnergyDensity hK_cd hu).continuous)
  have hEχ_cont : ContinuousOn Eχ (Icc 0 t₁) :=
    continuousOn_integral_Icc_of_support μ hφ_cont (R := Rmax) fun s hs x hx ↦
      Function.notMem_support.mp fun h ↦
        hx (hφ_supp_Ioo s ⟨by linarith [hs.1], by linarith [hs.2]⟩ h)
  have hEχ_anti : AntitoneOn Eχ (Icc 0 t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hEχ_cont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (coneCutoff_energy_deriv_nonpos μ hc hr₀ hK_cd hK_nn hK_bd hu hpde hχ_supp_Icc
        hφ_supp_Ioo Eχ rfl ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      obtain ⟨E', hE', hE'_le⟩ := coneCutoff_energy_deriv_nonpos μ hc hr₀ hK_cd hK_nn hK_bd hu
        hpde hχ_supp_Icc hφ_supp_Ioo Eχ rfl ht
      rwa [hE'.deriv]
  have hEχ_zero : Eχ 0 = 0 := coneCutoff_energy_zero_at_zero μ hc hr₀ ht₁ hinit
  have hEχ_nn : ∀ t ∈ Icc 0 t₁, 0 ≤ Eχ t := fun t ht ↦ integral_nonneg fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ (c * t₁ + r₀)
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (waveEnergyDensity_nonneg (hK_nn x hx))
    · have h0 : coneCutoff c t₁ r₀ x₀ t x = 0 :=
        Function.notMem_support.mp fun h ↦ hx (hχ_supp_Icc t ht h)
      simp [h0]
  have hEχ_eq0 : ∀ t ∈ Icc 0 t₁, Eχ t = 0 := fun t ht ↦
    le_antisymm ((hEχ_anti ⟨le_rfl, ht₁.le⟩ ht ht.1).trans_eq hEχ_zero) (hEχ_nn t ht)
  intro t ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((contDiff_timeCurve hu x₀).continuous.continuousOn)
    (fun s hs ↦ ((contDiff_timeCurve hu x₀).differentiable (by norm_num) s).hasDerivAt.congr_deriv
      (vel_eq_zero_at_center_of_coneCutoff_integral_zero μ hc hr₀
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) hs) hK_cd hK_nn hχ_supp_Icc hu
        (hφ_supp_Ioo s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩)
        (hEχ_eq0 s (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) hs))))
    intervalIntegrable_const
  have hu0 : u 0 x₀ = 0 := (hinit x₀ (Metric.mem_closedBall_self (by positivity))).1
  rw [intervalIntegral.integral_zero, hu0, sub_zero] at hFTC; exact hFTC.symm

/-- Backward light-cone vanishing along `[0, t₀]` for `∂ₜ² u - div (K ∇ u) = 0` when
`0 < c`, `0 ≤ K x ≤ c ^ 2` on `closedBall x₀ (c * t₀ + r₀)`, and initial data vanish on
`closedBall x₀ (c * t₀ + r₀)`. -/
theorem eqOn_Icc_cone_of_eq_zero_on_ball [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c r₀ t₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (ht₀ : 0 ≤ t₀) {x₀ : E} {K : E → ℝ}
    {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K)
    (hK_nn : ∀ x ∈ Metric.closedBall x₀ (c * t₀ + r₀), 0 ≤ K x)
    (hK_bd : ∀ x ∈ Metric.closedBall x₀ (c * t₀ + r₀), K x ≤ c ^ 2)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ t ∈ Ioo 0 t₀, ∀ x ∈ Metric.closedBall x₀ (c * t₀ + r₀),
      timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = 0)
    (hinit : ∀ y ∈ Metric.closedBall x₀ (c * t₀ + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    ∀ t ∈ Icc 0 t₀, u t x₀ = 0 := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · intro t ht; rw [Icc_self, mem_singleton_iff] at ht; subst ht
    exact (hinit x₀ (Metric.mem_closedBall_self (by positivity))).1
  · exact eq_zero_on_cone_pos μ hc hr₀ ht₀_pos hK_cd hK_nn hK_bd hu hpde hinit

/-- Backward light-cone vanishing at `(t₀, x₀)`. -/
theorem eq_zero_on_cone_of_eq_zero_on_ball [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c r₀ t₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (ht₀ : 0 ≤ t₀) {x₀ : E} {K : E → ℝ}
    {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K)
    (hK_nn : ∀ x ∈ Metric.closedBall x₀ (c * t₀ + r₀), 0 ≤ K x)
    (hK_bd : ∀ x ∈ Metric.closedBall x₀ (c * t₀ + r₀), K x ≤ c ^ 2)
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ t ∈ Ioo 0 t₀, ∀ x ∈ Metric.closedBall x₀ (c * t₀ + r₀),
      timeDeriv (timeDeriv u) t x - divWaveOp K (u t) x = 0)
    (hinit : ∀ y ∈ Metric.closedBall x₀ (c * t₀ + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    u t₀ x₀ = 0 :=
  eqOn_Icc_cone_of_eq_zero_on_ball μ hc hr₀ ht₀ hK_cd hK_nn hK_bd hu hpde hinit t₀
    (right_mem_Icc.mpr ht₀)

/-- Finite speed of propagation for classical Cauchy solutions of `∂ₜ² u - div (K ∇ u) = 0`:
if `0 < c`, `0 ≤ K x ≤ c ^ 2` everywhere, and initial data `(u₀, u₁)` vanish for `L < ‖y‖`,
then `u t x = 0` for all `0 ≤ t` and `c * t + L < ‖x‖`. -/
theorem eq_zero_of_lt_norm_nonneg [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c L : ℝ} (hc : 0 < c) {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K) (hK_nn : ∀ x, 0 ≤ K x) (hK_bd : ∀ x, K x ≤ c ^ 2)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (htx : c * t + L < ‖x‖) :
    u t x = 0 := by
  set r₀ := (‖x‖ - (c * t + L)) / 2
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
  refine eq_zero_on_cone_of_eq_zero_on_ball μ hc hr₀ ht hK_cd
    (fun y _ ↦ hK_nn y) (fun y _ ↦ hK_bd y) hcauchy.toSolution.contDiff
    (fun s hs y _ ↦ hcauchy.toSolution.pde hs.1 y) (fun y hy ↦ ?_)
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
  have hy_norm : L < ‖y‖ := by
    have := norm_sub_norm_le x y
    dsimp only [r₀] at hy
    linarith
  rw [hcauchy.initial_pos, hcauchy.initial_vel]
  exact hsupp y hy_norm

/-- Finite speed of propagation for `timeAntideriv u`: `timeAntideriv u t x = 0` whenever
`0 ≤ t` and `c * t + L < ‖x‖`. -/
theorem eq_zero_timeAntideriv_of_lt_norm_nonneg [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c L : ℝ} (hc : 0 < c) {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K) (hK_nn : ∀ x, 0 ≤ K x) (hK_bd : ∀ x, K x ≤ c ^ 2)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E} (htx : c * t + L < ‖x‖) :
    timeAntideriv u t x = 0 := by
  rw [timeAntideriv_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
    intervalIntegral.integral_zero]
  rw [Set.uIcc_of_le ht, Set.mem_Icc] at hs
  exact eq_zero_of_lt_norm_nonneg μ hc hK_cd hK_nn hK_bd hcauchy hsupp hs.1 (by nlinarith [hs.2])

/-- Unconditional energy conservation `waveEnergy μ K u t = waveEnergy μ K u 0` for classical
Cauchy solutions with `0 ≤ K x ≤ c ^ 2` and compactly supported initial data. -/
theorem waveEnergy_eq_initial_of_compact_support [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c L : ℝ} (hc : 0 < c) {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K) (hK_nn : ∀ x, 0 ≤ K x) (hK_bd : ∀ x, K x ≤ c ^ 2)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    waveEnergy μ K u t = waveEnergy μ K u 0 := by
  refine waveEnergy_eq_initial μ hK_cd hcauchy.toSolution ht (R := c * t + L) fun s hs x hx ↦ ?_
  by_contra hmem
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
  exact hx (eq_zero_of_lt_norm_nonneg μ hc hK_cd hK_nn hK_bd hcauchy hsupp hs.1
    (by nlinarith [hs.2]))

/-- Unconditional energy identity for `timeAntideriv u` with compactly supported initial data. -/
theorem waveEnergy_timeAntideriv_eq_of_compact_support [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c L : ℝ} (hc : 0 < c) {K u₀ u₁ : E → ℝ} {u : ℝ → E → ℝ}
    (hK_cd : ContDiff ℝ 1 K) (hK_nn : ∀ x, 0 ≤ K x) (hK_bd : ∀ x, K x ≤ c ^ 2)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    waveEnergy μ K (timeAntideriv u) t =
      (1 / 2 : ℝ) * ∫ x, u₀ x ^ 2 ∂μ + ∫ x, u₁ x * timeAntideriv u t x ∂μ := by
  refine waveEnergy_timeAntideriv_eq μ hK_cd hcauchy ht (R := c * t + L) fun s hs x hx ↦ ?_
  by_contra hmem
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
  exact hx (eq_zero_of_lt_norm_nonneg μ hc hK_cd hK_nn hK_bd hcauchy hsupp hs.1
    (by nlinarith [hs.2]))

end ConeVanishing

end VariableWave

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman

import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Concentric-Disc Hardy--Stein Identity for Holomorphic Functions on the Unit Disc

Proves local integrability of $z \mapsto \|f(z)\|^{p - 2} \|f'(z)\|^2 \log(1/\|z\|)^\beta$
($p \ge 1$, $\beta > 0$) across isolated zeros of holomorphic functions on the open unit disc
`Metric.ball (0 : ℂ) 1` via power-series factorization, and establishes the radial Hardy--Stein
identity on concentric discs `Metric.ball (0 : ℂ) r` ($0 < r < 1$) via Green's identity applied to
smooth regularizations $(\|f(r w)\|^2 + \varepsilon^2)^{p/2}$.

## Main declarations

* `Complex.integrableOn_hardyStein_rpow_ball`:
  local Lebesgue integrability of
  `z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β` on `Metric.ball (0 : ℂ) r`
  ($0 < r < 1$) for holomorphic `f` on `Metric.ball (0 : ℂ) 1`, $1 \le p$, and $0 < \beta$.
* `Complex.integrableOn_hardyStein_ball`:
  integrability of `z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖)` on
  `Metric.ball (0 : ℂ) r` against `Complex.diskAreaMeasure`.
* `Complex.circleAverage_norm_rpow_sub_eq`:
  radial Hardy--Stein identity on concentric discs (`0 < r < 1`):
  $$\mathrm{circleAverage}\ (\|f \cdot\|^p)\ 0\ r - \|f(0)\|^p =
    \frac{p^2}{2} \int_{B(0, r)} \|f(z)\|^{p - 2} \|f'(z)\|^2 \log\frac{r}{\|z\|}\,\mathrm{d}A(z).$$

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Laplacian Real

namespace Complex

section ConcentricHardyStein

private lemma integrableOn_radial_majorant_ball {δ : ℝ} {h : ℝ → ℝ} (hmeas : Measurable h)
    (hh_nn : ∀ r ∈ Ioo (0 : ℝ) δ, 0 ≤ h r)
    (hint : ∫⁻ r in Ioo (0 : ℝ) δ, ENNReal.ofReal (r * h r) < ∞) :
    IntegrableOn (fun z : ℂ ↦ h ‖z‖) (ball (0 : ℂ) δ) volume := by
  refine ⟨(hmeas.comp continuous_norm.measurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r * h r)
  have hg_meas : Measurable g := (measurable_id.mul hmeas).ennreal_ofReal
  have hle :
      (∫⁻ p in _root_.polarCoord.target,
          ENNReal.ofReal p.1 *
            (ball (0 : ℂ) δ).indicator (fun z ↦ ‖h ‖z‖‖ₑ) (Complex.polarCoord.symm p)) ≤
        ∫⁻ p in Ioo (0 : ℝ) δ ×ˢ Ioo (-π) π, g p.1 := by
    rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← lintegral_indicator _root_.polarCoord.open_target.measurableSet]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ _root_.polarCoord.target
    · rw [indicator_of_mem hp]
      have hp1 : 0 < p.1 := hp.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
      by_cases hlt : p.1 < δ
      · have hmem : p ∈ Ioo (0 : ℝ) δ ×ˢ Ioo (-π) π := ⟨⟨hp1, hlt⟩, hp.2⟩
        have hball : Complex.polarCoord.symm p ∈ ball (0 : ℂ) δ := by
          rw [mem_ball_zero_iff, hnorm]; exact hlt
        rw [indicator_of_mem hmem, indicator_of_mem hball,
          hnorm, Real.eNorm_of_nonneg (hh_nn p.1 ⟨hp1, hlt⟩), ← ENNReal.ofReal_mul hp1.le]
      · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hnorm]; exact hlt), mul_zero]
        exact bot_le
    · rw [indicator_of_notMem hp]; exact bot_le
  refine hle.trans_lt ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ g p.1) (hg_meas.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    show π - -π = 2 * π by ring]
  rw [lintegral_mul_const _ hg_meas]
  exact ENNReal.mul_lt_top hint ENNReal.ofReal_lt_top

private lemma integrableOn_norm_inv_ball (δ : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-1 : ℝ)) (ball (0 : ℂ) δ) volume := by
  refine integrableOn_radial_majorant_ball (h := fun r ↦ r ^ (-1 : ℝ))
    (measurable_id.pow_const (-1 : ℝ)) (fun r hr ↦ Real.rpow_nonneg hr.1.le _) ?_
  have heq : ∫⁻ r in Ioo (0 : ℝ) δ, ENNReal.ofReal (r * r ^ (-1 : ℝ)) =
      ∫⁻ _ in Ioo (0 : ℝ) δ, (1 : ℝ≥0∞) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one]
  rw [heq, setLIntegral_const, one_mul, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private lemma integrableOn_norm_inv_mul_log_rpow_ball {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hβ : 0 < β) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-1 : ℝ) * Real.log (1 / ‖z‖) ^ β)
      (ball (0 : ℂ) δ) volume := by
  refine integrableOn_radial_majorant_ball (h := fun r ↦ r ^ (-1 : ℝ) * Real.log (1 / r) ^ β)
    ((measurable_id.pow_const (-1 : ℝ)).mul
      ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const β))
    (fun r hr ↦ mul_nonneg (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hr.1).mpr (hr.2.trans_le (by linarith)).le))
        _)) ?_
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : 0 < (2 * β)⁻¹)) 1 zero_lt_one
  set δ₁ : ℝ := min (δ / 2) (δ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ0) (half_pos hδ₀_pos)
  have hδ₁_lt_δ : δ₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ0)
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  have hlog_pow_le : ∀ r ∈ Ioo (0 : ℝ) δ₁, Real.log (1 / r) ^ β ≤ r ^ (-(1 / 2 : ℝ)) := by
    intro r ⟨hr0, hr1⟩
    have hr_lt1 : r < 1 := hr1.trans (hδ₁_lt_δ.trans_le (by linarith))
    have hlog_inv : Real.log (1 / r) = |Real.log r| := by
      rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hr0 hr_lt1)]
    have hmul_le : Real.log (1 / r) * r ^ (2 * β)⁻¹ ≤ 1 := by
      have h1 := hδ₀_bd hr0
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hr1.trans hδ₁_lt_δ₀)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)] at h1
      exact hlog_inv ▸ h1.le
    calc Real.log (1 / r) ^ β
        ≤ (r ^ (-(2 * β)⁻¹)) ^ β :=
          Real.rpow_le_rpow (Real.log_nonneg ((one_le_div hr0).mpr hr_lt1.le))
            (by rw [Real.rpow_neg hr0.le, ← one_div]
                exact (le_div_iff₀ (Real.rpow_pos_of_pos hr0 _)).mpr hmul_le) hβ.le
      _ = r ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_mul hr0.le]; congr 1; field_simp [hβ.ne']
  have hrhs_meas : Measurable
      (fun r : ℝ ↦ (Ioo (0 : ℝ) δ₁).indicator (fun x ↦ ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)))) r +
        ENNReal.ofReal (Real.log (1 / δ₁) ^ β)) :=
    (((measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioo)).add measurable_const
  have hpt : ∀ r ∈ Ioo (0 : ℝ) δ,
      ENNReal.ofReal (r * (r ^ (-1 : ℝ) * Real.log (1 / r) ^ β)) ≤
        (Ioo (0 : ℝ) δ₁).indicator (fun x ↦ ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)))) r +
          ENNReal.ofReal (Real.log (1 / δ₁) ^ β) := fun r hr ↦ by
    rw [← mul_assoc, Real.rpow_neg_one, mul_inv_cancel₀ hr.1.ne', one_mul]
    by_cases hr1 : r < δ₁
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hr.1, hr1⟩)]
      exact (ENNReal.ofReal_le_ofReal (hlog_pow_le r ⟨hr.1, hr1⟩)).trans le_self_add
    · have hlog_nn : 0 ≤ Real.log (1 / r) :=
        Real.log_nonneg ((one_le_div hr.1).mpr (hr.2.trans_le (by linarith)).le)
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlog_nn
        (Real.log_le_log (one_div_pos.mpr hr.1)
          (one_div_le_one_div_of_le hδ₁_pos (not_lt.mp hr1))) hβ.le)).trans le_add_self
  refine (setLIntegral_mono hrhs_meas hpt).trans_lt ?_
  rw [lintegral_add_right _ measurable_const]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) δ₁) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hδ₁_pos).mpr (by norm_num)
    have hle_ind : (∫⁻ r in Ioo (0 : ℝ) δ,
        (Ioo (0 : ℝ) δ₁).indicator (fun x ↦ ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)))) r) ≤
        ∫⁻ r in Ioo (0 : ℝ) δ₁, ‖r ^ (-(1 / 2 : ℝ))‖ₑ := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator measurableSet_Ioo]
      exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        (Real.eNorm_of_nonneg (Real.rpow_nonneg hr.1.le _)).symm)
    exact hle_ind.trans_lt hint_rpow.2
  · rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `AEStronglyMeasurable` helper for weighted Hardy--Stein integrands on measurable subsets of
`Metric.ball (0 : ℂ) 1`. -/
theorem aestronglyMeasurable_hardyStein_fun {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (p : ℝ) {g : ℂ → ℝ} (hg : Measurable g)
    {μ : Measure ℂ} {s : Set ℂ} (hs : s ⊆ ball (0 : ℂ) 1) (hsm : MeasurableSet s) :
    AEStronglyMeasurable
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * g z) (μ.restrict s) := by
  have hf_meas : AEStronglyMeasurable (fun z ↦ ‖f z‖ ^ (p - 2)) (μ.restrict s) := by
    have hm1 : AEMeasurable f (μ.restrict s) :=
      ((hf.continuousOn.mono hs).aestronglyMeasurable hsm).aemeasurable
    have hpow_m : Measurable (fun w : ℂ ↦ ‖w‖ ^ (p - 2)) :=
      continuous_norm.measurable.pow_const (p - 2)
    exact (hpow_m.comp_aemeasurable hm1).aestronglyMeasurable
  have hdf_meas : Measurable (fun z ↦ ‖deriv f z‖ ^ 2 * g z) :=
    ((measurable_deriv f).norm.pow_const 2).mul hg
  exact (hf_meas.mul hdf_meas.aestronglyMeasurable).congr (Eventually.of_forall fun z ↦ by
    dsimp only [Pi.mul_apply, Function.comp_apply]; ring)

private lemma hardyStein_rpow_local_bound {f h : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    {p δ₁ δ₂ δ' C_h M_h M_dh : ℝ} (hp : 1 ≤ p) (hδ'1 : δ' ≤ 1)
    (hsub_full : ball z₀ δ' ⊆ ball z₀ δ₁) (hsub_full₂ : ball z₀ δ' ⊆ ball z₀ δ₂)
    (hsub_cb : ball z₀ δ' ⊆ closedBall z₀ (δ' : ℝ))
    (hfac_ball : ∀ ⦃w⦄, dist w z₀ < δ₁ → f w = (w - z₀) ^ m • h w)
    (hh_an_ball : AnalyticOnNhd ℂ h (ball z₀ δ₂))
    (hM_h : ∀ z ∈ closedBall z₀ δ', ‖h z‖ ≤ M_h)
    (hM_dh : ∀ z ∈ closedBall z₀ δ', ‖deriv h z‖ ≤ M_dh)
    (hpow_h_le : ∀ z ∈ ball z₀ δ', ‖h z‖ ^ (p - 2) ≤ C_h) (hC_h_nn : 0 ≤ C_h)
    {z : ℂ} (hz : z ∈ ball z₀ δ') (hzne : z ≠ z₀) :
    ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 ≤ C_h * ((m : ℝ) * M_h + M_dh) ^ 2 * ‖z - z₀‖ ^ (-1 : ℝ) := by
  let C₁ : ℝ := (m : ℝ) * M_h + M_dh
  have hzz₀_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  have hzz₀_lt : ‖z - z₀‖ < δ' := mem_ball_iff_norm.mp hz
  have hzz₀_le1 : ‖z - z₀‖ ≤ 1 := hzz₀_lt.le.trans hδ'1
  have hfz_eq : f =ᶠ[𝓝 z] fun w ↦ (w - z₀) ^ m * h w := by
    filter_upwards [isOpen_ball.mem_nhds (hsub_full hz)] with w hw
    simpa [smul_eq_mul] using hfac_ball (mem_ball.mp hw)
  have hfz_val : f z = (z - z₀) ^ m * h z := hfz_eq.eq_of_nhds
  have hderiv_val : deriv f z =
      (m : ℂ) * (z - z₀) ^ (m - 1) * h z + (z - z₀) ^ m * deriv h z := by
    rw [hfz_eq.deriv_eq]
    have hhw_at : DifferentiableAt ℂ h z := (hh_an_ball z (hsub_full₂ hz)).differentiableAt
    have hpow_at : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ m)
        ((m : ℂ) * (z - z₀) ^ (m - 1) * 1) z :=
      (hasDerivAt_pow m (z - z₀)).comp z ((hasDerivAt_id z).sub_const z₀)
    have hmul_deriv := (hpow_at.mul hhw_at.hasDerivAt).deriv
    change deriv (fun w ↦ (w - z₀) ^ m * h w) z = _ at hmul_deriv
    rw [hmul_deriv]; ring
  have hnorm_fz_rpow : ‖f z‖ ^ (p - 2) ≤ C_h * ‖z - z₀‖ ^ ((m : ℝ) * (p - 2)) := by
    rw [hfz_val, norm_mul, norm_pow, Real.mul_rpow (pow_nonneg hzz₀_pos.le m) (norm_nonneg _),
      ← Real.rpow_natCast ‖z - z₀‖ m, ← Real.rpow_mul hzz₀_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpow_h_le z hz) (Real.rpow_nonneg hzz₀_pos.le _)
  have hnorm_dfz : ‖deriv f z‖ ≤ C₁ * ‖z - z₀‖ ^ (m - 1) := by
    rw [hderiv_val]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.cast_zero, zero_mul, Nat.zero_sub, pow_zero, one_mul, zero_add, C₁, mul_one]
      exact hM_dh z (hsub_cb hz)
    · have hm_sub : (z - z₀) ^ m = (z - z₀) ^ (m - 1) * (z - z₀) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      calc ‖(m : ℂ) * (z - z₀) ^ (m - 1) * h z + (z - z₀) ^ m * deriv h z‖
          ≤ ‖(m : ℂ) * (z - z₀) ^ (m - 1) * h z‖ + ‖(z - z₀) ^ m * deriv h z‖ :=
            norm_add_le _ _
        _ = (m : ℝ) * ‖z - z₀‖ ^ (m - 1) * ‖h z‖ +
              ‖z - z₀‖ ^ (m - 1) * (‖z - z₀‖ * ‖deriv h z‖) := by
            rw [hm_sub, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            ring
        _ ≤ (m : ℝ) * ‖z - z₀‖ ^ (m - 1) * M_h + ‖z - z₀‖ ^ (m - 1) * (1 * M_dh) := by
            gcongr
            · exact hM_h z (hsub_cb hz)
            · exact hM_dh z (hsub_cb hz)
        _ = C₁ * ‖z - z₀‖ ^ (m - 1) := by dsimp [C₁]; ring
  have hnorm_dfz_sq : ‖deriv f z‖ ^ 2 ≤ C₁ ^ 2 * ‖z - z₀‖ ^ (2 * (m - 1)) := by
    calc ‖deriv f z‖ ^ 2 ≤ (C₁ * ‖z - z₀‖ ^ (m - 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_dfz 2
      _ = C₁ ^ 2 * ‖z - z₀‖ ^ (2 * (m - 1)) := by rw [mul_pow, ← pow_mul, mul_comm 2]
  have hexp_le : ‖z - z₀‖ ^ ((m : ℝ) * (p - 2)) * ‖z - z₀‖ ^ (2 * (m - 1)) ≤
      ‖z - z₀‖ ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast ‖z - z₀‖ (2 * (m - 1)), ← Real.rpow_add hzz₀_pos]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0exp : ((0 : ℕ) : ℝ) * (p - 2) + ((2 * (0 - 1) : ℕ) : ℝ) = 0 := by norm_num
      rw [h0exp]
      exact Real.rpow_le_rpow_of_exponent_ge hzz₀_pos hzz₀_le1 (by norm_num)
    · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
      have hcast : ((2 * (m - 1) : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm_pos, Nat.cast_one]
      have hexp_eq : (m : ℝ) * (p - 2) + ((2 * (m - 1) : ℕ) : ℝ) = (m : ℝ) * p - 2 := by
        rw [hcast]; ring
      have hexp_ge : (-1 : ℝ) ≤ (m : ℝ) * p - 2 := by nlinarith
      rw [hexp_eq]
      exact Real.rpow_le_rpow_of_exponent_ge hzz₀_pos hzz₀_le1 hexp_ge
  calc ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2
      ≤ (C_h * ‖z - z₀‖ ^ ((m : ℝ) * (p - 2))) * (C₁ ^ 2 * ‖z - z₀‖ ^ (2 * (m - 1))) :=
        mul_le_mul hnorm_fz_rpow hnorm_dfz_sq (sq_nonneg _) (by positivity)
    _ = C_h * C₁ ^ 2 * (‖z - z₀‖ ^ ((m : ℝ) * (p - 2)) * ‖z - z₀‖ ^ (2 * (m - 1))) := by ring
    _ ≤ C_h * C₁ ^ 2 * ‖z - z₀‖ ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma integrableOn_hardyStein_rpow_nhds {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (han : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hzero : ¬ EqOn f 0 (ball (0 : ℂ) 1))
    {p β r : ℝ} (hp : 1 ≤ p) (hβ : 0 < β) (hr1 : r < 1)
    (z₀ : ℂ) (hz₀ : z₀ ∈ closedBall (0 : ℂ) r) :
    ∃ δ > 0, IntegrableOn
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β)
      (ball z₀ δ) volume := by
  have hg_meas : Measurable (fun z : ℂ ↦ Real.log (1 / ‖z‖) ^ β) :=
    (Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)).pow_const β
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz₀
  have hne_ev : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0 := fun hev ↦
    hzero (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀_ball hev)
  obtain ⟨m, h, hh_an, hh0, hfac⟩ :=
    (han z₀ hz₀_ball).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne_ev
  obtain ⟨δ₁, hδ₁_pos, hfac_ball⟩ := Metric.eventually_nhds_iff.mp hfac
  obtain ⟨δ₂, hδ₂_pos, hh_an_ball⟩ := hh_an.exists_ball_analyticOnNhd
  obtain ⟨δ₃, hδ₃_pos, hh_lower⟩ := Metric.eventually_nhds_iff.mp
    (hh_an.continuousAt.norm.tendsto.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hh0)))
  let R_mid : ℝ := (r + 1) / 2
  have hR_mid_lt : R_mid < 1 := by dsimp [R_mid]; linarith
  let δ_base : ℝ := min (min δ₁ δ₂) (min δ₃ (min ((1 - r) / 4) (1 / 4)))
  let δ : ℝ := if z₀ = 0 then δ_base else min δ_base (‖z₀‖ / 2)
  have hδ_pos : 0 < δ := by
    have hdb : 0 < δ_base := lt_min (lt_min hδ₁_pos hδ₂_pos)
      (lt_min hδ₃_pos (lt_min (by linarith) (by norm_num)))
    by_cases hz₀0 : z₀ = 0
    · simp [δ, hz₀0, hdb]
    · simp [δ, hz₀0, hdb, half_pos (norm_pos_iff.mpr hz₀0)]
  have hδ_le_base : δ ≤ δ_base := by by_cases hz₀0 : z₀ = 0 <;> simp [δ, hz₀0]
  have hδ_le_14 : δ ≤ 1 / 4 :=
    hδ_le_base.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_le_1mr : δ ≤ (1 - r) / 4 :=
    hδ_le_base.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_le_12 : δ' ≤ 1 / 2 := by dsimp [δ']; linarith
  have hδ'_le_1 : δ' ≤ 1 := by dsimp [δ']; linarith
  have hsub_full : ball z₀ δ' ⊆ ball z₀ δ := ball_subset_ball (half_lt_self hδ_pos).le
  have hball_sub_Rmid : ball z₀ δ' ⊆ ball (0 : ℂ) R_mid := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - z₀‖ < δ := mem_ball_iff_norm.mp (hsub_full hz)
    have h2 : ‖z₀‖ ≤ r := mem_closedBall_zero_iff.mp hz₀
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < δ + r := add_lt_add_of_lt_of_le h1 h2
      _ ≤ (1 - r) / 4 + r := by linarith
      _ < R_mid := by dsimp [R_mid]; linarith
  have hmeas_ball : AEStronglyMeasurable
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β)
      (volume.restrict (ball z₀ δ')) :=
    aestronglyMeasurable_hardyStein_fun hf p hg_meas
      (hball_sub_Rmid.trans (ball_subset_ball hR_mid_lt.le)) isOpen_ball.measurableSet
  have hball_sub_δ₁ : ball z₀ δ ⊆ ball z₀ δ₁ :=
    ball_subset_ball (hδ_le_base.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hball_sub_δ₂ : ball z₀ δ ⊆ ball z₀ δ₂ :=
    ball_subset_ball (hδ_le_base.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hball_sub_δ₃ : ball z₀ δ ⊆ ball z₀ δ₃ :=
    ball_subset_ball (hδ_le_base.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcb_sub_δ₂ : closedBall z₀ δ' ⊆ ball z₀ δ₂ :=
    (closedBall_subset_ball (half_lt_self hδ_pos)).trans hball_sub_δ₂
  obtain ⟨M_h, hM_h⟩ := (isCompact_closedBall z₀ δ').exists_bound_of_continuousOn
    (hh_an_ball.continuousOn.mono hcb_sub_δ₂)
  obtain ⟨M_dh, hM_dh⟩ := (isCompact_closedBall z₀ δ').exists_bound_of_continuousOn
    (hh_an_ball.deriv.continuousOn.mono hcb_sub_δ₂)
  have hc_pos : 0 < ‖h z₀‖ / 2 := half_pos (norm_pos_iff.mpr hh0)
  let C_h : ℝ := max ((‖h z₀‖ / 2) ^ (p - 2)) (M_h ^ (p - 2))
  have hC_h_nn : 0 ≤ C_h := le_trans (Real.rpow_nonneg hc_pos.le _) (le_max_left _ _)
  have hpow_h_le : ∀ z ∈ ball z₀ δ', ‖h z‖ ^ (p - 2) ≤ C_h := fun z hz ↦ by
    have hlo : ‖h z₀‖ / 2 ≤ ‖h z‖ := (hh_lower (mem_ball.mp (hball_sub_δ₃ (hsub_full hz)))).le
    by_cases hp2 : 2 ≤ p
    · exact (Real.rpow_le_rpow (norm_nonneg _) (hM_h z (ball_subset_closedBall hz))
        (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc_pos hlo (by linarith)).trans (le_max_left _ _)
  let C₁ : ℝ := (m : ℝ) * M_h + M_dh
  have hpre_le : ∀ z ∈ ball z₀ δ', z ≠ z₀ →
      ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 ≤ C_h * C₁ ^ 2 * ‖z - z₀‖ ^ (-1 : ℝ) := fun z hz hzne ↦
    hardyStein_rpow_local_bound hp hδ'_le_1 (hsub_full.trans hball_sub_δ₁)
      (hsub_full.trans hball_sub_δ₂) ball_subset_closedBall hfac_ball hh_an_ball hM_h hM_dh
      hpow_h_le hC_h_nn hz hzne
  refine ⟨δ', hδ'_pos, ?_⟩
  by_cases hz₀0 : z₀ = 0
  · subst hz₀0
    refine ((integrableOn_norm_inv_mul_log_rpow_ball hδ'_pos hδ'_le_12 hβ).const_mul
      (C_h * C₁ ^ 2)).mono' hmeas_ball ?_
    have hne_ae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) δ'), z ≠ (0 : ℂ) :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne_ae] with z hz hzne
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hzn_lt1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans_le (by linarith)
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) :=
      Real.log_nonneg ((one_le_div hzn_pos).mpr hzn_lt1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (sq_nonneg _)) (Real.rpow_nonneg hlog_nn _))]
    have h1 := hpre_le z hz hzne
    rw [sub_zero] at h1
    calc ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β
        ≤ (C_h * C₁ ^ 2 * ‖z‖ ^ (-1 : ℝ)) * Real.log (1 / ‖z‖) ^ β :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlog_nn _)
      _ = C_h * C₁ ^ 2 * (‖z‖ ^ (-1 : ℝ) * Real.log (1 / ‖z‖) ^ β) := by ring
  · have hδ_le_half_norm : δ ≤ ‖z₀‖ / 2 := by simp [δ, hz₀0]
    have hnorm_lo : ∀ z ∈ ball z₀ δ', ‖z₀‖ / 2 ≤ ‖z‖ := fun z hz ↦ by
      have h1 : ‖z - z₀‖ < δ' := mem_ball_iff_norm.mp hz
      have h2 : ‖z₀‖ ≤ ‖z‖ + ‖z - z₀‖ := by
        simpa only [add_sub_cancel] using norm_add_le z (z₀ - z) |>.trans_eq (by rw [norm_sub_rev])
      dsimp [δ'] at h1; linarith
    let C_log : ℝ := Real.log (1 / (‖z₀‖ / 2)) ^ β
    have hint_trans : IntegrableOn (fun z : ℂ ↦ ‖z - z₀‖ ^ (-1 : ℝ)) (ball z₀ δ') volume := by
      have hpre : (fun z : ℂ ↦ z + -z₀) ⁻¹' ball (0 : ℂ) δ' = ball z₀ δ' := by
        ext z; simp [dist_eq_norm, sub_eq_add_neg]
      have hfun_eq : (fun z : ℂ ↦ ‖z - z₀‖ ^ (-1 : ℝ)) =
          (fun w : ℂ ↦ ‖w‖ ^ (-1 : ℝ)) ∘ (fun z : ℂ ↦ z + -z₀) := by
        funext z; simp [sub_eq_add_neg]
      rw [IntegrableOn, ← hpre, hfun_eq]
      exact ((measurePreserving_add_right volume (-z₀)).integrableOn_comp_preimage
        (Homeomorph.addRight (-z₀)).measurableEmbedding).mpr (integrableOn_norm_inv_ball δ')
    refine (hint_trans.const_mul (C_h * C₁ ^ 2 * C_log)).mono' hmeas_ball ?_
    have hne_ae : ∀ᵐ z ∂volume.restrict (ball z₀ δ'), z ≠ z₀ :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne_ae] with z hz hzne
    have hzn_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hz₀0)) (hnorm_lo z hz)
    have hzn_lt1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp (hball_sub_Rmid hz)).trans hR_mid_lt
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := Real.log_nonneg ((one_le_div hzn_pos).mpr hzn_lt1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (sq_nonneg _)) (Real.rpow_nonneg hlog_nn _))]
    have hlog_le : Real.log (1 / ‖z‖) ^ β ≤ C_log :=
      Real.rpow_le_rpow hlog_nn (Real.log_le_log (one_div_pos.mpr hzn_pos)
        (one_div_le_one_div_of_le (half_pos (norm_pos_iff.mpr hz₀0)) (hnorm_lo z hz))) hβ.le
    calc ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β
        ≤ (C_h * C₁ ^ 2 * ‖z - z₀‖ ^ (-1 : ℝ)) * C_log :=
          mul_le_mul (hpre_le z hz hzne) hlog_le (Real.rpow_nonneg hlog_nn _) (by positivity)
      _ = C_h * C₁ ^ 2 * C_log * ‖z - z₀‖ ^ (-1 : ℝ) := by ring

/-- Local Lebesgue integrability of
`z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β` on `Metric.ball (0 : ℂ) r`
($0 < r < 1$) for any holomorphic function `f` on `Metric.ball (0 : ℂ) 1`, $1 \le p$, and
$0 < \beta$. -/
theorem integrableOn_hardyStein_rpow_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p β r : ℝ}
    (hp : 1 ≤ p) (hβ : 0 < β) (_hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β)
      (ball (0 : ℂ) r) volume := by
  have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  by_cases hzero : EqOn f 0 (ball (0 : ℂ) 1)
  · have hcongr : EqOn (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β)
        (fun _ ↦ 0) (ball (0 : ℂ) r) := fun z hz ↦ by
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
      have hfz : f z = 0 := hzero hz1
      have hdfz : deriv f z = 0 := by
        have hev : f =ᶠ[𝓝 z] 0 := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz1) hzero
        rw [hev.deriv_eq]; simp
      simp [hfz, hdfz]
    exact (integrableOn_zero (μ := volume) (s := ball (0 : ℂ) r)).congr_fun
      (fun z hz ↦ (hcongr hz).symm) isOpen_ball.measurableSet
  · have hloc : ∀ z₀ : closedBall (0 : ℂ) r,
        ∃ δ > 0, IntegrableOn
          (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β)
          (ball z₀.val δ) volume := fun ⟨z₀, hz₀⟩ ↦
      integrableOn_hardyStein_rpow_nhds hf han hzero hp hβ hr1 z₀ hz₀
    choose δ hδ_pos hδ_int using hloc
    let radius : ℂ → ℝ := fun z₀ ↦
      @dite _ (z₀ ∈ closedBall (0 : ℂ) r) (Classical.propDecidable _) (fun h ↦ δ ⟨z₀, h⟩)
        (fun _ ↦ 1)
    have hrad_open : ∀ z₀ ∈ closedBall (0 : ℂ) r, ball z₀ (radius z₀) ∈ 𝓝 z₀ := fun z₀ hz₀ ↦ by
      rw [show radius z₀ = δ ⟨z₀, hz₀⟩ from dite_eq_left hz₀]
      exact isOpen_ball.mem_nhds (mem_ball_self (hδ_pos ⟨z₀, hz₀⟩))
    obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_nhds_subcover
      (fun z₀ ↦ ball z₀ (radius z₀)) hrad_open
    have hunion : IntegrableOn
        (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ β)
        (⋃ z₀ ∈ s, ball z₀ (radius z₀)) volume :=
      integrableOn_finset_iUnion.mpr fun z₀ hz₀s ↦ by
        have hz₀ : z₀ ∈ closedBall (0 : ℂ) r := hs_sub z₀ hz₀s
        rw [show radius z₀ = δ ⟨z₀, hz₀⟩ from dite_eq_left hz₀]
        exact hδ_int ⟨z₀, hz₀⟩
    exact hunion.mono_set (ball_subset_closedBall.trans hs_cov)

/-- Local integrability of the radial Hardy--Stein integrand on `Metric.ball (0 : ℂ) r`
(`0 < r < 1`) for any holomorphic function `f` on `Metric.ball (0 : ℂ) 1` and `1 ≤ p`. -/
theorem integrableOn_hardyStein_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p r : ℝ}
    (hp : 1 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖))
      (ball (0 : ℂ) r) diskAreaMeasure := by
  have h1 := integrableOn_hardyStein_rpow_ball hf hp zero_lt_one hr0 hr1
  have hg_meas : Measurable (fun z : ℂ ↦ Real.log (r / ‖z‖)) :=
    Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)
  have hmeas := aestronglyMeasurable_hardyStein_fun hf p hg_meas (μ := volume)
    (ball_subset_ball hr1.le) isOpen_ball.measurableSet
  rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict isOpen_ball.measurableSet,
    inter_eq_left.mpr (ball_subset_ball hr1.le)]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  refine h1.mono' hmeas ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlog_nn : 0 ≤ Real.log (r / ‖z‖) :=
      Real.log_nonneg ((one_le_div hzn_pos).mpr hzr.le)
    have hlog_le : Real.log (r / ‖z‖) ≤ Real.log (1 / ‖z‖) :=
      Real.log_le_log (div_pos hr0 hzn_pos) (div_le_div_of_nonneg_right hr1.le hzn_pos.le)
    have hprod_nn : 0 ≤ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) hlog_nn
    rw [Real.norm_of_nonneg hprod_nn, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hlog_le
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))

private lemma ae_ne_zero_of_not_eqOn_ball {q : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R)) (hq_not_zero : ¬ EqOn q 0 (ball (0 : ℂ) R)) :
    ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1), q w ≠ 0 ∧ w ≠ 0 := by
  have hq_an : AnalyticOnNhd ℂ q (ball (0 : ℂ) R) := hq.analyticOnNhd isOpen_ball
  have hcnt : {w ∈ ball (0 : ℂ) 1 | q w = 0}.Countable := by
    have hloc_fin : ∀ z₀ : closedBall (0 : ℂ) 1,
        ∃ δ > 0, (ball z₀.val δ ∩ {w | q w = 0}).Subsingleton := by
      rintro ⟨z₀, hz₀⟩
      have hz₀R : z₀ ∈ ball (0 : ℂ) R := closedBall_subset_ball hR hz₀
      rcases (hq_an z₀ hz₀R).eventually_eq_zero_or_eventually_ne_zero with hev0 | hev_ne
      · exfalso
        exact hq_not_zero (hq_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) R).isPreconnected hz₀R hev0)
      · rw [eventually_nhdsWithin_iff] at hev_ne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_ne
        refine ⟨δ, hδ_pos, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
        have h1 : w₁ = z₀ := by by_contra hne; exact hδ (mem_ball.mp hw₁.1) hne hw₁.2
        have h2 : w₂ = z₀ := by by_contra hne; exact hδ (mem_ball.mp hw₂.1) hne hw₂.2
        exact h1.trans h2.symm
    choose δ hδ_pos hδ_sub using hloc_fin
    let rad : ℂ → ℝ := fun z₀ ↦
      @dite _ (z₀ ∈ closedBall (0 : ℂ) 1) (Classical.propDecidable _)
        (fun h ↦ δ ⟨z₀, h⟩) (fun _ ↦ 1)
    have hrad_nhds : ∀ z₀ ∈ closedBall (0 : ℂ) 1, ball z₀ (rad z₀) ∈ 𝓝 z₀ := fun z₀ hz₀ ↦ by
      rw [show rad z₀ = δ ⟨z₀, hz₀⟩ from dite_eq_left hz₀]
      exact isOpen_ball.mem_nhds (mem_ball_self (hδ_pos ⟨z₀, hz₀⟩))
    obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_nhds_subcover
      (fun z₀ ↦ ball z₀ (rad z₀)) hrad_nhds
    have hsub_union : {w ∈ ball (0 : ℂ) 1 | q w = 0} ⊆
        ⋃ z₀ ∈ t, (ball z₀ (rad z₀) ∩ {w | q w = 0}) := fun w hw ↦ by
      obtain ⟨z₀, hz₀t, hw_ball⟩ := mem_iUnion₂.mp (ht_cov (ball_subset_closedBall hw.1))
      exact mem_iUnion₂.mpr ⟨z₀, hz₀t, hw_ball, hw.2⟩
    exact (t.countable_toSet.biUnion fun z₀ hz₀t ↦ by
      have hz₀ : z₀ ∈ closedBall (0 : ℂ) 1 := ht_sub z₀ hz₀t
      rw [show rad z₀ = δ ⟨z₀, hz₀⟩ from dite_eq_left hz₀]
      exact (hδ_sub ⟨z₀, hz₀⟩).countable).mono hsub_union
  have hae1 : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1), q w ≠ 0 := by
    rw [ae_restrict_iff' isOpen_ball.measurableSet, eventually_iff_exists_mem]
    exact ⟨({w ∈ ball (0 : ℂ) 1 | q w = 0})ᶜ,
      compl_mem_ae_iff.mpr (hcnt.measure_zero volume), fun w hw hwb hqw ↦ hw ⟨hwb, hqw⟩⟩
  have hae2 : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1), w ≠ (0 : ℂ) :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [hae1, hae2] with w hw1 hw2 using ⟨hw1, hw2⟩

private lemma laplacian_eps_norm_bound {q : ℂ → ℂ} {R p M_q M_dq : ℝ} (hR : 1 < R) (hp : 1 ≤ p)
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) R))
    (hM_q : ∀ w ∈ closedBall (0 : ℂ) 1, ‖q w‖ ≤ M_q)
    (hM_dq : ∀ w ∈ closedBall (0 : ℂ) 1, ‖deriv q w‖ ≤ M_dq)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hqw : q w ≠ 0) (hw0 : w ≠ 0) :
    ‖Real.log (1 / ‖w‖) * Δ (fun y ↦ (‖q y‖ ^ 2 + ε ^ 2) ^ (p / 2)) w‖ ≤
      if p < 2 then 2 * p * (‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖))
      else 2 * p * (p + 1) * (M_q ^ 2 + 1) ^ (p / 2 - 1) * M_dq ^ 2 * Real.log (1 / ‖w‖) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hwR : w ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hw
  have hlog_nn : 0 ≤ Real.log (1 / ‖w‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hw0)).mpr (mem_ball_zero_iff.mp hw).le)
  have hΔ_eq := laplacian_norm_sq_add_rpow isOpen_ball hq hε_pos.ne' (p / 2) hwR
  set s := ‖q w‖ ^ 2 + ε ^ 2
  have hs_pos : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε_pos)
  have hΔ_nn : 0 ≤ Δ (fun y ↦ (‖q y‖ ^ 2 + ε ^ 2) ^ (p / 2)) w := by
    rw [hΔ_eq]; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hlog_nn hΔ_nn), hΔ_eq]
  by_cases hp2 : p < 2
  · simp only [hp2, ↓reduceIte]
    have h1 : (p / 2) * ‖q w‖ ^ 2 + ε ^ 2 ≤ s := by dsimp only [s]; nlinarith [sq_nonneg ‖q w‖]
    have hqw_pos : 0 < ‖q w‖ := norm_pos_iff.mpr hqw
    have h2 : s ^ (p / 2 - 1) ≤ ‖q w‖ ^ (p - 2) := by
      calc s ^ (p / 2 - 1) ≤ (‖q w‖ ^ 2) ^ (p / 2 - 1) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hqw_pos)
              (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
        _ = ‖q w‖ ^ (p - 2) := by
            rw [← Real.rpow_natCast ‖q w‖ 2, ← Real.rpow_mul hqw_pos.le]; congr 1; ring
    have hpow_s : s ^ (p / 2 - 2) * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2) ≤ s ^ (p / 2 - 1) := by
      calc s ^ (p / 2 - 2) * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2)
          ≤ s ^ (p / 2 - 2) * s := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs_pos.le _)
        _ = s ^ (p / 2 - 1) := by rw [← Real.rpow_add_one hs_pos.ne']; congr 1; ring
    calc Real.log (1 / ‖w‖) *
          (4 * (p / 2) * s ^ (p / 2 - 2) * ‖deriv q w‖ ^ 2 * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2))
        = 2 * p * (s ^ (p / 2 - 2) * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2)) *
            ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖) := by ring
      _ ≤ 2 * p * ‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖) := by
          gcongr; exact hpow_s.trans h2
      _ = 2 * p * (‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖)) := by ring
  · simp only [hp2, ↓reduceIte]
    have hp_ge2 : 2 ≤ p := not_lt.mp hp2
    have h1 : (p / 2) * ‖q w‖ ^ 2 + ε ^ 2 ≤ (p + 1) * s := by
      dsimp only [s]; nlinarith [sq_nonneg ‖q w‖, sq_nonneg ε]
    have hs_le : s ≤ M_q ^ 2 + 1 := by
      have hq_le : ‖q w‖ ≤ M_q := hM_q w (ball_subset_closedBall hw)
      have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
      dsimp only [s]; nlinarith [norm_nonneg (q w)]
    have hpow_s : s ^ (p / 2 - 2) * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2) ≤
        (p + 1) * (M_q ^ 2 + 1) ^ (p / 2 - 1) := by
      calc s ^ (p / 2 - 2) * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2)
          ≤ s ^ (p / 2 - 2) * ((p + 1) * s) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs_pos.le _)
        _ = (p + 1) * s ^ (p / 2 - 1) := by
            rw [mul_left_comm, ← Real.rpow_add_one hs_pos.ne']; congr 2; ring
        _ ≤ (p + 1) * (M_q ^ 2 + 1) ^ (p / 2 - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_pos.le hs_le (by linarith))
              (by positivity)
    have hdq_le : ‖deriv q w‖ ^ 2 ≤ M_dq ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM_dq w (ball_subset_closedBall hw)) 2
    calc Real.log (1 / ‖w‖) *
          (4 * (p / 2) * s ^ (p / 2 - 2) * ‖deriv q w‖ ^ 2 * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2))
        = 2 * p * (s ^ (p / 2 - 2) * ((p / 2) * ‖q w‖ ^ 2 + ε ^ 2)) *
            ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖) := by ring
      _ ≤ 2 * p * ((p + 1) * (M_q ^ 2 + 1) ^ (p / 2 - 1)) * M_dq ^ 2 * Real.log (1 / ‖w‖) := by
          gcongr
      _ = 2 * p * (p + 1) * (M_q ^ 2 + 1) ^ (p / 2 - 1) * M_dq ^ 2 * Real.log (1 / ‖w‖) := by ring

private lemma tendsto_integral_laplacian_mul_log {f : ℂ → ℂ} {r p M_q M_dq : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 1 ≤ p)
    (hq : DifferentiableOn ℂ (fun w ↦ f ((r : ℂ) * w)) (ball (0 : ℂ) r⁻¹))
    (hpull_int : IntegrableOn
      (fun w ↦ ‖f ((r : ℂ) * w)‖ ^ (p - 2) * ‖deriv (fun y ↦ f ((r : ℂ) * y)) w‖ ^ 2 *
        Real.log (1 / ‖w‖))
      (ball (0 : ℂ) 1) volume)
    (hzeros_null : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1), f ((r : ℂ) * w) ≠ 0 ∧ w ≠ 0)
    (hM_q : ∀ w ∈ closedBall (0 : ℂ) 1, ‖f ((r : ℂ) * w)‖ ≤ M_q)
    (hM_dq : ∀ w ∈ closedBall (0 : ℂ) 1, ‖deriv (fun y ↦ f ((r : ℂ) * y)) w‖ ≤ M_dq)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_le1 : ∀ n, ε n ≤ 1)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ w in ball (0 : ℂ) 1,
        Real.log (1 / ‖w‖) * Δ (fun y ↦ (‖f ((r : ℂ) * y)‖ ^ 2 + (ε n) ^ 2) ^ (p / 2)) w)
      atTop (𝓝 (∫ w in ball (0 : ℂ) 1,
        p ^ 2 * (‖f ((r : ℂ) * w)‖ ^ (p - 2) * ‖deriv (fun y ↦ f ((r : ℂ) * y)) w‖ ^ 2 *
          Real.log (1 / ‖w‖)))) := by
  let q : ℂ → ℂ := fun w ↦ f ((r : ℂ) * w)
  let R : ℝ := r⁻¹
  have hR : 1 < R := (one_lt_inv₀ hr0).mpr hr1
  let u : ℕ → ℂ → ℝ := fun n y ↦ (‖q y‖ ^ 2 + (ε n) ^ 2) ^ (p / 2)
  let F : ℕ → ℂ → ℝ := fun n w ↦ Real.log (1 / ‖w‖) * Δ (u n) w
  let G₀ : ℂ → ℝ := fun w ↦ p ^ 2 * (‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖))
  let B : ℂ → ℝ := fun w ↦
    if p < 2 then 2 * p * (‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖))
    else 2 * p * (p + 1) * (M_q ^ 2 + 1) ^ (p / 2 - 1) * M_dq ^ 2 * Real.log (1 / ‖w‖)
  have hB_int : IntegrableOn B (ball (0 : ℂ) 1) volume := by
    by_cases hp2 : p < 2
    · simp only [B, hp2, ↓reduceIte]; exact hpull_int.const_mul (2 * p)
    · simp only [B, hp2, ↓reduceIte]; exact integrableOn_log_inv_norm_ball.const_mul _
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (ball (0 : ℂ) 1)) := by
    intro n
    have hcont_Δ : ContinuousOn (Δ (u n)) (ball (0 : ℂ) 1) := by
      have hform : ContinuousOn
          (fun z ↦ 4 * (p / 2) * (‖q z‖ ^ 2 + (ε n) ^ 2) ^ (p / 2 - 2) *
            ‖deriv q z‖ ^ 2 * ((p / 2) * ‖q z‖ ^ 2 + (ε n) ^ 2)) (ball (0 : ℂ) 1) :=
        (((continuousOn_const.mul
          ((((hq.continuousOn.mono (ball_subset_ball hR.le)).norm.pow 2).add
            continuousOn_const).rpow_const fun z _ ↦
            Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _)
              (sq_pos_of_pos (hε_pos n))).ne')).mul
          (((hq.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
            (ball_subset_ball hR.le)).norm.pow 2)).mul
          ((continuousOn_const.mul
            ((hq.continuousOn.mono (ball_subset_ball hR.le)).norm.pow 2)).add
            continuousOn_const))
      exact hform.congr fun z hz ↦
        laplacian_norm_sq_add_rpow isOpen_ball hq (hε_pos n).ne' (p / 2)
          (ball_subset_ball hR.le hz)
    exact ((Real.measurable_log.comp
      (measurable_const.div continuous_norm.measurable)).aestronglyMeasurable.mul
      (hcont_Δ.aestronglyMeasurable isOpen_ball.measurableSet))
  have hF_bound : ∀ n : ℕ, ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1), ‖F n w‖ ≤ B w := fun n ↦ by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hzeros_null] with w hw ⟨hqw, hw0⟩
    exact laplacian_eps_norm_bound hR hp hq hM_q hM_dq (hε_pos n) (hε_le1 n) hw hqw hw0
  have hF_lim : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n ↦ F n w) atTop (𝓝 (G₀ w)) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hzeros_null] with w hw ⟨hqw, _⟩
    have hwR : w ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hw
    have hqw_pos : 0 < ‖q w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqw)
    have hs_tend : Tendsto (fun n ↦ ‖q w‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖q w‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε_tend.pow 2)
    have hrpow_tend : Tendsto (fun n ↦ (‖q w‖ ^ 2 + (ε n) ^ 2) ^ (p / 2 - 2)) atTop
        (𝓝 ((‖q w‖ ^ 2) ^ (p / 2 - 2))) :=
      (Real.continuousAt_rpow_const (‖q w‖ ^ 2) (p / 2 - 2) (Or.inl hqw_pos.ne')).tendsto.comp
        hs_tend
    have hlin_tend : Tendsto (fun n ↦ (p / 2) * ‖q w‖ ^ 2 + (ε n) ^ 2) atTop
        (𝓝 ((p / 2) * ‖q w‖ ^ 2)) := by simpa using tendsto_const_nhds.add (hε_tend.pow 2)
    have hprod_tend :=
      (((tendsto_const_nhds (x := 4 * (p / 2))).mul hrpow_tend).mul
        (tendsto_const_nhds (x := ‖deriv q w‖ ^ 2))).mul hlin_tend
    have hlim_val : 4 * (p / 2) * (‖q w‖ ^ 2) ^ (p / 2 - 2) * ‖deriv q w‖ ^ 2 *
        ((p / 2) * ‖q w‖ ^ 2) = p ^ 2 * ‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 := by
      have h1 : (‖q w‖ ^ 2) ^ (p / 2 - 2) * ‖q w‖ ^ 2 = ‖q w‖ ^ (p - 2) := by
        rw [← Real.rpow_add_one hqw_pos.ne', ← Real.rpow_natCast ‖q w‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      calc 4 * (p / 2) * (‖q w‖ ^ 2) ^ (p / 2 - 2) * ‖deriv q w‖ ^ 2 * ((p / 2) * ‖q w‖ ^ 2)
          = p ^ 2 * ((‖q w‖ ^ 2) ^ (p / 2 - 2) * ‖q w‖ ^ 2) * ‖deriv q w‖ ^ 2 := by ring
        _ = p ^ 2 * ‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 := by rw [h1]
    rw [hlim_val] at hprod_tend
    have hmul_log := (tendsto_const_nhds (x := Real.log (1 / ‖w‖))).mul hprod_tend
    have heq_G₀ : Real.log (1 / ‖w‖) * (p ^ 2 * ‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2) = G₀ w := by
      dsimp only [G₀]; ring
    rw [heq_G₀] at hmul_log
    refine hmul_log.congr fun n ↦ ?_
    dsimp only [F, u]; rw [laplacian_norm_sq_add_rpow isOpen_ball hq (hε_pos n).ne' (p / 2) hwR]
  exact tendsto_integral_of_dominated_convergence B hF_meas hB_int hF_bound hF_lim

private lemma tendsto_circleAverage_norm_sq_add_eps {f : ℂ → ℂ} {r p M_q : ℝ}
    (hp0 : 0 < p) (hq_cont_cl : ContinuousOn (fun w ↦ f ((r : ℂ) * w)) (closedBall (0 : ℂ) 1))
    (hM_q : ∀ w ∈ closedBall (0 : ℂ) 1, ‖f ((r : ℂ) * w)‖ ≤ M_q)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_le1 : ∀ n, ε n ≤ 1)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.circleAverage (fun y ↦ (‖f ((r : ℂ) * y)‖ ^ 2 + (ε n) ^ 2) ^ (p / 2)) 0 1)
      atTop (𝓝 (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r)) := by
  let q : ℂ → ℂ := fun w ↦ f ((r : ℂ) * w)
  let u : ℕ → ℂ → ℝ := fun n y ↦ (‖q y‖ ^ 2 + (ε n) ^ 2) ^ (p / 2)
  simp only [Real.circleAverage_def, smul_eq_mul]
  refine Tendsto.const_mul _ ?_
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hdom_tend : Tendsto (fun n ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), u n (circleMap 0 1 θ))
      atTop (𝓝 (∫ θ in Ioc (0 : ℝ) (2 * π), ‖f (circleMap 0 r θ)‖ ^ p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (M_q ^ 2 + 1) ^ (p / 2))
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun θ ↦ ?_)
    · have hc : Continuous (fun θ : ℝ ↦ u n (circleMap 0 1 θ)) := by
        have hqc : Continuous (fun θ : ℝ ↦ q (circleMap 0 1 θ)) :=
          hq_cont_cl.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by simp
        exact ((hqc.norm.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (half_pos hp0).le
      exact hc.aestronglyMeasurable
    · have hq_le : ‖q (circleMap 0 1 θ)‖ ≤ M_q := hM_q _ (by simp)
      have hε_sq : (ε n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le1 n]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity)
        (by nlinarith [norm_nonneg (q (circleMap 0 1 θ))]) (half_pos hp0).le
    · have hcm_eq : q (circleMap 0 1 θ) = f (circleMap 0 r θ) := by simp [q, circleMap]
      have hs_θ : Tendsto (fun n ↦ ‖f (circleMap 0 r θ)‖ ^ 2 + (ε n) ^ 2) atTop
          (𝓝 (‖f (circleMap 0 r θ)‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_tend.pow 2)
      have hr_θ := (Real.continuousAt_rpow_const (‖f (circleMap 0 r θ)‖ ^ 2) (p / 2)
        (Or.inr (half_pos hp0).le)).tendsto.comp hs_θ
      have hp_θ : (‖f (circleMap 0 r θ)‖ ^ 2) ^ (p / 2) = ‖f (circleMap 0 r θ)‖ ^ p := by
        rw [← Real.rpow_natCast ‖f (circleMap 0 r θ)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hp_θ] at hr_θ
      exact hr_θ.congr fun n ↦ by simp [u, hcm_eq]
  simpa [intervalIntegral.integral_of_le Real.two_pi_pos.le] using hdom_tend

private lemma hardyStein_rescale_pullback {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p r : ℝ}
    (hp : 1 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    let q : ℂ → ℂ := fun w ↦ f ((r : ℂ) * w)
    IntegrableOn (fun w ↦ ‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖))
        (ball (0 : ℂ) 1) volume ∧
      ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖) =
        ∫ w in ball (0 : ℂ) 1, ‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖) := by
  intro q
  have hmaps : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      exact (mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hw)).trans hr1
  have hq_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv q w = (r : ℂ) * deriv f ((r : ℂ) * w) :=
    fun w hw ↦ by
      have hf_at := hf.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))
      simpa only [Function.comp_def, id_eq, mul_one, mul_comm (deriv f _)] using
        (hf_at.hasDerivAt.comp w ((hasDerivAt_id w).const_mul (r : ℂ))).deriv
  have hint_r_vol : IntegrableOn
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖))
      (ball (0 : ℂ) r) volume := by
    have hdisk := integrableOn_hardyStein_ball hf hp hr0 hr1
    rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet,
      inter_eq_left.mpr (ball_subset_ball hr1.le),
      integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
        ENNReal.ofReal_ne_top] at hdisk
    exact hdisk
  have hbij_scale : BijOn (fun w : ℂ ↦ (r : ℂ) * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) r) := by
    refine ⟨fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hw),
      fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') h,
      fun z hz ↦ ⟨((r⁻¹ : ℝ) : ℂ) * z, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr0.le),
          ← div_eq_inv_mul, div_lt_one hr0]
        exact mem_ball_zero_iff.mp hz, by
        dsimp only; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne',
          Complex.ofReal_one, one_mul]⟩⟩
  have hscale_diff : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (fun y : ℂ ↦ (r : ℂ) * y) w :=
    fun _ _ ↦ differentiableAt_id.const_mul (r : ℂ)
  have hscale_integrand : ∀ w ∈ ball (0 : ℂ) 1,
      ‖deriv (fun y : ℂ ↦ (r : ℂ) * y) w‖ ^ 2 •
        (‖f ((r : ℂ) * w)‖ ^ (p - 2) * ‖deriv f ((r : ℂ) * w)‖ ^ 2 *
          Real.log (r / ‖(r : ℂ) * w‖)) =
        ‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖) := fun w hw ↦ by
    rw [show deriv (fun y : ℂ ↦ (r : ℂ) * y) w = (r : ℂ) by simp,
      Complex.norm_of_nonneg hr0.le, smul_eq_mul, hq_deriv w hw,
      show ‖(r : ℂ) * deriv f ((r : ℂ) * w)‖ ^ 2 = r ^ 2 * ‖deriv f ((r : ℂ) * w)‖ ^ 2 by
        rw [norm_mul, Complex.norm_of_nonneg hr0.le, mul_pow]]
    have hlog_eq : Real.log (r / ‖(r : ℂ) * w‖) = Real.log (1 / ‖w‖) := by
      by_cases hw0 : w = 0
      · subst hw0; simp
      · rw [norm_mul, Complex.norm_of_nonneg hr0.le, show r / (r * ‖w‖) = (r * 1) / (r * ‖w‖) by
          ring, mul_div_mul_left _ _ hr0.ne']
    rw [hlog_eq]; dsimp only [q]; ring
  refine ⟨?_, ?_⟩
  · rw [← hbij_scale.image_eq] at hint_r_vol
    exact ((TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hscale_diff
      isOpen_ball.measurableSet hbij_scale.injOn
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖))).mp hint_r_vol).congr_fun
      hscale_integrand isOpen_ball.measurableSet
  · rw [← hbij_scale.image_eq,
      TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hscale_diff
        isOpen_ball.measurableSet hbij_scale.injOn]
    exact setIntegral_congr_fun isOpen_ball.measurableSet hscale_integrand

/-- **Radial Hardy--Stein identity on concentric discs.** For any function `f : ℂ → ℂ` holomorphic
on `Metric.ball (0 : ℂ) 1`, any `1 ≤ p`, and any radius `0 < r < 1`,
$$\mathrm{circleAverage}\ (\|f \cdot\|^p)\ 0\ r - \|f(0)\|^p =
  \frac{p^2}{2} \int_{B(0, r)} \|f(z)\|^{p-2} \|f'(z)\|^2 \log\frac{r}{\|z\|}\,\mathrm{d}A(z).$$
-/
theorem circleAverage_norm_rpow_sub_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p r : ℝ}
    (hp : 1 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - ‖f 0‖ ^ p =
      (p ^ 2 / 2) * ∫ z in ball (0 : ℂ) r,
        ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖) ∂diskAreaMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  by_cases hzero : EqOn f 0 (ball (0 : ℂ) 1)
  · have havg0 : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = 0 := by
      have hcongr : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r =
          Real.circleAverage (fun _ : ℂ ↦ (0 : ℝ)) 0 r :=
        Real.circleAverage_congr_sphere fun z hz ↦ by
          have hzm : z ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz; linarith
          simp [hzero hzm, Real.zero_rpow hp0.ne']
      rw [hcongr, Real.circleAverage_const]
    have hint0 : ∫ z in ball (0 : ℂ) r,
        ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (r / ‖z‖) ∂diskAreaMeasure = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
      have hdfz : deriv f z = 0 := by
        have hev : f =ᶠ[𝓝 z] 0 := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz1) hzero
        rw [hev.deriv_eq]; simp
      simp [hzero hz1, hdfz]
    rw [havg0, hzero (mem_ball_self zero_lt_one), Pi.zero_apply, norm_zero, Real.zero_rpow hp0.ne',
      hint0, sub_zero, mul_zero]
  · let q : ℂ → ℂ := fun w ↦ f ((r : ℂ) * w)
    let R : ℝ := r⁻¹
    have hR : 1 < R := (one_lt_inv₀ hr0).mpr hr1
    have hmaps_q : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (ball (0 : ℂ) R) (ball (0 : ℂ) 1) :=
      fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hr0).trans_eq
          (mul_inv_cancel₀ hr0.ne')
    have hq : DifferentiableOn ℂ q (ball (0 : ℂ) R) :=
      hf.comp ((differentiableOn_const _).mul differentiableOn_id) hmaps_q
    obtain ⟨hpull_int, hpull_eq⟩ := hardyStein_rescale_pullback hf hp hr0 hr1
    let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
    have hε_le1 : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by linarith)
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop
          (tendsto_const_nhds (x := (2 : ℝ))))).congr
        fun n ↦ by simp [ε]
    let u : ℕ → ℂ → ℝ := fun n y ↦ (‖q y‖ ^ 2 + (ε n) ^ 2) ^ (p / 2)
    have hq_cont_cl : ContinuousOn q (closedBall (0 : ℂ) 1) :=
      hq.continuousOn.mono (closedBall_subset_ball hR)
    have hdq_cont_cl : ContinuousOn (deriv q) (closedBall (0 : ℂ) 1) :=
      (hq.analyticOnNhd isOpen_ball).deriv.continuousOn.mono (closedBall_subset_ball hR)
    obtain ⟨M_q, hM_q⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hq_cont_cl
    obtain ⟨M_dq, hM_dq⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hdq_cont_cl
    have hq_not_zero : ¬ EqOn q 0 (ball (0 : ℂ) R) := by
      intro hq0
      have h0_ball : EqOn f 0 (ball (0 : ℂ) r) := fun z hz ↦ by
        have hw : ((r⁻¹ : ℝ) : ℂ) * z ∈ ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
          have : r⁻¹ * ‖z‖ < 1 := by
            rw [← div_eq_inv_mul, div_lt_one hr0]; exact mem_ball_zero_iff.mp hz
          exact this.trans hR
        have h1 := hq0 hw
        dsimp only [q] at h1
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne', Complex.ofReal_one,
          one_mul] at h1
        exact h1
      exact hzero (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr0)) h0_ball))
    have hzeros_null := ae_ne_zero_of_not_eqOn_ball hR hq hq_not_zero
    have hint_lim := tendsto_integral_laplacian_mul_log hr0 hr1 hp hq hpull_int hzeros_null
      hM_q hM_dq hε_pos hε_le1 hε_tend
    have hgreen_n : ∀ n : ℕ, ∫ w in ball (0 : ℂ) 1, Real.log (1 / ‖w‖) * Δ (u n) w =
        2 * π * (Real.circleAverage (u n) 0 1 - u n 0) := fun n ↦ by
      have hcd : ContDiffOn ℝ 2 (u n) (ball (0 : ℂ) R) :=
        contDiffOn_norm_sq_add_rpow isOpen_ball hq (hε_pos n).ne' (p / 2)
      simpa [smul_eq_mul] using integral_laplacian_mul_log_inv_eq hR hcd
    have hu0_lim : Tendsto (fun n ↦ u n 0) atTop (𝓝 (‖f 0‖ ^ p)) := by
      have hq0 : q 0 = f 0 := by simp [q]
      have hs0 : Tendsto (fun n ↦ ‖f 0‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖f 0‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_tend.pow 2)
      have hr0_tend := (Real.continuousAt_rpow_const (‖f 0‖ ^ 2) (p / 2)
        (Or.inr (half_pos hp0).le)).tendsto.comp hs0
      have hp_eq : (‖f 0‖ ^ 2) ^ (p / 2) = ‖f 0‖ ^ p := by
        rw [← Real.rpow_natCast ‖f 0‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      rw [hp_eq] at hr0_tend
      exact hr0_tend.congr fun n ↦ by simp [u, hq0]
    have havg_lim := tendsto_circleAverage_norm_sq_add_eps hp0 hq_cont_cl hM_q
      hε_pos hε_le1 hε_tend
    have hrhs_lim : Tendsto (fun n ↦ 2 * π * (Real.circleAverage (u n) 0 1 - u n 0)) atTop
        (𝓝 (2 * π * (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - ‖f 0‖ ^ p))) :=
      (havg_lim.sub hu0_lim).const_mul (2 * π)
    have hid_eq : ∫ w in ball (0 : ℂ) 1,
          p ^ 2 * (‖q w‖ ^ (p - 2) * ‖deriv q w‖ ^ 2 * Real.log (1 / ‖w‖)) =
        2 * π * (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - ‖f 0‖ ^ p) :=
      tendsto_nhds_unique hint_lim (hrhs_lim.congr fun n ↦ (hgreen_n n).symm)
    rw [integral_const_mul] at hid_eq
    dsimp only [q] at hid_eq
    rw [← hpull_eq] at hid_eq
    rw [diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet,
      inter_eq_left.mpr (ball_subset_ball hr1.le), integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hid_eq ⊢
    linarith

end ConcentricHardyStein

end Complex

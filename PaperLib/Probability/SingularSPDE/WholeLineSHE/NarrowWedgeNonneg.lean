module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildComparison
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Almost-Sure Nonnegativity for Narrow-Wedge SHE

This module proves Mueller's (1991) almost-sure nonnegativity theorem for the 1D narrow-wedge
($\delta_0$) multiplicative stochastic heat equation on $(0, T] \times \mathbb{R}$:
* `narrowWedgeMildShe_nonneg`: every `IsNarrowWedgeMildSheSolution` satisfies $Z_t(x) \ge 0$
  simultaneously for all $(t, x) \in (0, T] \times \mathbb{R}$, almost surely, proved by
  comparing $Z$ with mollified whole-line mild solutions $Z^{(\varepsilon)}$ starting from
  $G_\alpha(\varepsilon, \cdot)$ via uniform exponentially weighted $L^2$ bounds (`ENNReal`
  Tonelli) and dominated convergence as $\varepsilon \downarrow 0$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Deterministic Heat-Kernel and Exponential-Weight Helpers -/

section DeterministicHelpers

private lemma integrable_exp_neg_abs : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : 1 + |x| / 2 ≤ Real.exp (|x| / 2) := by linarith [Real.add_one_le_exp (|x| / 2)]
  have h2 : (1 + x ^ 2) / 4 ≤ Real.exp |x| := by
    have hsq : (1 + |x| / 2) ^ 2 ≤ Real.exp (|x| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hexp : Real.exp (|x| / 2) ^ 2 = Real.exp |x| := by
      rw [sq, ← Real.exp_add]; ring_nf
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    have hnn : 0 ≤ |x| := abs_nonneg x
    nlinarith [hsq, hexp, habs, hnn]
  rw [Real.exp_neg]
  calc (Real.exp |x|)⁻¹ ≤ ((1 + x ^ 2) / 4)⁻¹ := inv_anti₀ (by positivity) h2
    _ = 4 * (1 + x ^ 2)⁻¹ := by field_simp

private lemma measurable_ofReal_exp_neg_abs :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-|x|))) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg).measurable

private lemma measurable_ofReal_exp_neg_mul (γ : ℝ) :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(γ * t)))) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable

private lemma lineHeatKernel_continuous {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    Continuous (fun x : ℝ ↦ lineHeatKernel α ε x) := by
  have hc : Continuous (fun x : ℝ ↦
      (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * ε))) := by fun_prop
  exact hc.congr fun x ↦ (lineHeatKernel_of_pos hα hε x).symm

private lemma lintegral_lineHeatKernel_sq_mul_exp_neg_abs_le {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (y : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|) * lineHeatKernel α r (x - y) ^ 2) ≤
      ENNReal.ofReal (Real.exp (α * r / 4) / √(Real.pi * α * r)) *
        ENNReal.ofReal (Real.exp (-|y|)) := by
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (-|x|) * lineHeatKernel α r (x - y) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-|y|)) *
          ENNReal.ofReal (lineHeatKernel α r (x - y) ^ 2 * Real.exp (1 * |x - y|)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : -|x| ≤ -|y| + |x - y| := by
      have h1 : |y| - |x| ≤ |y - x| := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm] at h1
      linarith
    have hexp : Real.exp (-|x|) ≤ Real.exp (-|y|) * Real.exp (1 * |x - y|) := by
      rw [one_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr htri
    calc Real.exp (-|x|) * lineHeatKernel α r (x - y) ^ 2
        ≤ (Real.exp (-|y|) * Real.exp (1 * |x - y|)) * lineHeatKernel α r (x - y) ^ 2 :=
          mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
      _ = Real.exp (-|y|) * (lineHeatKernel α r (x - y) ^ 2 * Real.exp (1 * |x - y|)) := by ring
  calc ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|) * lineHeatKernel α r (x - y) ^ 2)
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|y|)) *
          ENNReal.ofReal (lineHeatKernel α r (x - y) ^ 2 * Real.exp (1 * |x - y|)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-|y|)) *
          ∫⁻ x : ℝ, ENNReal.ofReal (lineHeatKernel α r (x - y) ^ 2 * Real.exp (1 * |x - y|)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (-|y|)) *
          ∫⁻ u : ℝ, ENNReal.ofReal (lineHeatKernel α r u ^ 2 * Real.exp (1 * |u|)) := by
        congr 1
        exact lintegral_sub_right_eq_self
          (fun u : ℝ ↦ ENNReal.ofReal (lineHeatKernel α r u ^ 2 * Real.exp (1 * |u|))) y
    _ = ENNReal.ofReal (Real.exp (-|y|)) *
          ∫⁻ u : ℝ, ENNReal.ofReal (lineHeatKernel α r (0 - u) ^ 2 * Real.exp (1 * |u|)) := by
        congr 1; refine lintegral_congr fun u ↦ ?_
        rw [zero_sub, lineHeatKernel_neg]
    _ = ENNReal.ofReal (Real.exp (-|y|)) *
          ENNReal.ofReal (∫ u : ℝ, lineHeatKernel α r (0 - u) ^ 2 * Real.exp (1 * |u|)) := by
        congr 1
        exact (ofReal_integral_eq_lintegral_ofReal
          (integrable_lineHeatKernel_sq_mul_exp_abs hα hr 1 0)
          (.of_forall fun u ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-|y|)) *
          ENNReal.ofReal (Real.exp (α * r / 4) / √(Real.pi * α * r)) := by
        gcongr
        have h := integral_lineHeatKernel_sq_mul_exp_abs_le hα hr (by norm_num : (0 : ℝ) ≤ 1) 0
        simpa only [one_pow, one_mul, abs_zero, mul_zero, Real.exp_zero, mul_one] using h
    _ = _ := mul_comm _ _

private lemma integral_lineHeatKernel_sub_sq {α t ε : ℝ} (hα : 0 < α) (ht : 0 < t) (hε : 0 < ε) :
    (∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) =
      (2 * √(Real.pi * α * t))⁻¹ + (2 * √(Real.pi * α * (t + ε)))⁻¹ -
        2 * lineHeatKernel α (2 * t + ε) 0 := by
  have htε : 0 < t + ε := add_pos ht hε
  have h1_int : Integrable (fun x : ℝ ↦ lineHeatKernel α t x ^ 2) := by
    refine (integrable_lineHeatKernel_sq hα ht 0).congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [zero_sub, lineHeatKernel_neg]
  have h2_int : Integrable (fun x : ℝ ↦ lineHeatKernel α (t + ε) x ^ 2) := by
    refine (integrable_lineHeatKernel_sq hα htε 0).congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [zero_sub, lineHeatKernel_neg]
  have hcross_int : Integrable (fun x : ℝ ↦ lineHeatKernel α t x * lineHeatKernel α (t + ε) x) := by
    refine ((integrable_lineHeatKernel hα ht).mul_const
      ((2 * Real.pi * α * (t + ε)) ^ (-(1 / 2 : ℝ)))).mono'
      (((lineHeatKernel_continuous hα ht).mul
        (lineHeatKernel_continuous hα htε)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
      (lineHeatKernel_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (lineHeatKernel_le hα htε x) (lineHeatKernel_nonneg _ _ _)
  have hpt : ∀ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2 =
      (lineHeatKernel α t x ^ 2 + lineHeatKernel α (t + ε) x ^ 2) -
        2 * (lineHeatKernel α t x * lineHeatKernel α (t + ε) x) := fun x ↦ by ring
  simp_rw [hpt]
  have h12_int : Integrable (fun x : ℝ ↦
      lineHeatKernel α t x ^ 2 + lineHeatKernel α (t + ε) x ^ 2) := h1_int.add h2_int
  have h2c_int : Integrable (fun x : ℝ ↦
      2 * (lineHeatKernel α t x * lineHeatKernel α (t + ε) x)) := hcross_int.const_mul 2
  rw [integral_sub h12_int h2c_int, integral_add h1_int h2_int, MeasureTheory.integral_const_mul]
  have hi1 : ∫ x : ℝ, lineHeatKernel α t x ^ 2 = (2 * √(Real.pi * α * t))⁻¹ := by
    have h := integral_lineHeatKernel_sq hα ht 0
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h
    rw [zero_sub, lineHeatKernel_neg]
  have hi2 : ∫ x : ℝ, lineHeatKernel α (t + ε) x ^ 2 = (2 * √(Real.pi * α * (t + ε)))⁻¹ := by
    have h := integral_lineHeatKernel_sq hα htε 0
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h
    rw [zero_sub, lineHeatKernel_neg]
  have hi3 : ∫ x : ℝ, lineHeatKernel α t x * lineHeatKernel α (t + ε) x =
      lineHeatKernel α (2 * t + ε) 0 := by
    have h := lineHeatKernel_convolution hα ht htε 0
    rw [show t + (t + ε) = 2 * t + ε by ring] at h
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans h
    rw [zero_sub, lineHeatKernel_neg]
  rw [hi1, hi2, hi3]

private lemma integrableOn_heatKernel_diff_sq {α T ε : ℝ} (hα : 0 < α) (hT : 0 < T) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦
      ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) (Ioo (0 : ℝ) T) := by
  refine ((integrableOn_inv_sqrt hT.le).const_mul (√(Real.pi * α))⁻¹).mono' ?_ ?_
  · let g : ℝ → ℝ := fun t ↦
      (2 * √(Real.pi * α * t))⁻¹ + (2 * √(Real.pi * α * (t + ε)))⁻¹ -
        2 * ((2 * Real.pi * α * (2 * t + ε)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(0 ^ 2) / (2 * α * (2 * t + ε))))
    refine (by fun_prop : Measurable g).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [integral_lineHeatKernel_sub_sq hα ht.1 hε]
    dsimp only [g]; rw [lineHeatKernel_of_pos hα (by linarith [ht.1, hε])]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_lineHeatKernel_sub_sq hα ht0 hε]
    have hle1 : (2 * √(Real.pi * α * (t + ε)))⁻¹ ≤ (2 * √(Real.pi * α * t))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by nlinarith [mul_pos Real.pi_pos hα, hε])) (by norm_num))
    have hG_nn : 0 ≤ lineHeatKernel α (2 * t + ε) 0 := lineHeatKernel_nonneg _ _ _
    have hsum : (2 * √(Real.pi * α * t))⁻¹ + (2 * √(Real.pi * α * t))⁻¹ =
        (√(Real.pi * α))⁻¹ * (√t)⁻¹ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
      have hpa : √(Real.pi * α) ≠ 0 := by positivity
      have htne : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp [hpa, htne]; ring
    linarith

private lemma tendsto_integral_heatKernel_diff_sq {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ ∫ t in Ioo (0 : ℝ) T,
      ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ((n : ℝ) + 1)⁻¹) x) ^ 2)
      atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  let f : ℕ → ℝ → ℝ := fun n t ↦
    ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε n) x) ^ 2
  let bound : ℝ → ℝ := fun t ↦ (√(Real.pi * α))⁻¹ * (√t)⁻¹
  have hbound_int : IntegrableOn bound (Ioo (0 : ℝ) T) :=
    (integrableOn_inv_sqrt hT.le).const_mul _
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioo (0 : ℝ) T)) := fun n ↦
    (integrableOn_heatKernel_diff_sq hα hT (hε_pos n)).aestronglyMeasurable
  have hf_bd : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), ‖f n t‖ ≤ bound t := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_lineHeatKernel_sub_sq hα ht0 (hε_pos n)]
    have hle1 : (2 * √(Real.pi * α * (t + ε n)))⁻¹ ≤ (2 * √(Real.pi * α * t))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by nlinarith [mul_pos Real.pi_pos hα, hε_pos n])) (by norm_num))
    have hG_nn : 0 ≤ lineHeatKernel α (2 * t + ε n) 0 := lineHeatKernel_nonneg _ _ _
    have hsum : (2 * √(Real.pi * α * t))⁻¹ + (2 * √(Real.pi * α * t))⁻¹ = bound t := by
      dsimp only [bound]
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
      have hpa : √(Real.pi * α) ≠ 0 := by positivity
      have ht_ne : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp [hpa, ht_ne]; ring
    linarith
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), Tendsto (fun n ↦ f n t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have hε0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim1 : Tendsto (fun n ↦ (2 * √(Real.pi * α * (t + ε n)))⁻¹) atTop
        (𝓝 ((2 * √(Real.pi * α * t))⁻¹)) := by
      have hc : ContinuousAt (fun e : ℝ ↦ (2 * √(Real.pi * α * (t + e)))⁻¹) 0 := by
        have hpos : 0 < 2 * √(Real.pi * α * (t + 0)) := by rw [add_zero]; positivity
        refine ContinuousAt.inv₀ ?_ hpos.ne'
        exact continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
      simpa only [Function.comp_def, add_zero] using hc.tendsto.comp hε0
    have hlim2 : Tendsto (fun n ↦ 2 * lineHeatKernel α (2 * t + ε n) 0) atTop
        (𝓝 (2 * (2 * √(Real.pi * α * t))⁻¹)) := by
      have heq_fn : ∀ n, lineHeatKernel α (2 * t + ε n) 0 =
          (2 * Real.pi * α * (2 * t + ε n)) ^ (-(1 / 2 : ℝ)) := fun n ↦ by
        rw [lineHeatKernel_of_pos hα (by linarith [ht0, hε_pos n])]
        simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
      simp_rw [heq_fn]
      have hc : ContinuousAt (fun e : ℝ ↦
          (2 * Real.pi * α * (2 * t + e)) ^ (-(1 / 2 : ℝ))) 0 := by
        refine ContinuousAt.rpow_const ?_ (Or.inl ?_)
        · exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
        · rw [add_zero]; positivity
      have hbase : (2 * Real.pi * α * (2 * t + 0)) ^ (-(1 / 2 : ℝ)) =
          (2 * √(Real.pi * α * t))⁻¹ := by
        have hsq : 2 * Real.pi * α * (2 * t) = (2 * √(Real.pi * α * t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [add_zero, hsq, Real.rpow_neg (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        norm_num
      have h0 : Tendsto (fun n ↦ (2 * Real.pi * α * (2 * t + ε n)) ^ (-(1 / 2 : ℝ))) atTop
          (𝓝 ((2 * √(Real.pi * α * t))⁻¹)) := hbase ▸ hc.tendsto.comp hε0
      exact h0.const_mul 2
    have htot := ((tendsto_const_nhds (x := (2 * √(Real.pi * α * t))⁻¹)).add hlim1).sub hlim2
    have hzero : (2 * √(Real.pi * α * t))⁻¹ + (2 * √(Real.pi * α * t))⁻¹ -
        2 * (2 * √(Real.pi * α * t))⁻¹ = 0 := by ring
    rw [hzero] at htot
    exact htot.congr fun n ↦ (integral_lineHeatKernel_sub_sq hα ht0 (hε_pos n)).symm
  have hmain := tendsto_integral_of_dominated_convergence bound hf_meas hbound_int hf_bd hlim
  simpa only [integral_zero] using hmain

private lemma lintegral_time_kernel_shift_le {T γ c : ℝ} (hT : 0 < T) (hγ : 0 ≤ γ)
    (hγ_bd : ∫ r in Ioo (0 : ℝ) T, Real.exp (-(γ * (T - r))) * (√(T - r))⁻¹ ≤ c)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) :
    ∫⁻ t in Ioo s T, ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) ≤
      ENNReal.ofReal c := by
  let φ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-(γ * u)) * (√u)⁻¹)
  have hshift : ∫⁻ t in Ioo s T, φ (t - s) = ∫⁻ u in Ioo (0 : ℝ) (T - s), φ u := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have h1 : (Ioo s T).indicator (fun t ↦ φ (t - s)) =
        fun t ↦ (Ioo (0 : ℝ) (T - s)).indicator φ (t - s) := by
      ext t
      by_cases ht : t ∈ Ioo s T
      · have hu : t - s ∈ Ioo (0 : ℝ) (T - s) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [indicator_of_mem ht, indicator_of_mem hu]
      · have hu : t - s ∉ Ioo (0 : ℝ) (T - s) := fun h ↦
          ht ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem ht, indicator_of_notMem hu]
    rw [h1]
    exact lintegral_sub_right_eq_self ((Ioo (0 : ℝ) (T - s)).indicator φ) s
  have hmono : ∫⁻ u in Ioo (0 : ℝ) (T - s), φ u ≤ ∫⁻ u in Ioo (0 : ℝ) T, φ u :=
    lintegral_mono_set (Ioo_subset_Ioo_right (by linarith [hs.1]))
  have hrefl : ∫⁻ u in Ioo (0 : ℝ) T, φ u = ∫⁻ r in Ioo (0 : ℝ) T, φ (T - r) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have h1 : (Ioo (0 : ℝ) T).indicator (fun r ↦ φ (T - r)) =
        fun r ↦ (Ioo (0 : ℝ) T).indicator φ (T - r) := by
      ext r
      by_cases hr : r ∈ Ioo (0 : ℝ) T
      · have hu : T - r ∈ Ioo (0 : ℝ) T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
        rw [indicator_of_mem hr, indicator_of_mem hu]
      · have hu : T - r ∉ Ioo (0 : ℝ) T := fun h ↦ hr ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [indicator_of_notMem hr, indicator_of_notMem hu]
    rw [h1]
    exact (lintegral_sub_left_eq_self ((Ioo (0 : ℝ) T).indicator φ) T).symm
  have hint : IntegrableOn (fun r : ℝ ↦ Real.exp (-(γ * (T - r))) * (√(T - r))⁻¹)
      (Ioo (0 : ℝ) T) := by
    refine (integrableOn_inv_sqrt_sub hT.le).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hnn : 0 ≤ Real.exp (-(γ * (T - r))) * (√(T - r))⁻¹ := by positivity
    rw [Real.norm_of_nonneg hnn]
    have he1 : Real.exp (-(γ * (T - r))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hγ, hr.2])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 (by positivity : 0 ≤ (√(T - r))⁻¹)
  calc ∫⁻ t in Ioo s T, φ (t - s)
      ≤ ∫⁻ r in Ioo (0 : ℝ) T, φ (T - r) := hshift.le.trans (hmono.trans_eq hrefl)
    _ = ENNReal.ofReal (∫ r in Ioo (0 : ℝ) T, Real.exp (-(γ * (T - r))) * (√(T - r))⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hγ_bd

end DeterministicHelpers

/-! ### 2. Modular Steps for Weighted $L^2$ Comparison -/

section WeightedL2Steps

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private noncomputable def clampIoc (T : ℝ) (hT : 0 < T) (t : ℝ) : Ioc (0 : ℝ) T :=
  if ht : t ∈ Ioc (0 : ℝ) T then ⟨t, ht⟩ else ⟨T, hT, le_rfl⟩

private lemma measurable_clampIoc {T : ℝ} (hT : 0 < T) : Measurable (clampIoc T hT) := by
  have heq : (fun t : ℝ ↦ (clampIoc T hT t).val) = fun t ↦ if t ∈ Ioc (0 : ℝ) T then t else T := by
    ext t; by_cases ht : t ∈ Ioc (0 : ℝ) T <;> simp [clampIoc, ht]
  have hm : Measurable (fun t : ℝ ↦ (clampIoc T hT t).val) := by
    rw [heq]; exact Measurable.ite measurableSet_Ioc measurable_id measurable_const
  exact hm.subtype_mk

private noncomputable def clampIcc (T : ℝ) (hT : 0 < T) (t : ℝ) : Icc (0 : ℝ) T :=
  if ht : t ∈ Icc (0 : ℝ) T then ⟨t, ht⟩ else ⟨T, hT.le, le_rfl⟩

private lemma measurable_clampIcc {T : ℝ} (hT : 0 < T) : Measurable (clampIcc T hT) := by
  have heq : (fun t : ℝ ↦ (clampIcc T hT t).val) = fun t ↦ if t ∈ Icc (0 : ℝ) T then t else T := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [clampIcc, ht]
  have hm : Measurable (fun t : ℝ ↦ (clampIcc T hT t).val) := by
    rw [heq]; exact Measurable.ite measurableSet_Icc measurable_id measurable_const
  exact hm.subtype_mk

private lemma clampIoc_of_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    clampIoc T hT t = ⟨t, ht⟩ := by dsimp only [clampIoc]; rw [dite_eq_left ht]

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    clampIcc T hT t = ⟨t, ht⟩ := by dsimp only [clampIcc]; rw [dite_eq_left ht]

/-- Step 1: Finiteness of the exponentially weighted $L^2$ difference energy $M_\varepsilon$. -/
private lemma diff_energy_lt_top {μ : Measure Ω} {T α γ Mnw Bε : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hγ : 0 ≤ γ) (hMnw : 0 ≤ Mnw) (hBε : 0 ≤ Bε)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {Zε : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_m : Measurable Z)
    (hZ_bd : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) 2 μ ∧ ∫ om, (Z om t x) ^ 2 ∂μ ≤ Mnw * lineHeatKernel α t.val x ^ 2)
    (hZε_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun om ↦ Zε om t x) 2 μ)
    (hZε_bd : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∫ om, (Zε om t x) ^ 2 ∂μ ≤ Bε) :
    (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) *
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
        ∫⁻ om, ENNReal.ofReal ((Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x) ^ 2) ∂μ) <
      ⊤ := by
  let fε : ℝ → ℝ → ℝ≥0∞ := fun t x ↦
    ∫⁻ om, ENNReal.ofReal ((Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x) ^ 2) ∂μ
  have hfε_bd : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ,
      fε t x ≤ ENNReal.ofReal (2 * Mnw * lineHeatKernel α t x ^ 2) +
        ENNReal.ofReal (2 * Bε) := fun t ht x ↦ by
    have htIoc : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    have hm1 : Measurable (fun om ↦ ENNReal.ofReal (2 * (Z om (clampIoc T hT t) x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((continuous_eval_const x).comp
          (continuous_eval_const (clampIoc T hT t))).measurable.comp hZ_m |>.pow_const 2))
    have h1 : fε t x ≤ (∫⁻ om, ENNReal.ofReal (2 * (Z om (clampIoc T hT t) x) ^ 2) ∂μ) +
        (∫⁻ om, ENNReal.ofReal (2 * (Zε om (clampIcc T hT t) x) ^ 2) ∂μ) := by
      calc fε t x ≤ ∫⁻ om, (ENNReal.ofReal (2 * (Z om (clampIoc T hT t) x) ^ 2) +
            ENNReal.ofReal (2 * (Zε om (clampIcc T hT t) x) ^ 2)) ∂μ :=
          lintegral_mono fun om ↦ by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by
              nlinarith [sq_nonneg (Z om (clampIoc T hT t) x + Zε om (clampIcc T hT t) x)])
        _ = _ := lintegral_add_left hm1 _
    have hi1 : ∫⁻ om, ENNReal.ofReal (2 * (Z om (clampIoc T hT t) x) ^ 2) ∂μ ≤
        ENNReal.ofReal (2 * Mnw * lineHeatKernel α t x ^ 2) := by
      rw [clampIoc_of_mem hT htIoc,
        ← ofReal_integral_eq_lintegral_ofReal ((hZ_bd ⟨t, htIoc⟩ x).1.integrable_sq.const_mul 2)
          (.of_forall fun _ ↦ by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [mul_le_mul_of_nonneg_left (hZ_bd ⟨t, htIoc⟩ x).2 (by norm_num : (0 : ℝ) ≤ 2)])
    have hi2 : ∫⁻ om, ENNReal.ofReal (2 * (Zε om (clampIcc T hT t) x) ^ 2) ∂μ ≤
        ENNReal.ofReal (2 * Bε) := by
      rw [clampIcc_of_mem hT htIcc,
        ← ofReal_integral_eq_lintegral_ofReal ((hZε_lp ⟨t, htIcc⟩ x).integrable_sq.const_mul 2)
          (.of_forall fun _ ↦ by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (by linarith [hZε_bd ⟨t, htIcc⟩ x])
    exact h1.trans (add_le_add hi1 hi2)
  have hx_bd : ∀ t ∈ Ioo (0 : ℝ) T,
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * fε t x ≤
        ENNReal.ofReal (2 * Mnw * (2 * √(Real.pi * α * t))⁻¹) +
          ENNReal.ofReal (2 * Bε * ∫ x : ℝ, Real.exp (-|x|)) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hm_left : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-|x|)) *
        ENNReal.ofReal (2 * Mnw * lineHeatKernel α t x ^ 2)) :=
      measurable_ofReal_exp_neg_abs.mul (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((lineHeatKernel_continuous hα ht0).measurable.pow_const 2)))
    calc ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * fε t x
        ≤ ∫⁻ x : ℝ, (ENNReal.ofReal (Real.exp (-|x|)) *
            ENNReal.ofReal (2 * Mnw * lineHeatKernel α t x ^ 2) +
            ENNReal.ofReal (Real.exp (-|x|)) * ENNReal.ofReal (2 * Bε)) :=
          lintegral_mono fun x ↦ by
            rw [← mul_add]; gcongr; exact hfε_bd t ht x
      _ = (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
            ENNReal.ofReal (2 * Mnw * lineHeatKernel α t x ^ 2)) +
          (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * ENNReal.ofReal (2 * Bε)) :=
          lintegral_add_left hm_left _
      _ ≤ ENNReal.ofReal (2 * Mnw * (2 * √(Real.pi * α * t))⁻¹) +
          ENNReal.ofReal (2 * Bε * ∫ x : ℝ, Real.exp (-|x|)) := by
          refine add_le_add ?_ ?_
          · calc ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
                  ENNReal.ofReal (2 * Mnw * lineHeatKernel α t x ^ 2)
                ≤ ∫⁻ x : ℝ, ENNReal.ofReal (2 * Mnw * lineHeatKernel α t x ^ 2) :=
                  lintegral_mono fun x ↦ mul_le_of_le_one_left zero_le
                    (ENNReal.ofReal_le_one.mpr
                      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])))
              _ = ENNReal.ofReal (∫ x : ℝ, 2 * Mnw * lineHeatKernel α t x ^ 2) := by
                  have hsq : Integrable (fun x : ℝ ↦ lineHeatKernel α t x ^ 2) :=
                    (integrable_lineHeatKernel_sq hα ht0 0).congr (.of_forall fun x ↦ by
                      dsimp only; rw [zero_sub, lineHeatKernel_neg])
                  exact (ofReal_integral_eq_lintegral_ofReal (hsq.const_mul _)
                    (.of_forall fun _ ↦ by positivity)).symm
              _ = ENNReal.ofReal (2 * Mnw * (2 * √(Real.pi * α * t))⁻¹) := by
                  rw [MeasureTheory.integral_const_mul]
                  have hi : ∫ x : ℝ, lineHeatKernel α t x ^ 2 = (2 * √(Real.pi * α * t))⁻¹ := by
                    have h := integral_lineHeatKernel_sq hα ht0 0
                    exact (integral_congr_ae (.of_forall fun x ↦ by
                      rw [zero_sub, lineHeatKernel_neg])).trans h
                  rw [hi]
          · rw [lintegral_mul_const _ measurable_ofReal_exp_neg_abs,
              ← ofReal_integral_eq_lintegral_ofReal integrable_exp_neg_abs
                (.of_forall fun _ ↦ (Real.exp_pos _).le),
              ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ (Real.exp_pos _).le), mul_comm]
  have htot_int : IntegrableOn (fun t : ℝ ↦
      2 * Mnw * (2 * √(Real.pi * α * t))⁻¹ + 2 * Bε * ∫ x : ℝ, Real.exp (-|x|))
      (Ioo (0 : ℝ) T) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ 2 * Mnw * (2 * √(Real.pi * α * t))⁻¹) (Ioo 0 T) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_inv_sqrt hT.le).const_mul (Mnw / √(Real.pi * α))) (fun t ht ↦ ?_)
        measurableSet_Ioo
      have ht0 : 0 < t := ht.1
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
      have hpa : √(Real.pi * α) ≠ 0 := by positivity
      have htne : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp [hpa, htne]
    exact h1.add (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
  have hM_le_int : (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * fε t x) ≤
      ENNReal.ofReal (∫ t in Ioo (0 : ℝ) T,
        (2 * Mnw * (2 * √(Real.pi * α * t))⁻¹ + 2 * Bε * ∫ x : ℝ, Real.exp (-|x|))) := by
    calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) T,
          (ENNReal.ofReal (2 * Mnw * (2 * √(Real.pi * α * t))⁻¹) +
            ENNReal.ofReal (2 * Bε * ∫ x : ℝ, Real.exp (-|x|))) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
          have he1 : ENNReal.ofReal (Real.exp (-(γ * t))) ≤ 1 :=
            ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hγ, ht.1]))
          exact (mul_le_of_le_one_left zero_le he1).trans (hx_bd t ht)
      _ = ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal
            (2 * Mnw * (2 * √(Real.pi * α * t))⁻¹ + 2 * Bε * ∫ x : ℝ, Real.exp (-|x|)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have ht0 : 0 < t := ht.1
          rw [ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))]
      _ = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) T,
            (2 * Mnw * (2 * √(Real.pi * α * t))⁻¹ + 2 * Bε * ∫ x : ℝ, Real.exp (-|x|))) :=
          (ofReal_integral_eq_lintegral_ofReal htot_int (.of_forall fun t ↦
            add_nonneg (by positivity) (mul_nonneg (by positivity)
              (integral_nonneg fun _ ↦ (Real.exp_pos _).le)))).symm
  exact hM_le_int.trans_lt ENNReal.ofReal_lt_top

/-- Step 2: Pointwise mild Itô–Walsh $L^2$ inequality for the difference $Z - Z^{(\varepsilon)}$. -/
private lemma diff_pointwise_l2_ineq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam ε : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hε : 0 < ε)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {Zε : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZε : IsWholeLineMildSheSolution μ ℱ T J α lam
      ⟨fun x ↦ lineHeatKernel α ε x, lineHeatKernel_continuous hα hε⟩ Zε)
    (hdiff_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦
      ENNReal.ofReal ((Z p.2 (clampIoc T hT p.1.1) p.1.2 -
        Zε p.2 (clampIcc T hT p.1.1) p.1.2) ^ 2)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (x : ℝ) :
    (∫⁻ om, ENNReal.ofReal ((Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x) ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
        ENNReal.ofReal (2 * lam ^ 2) *
          ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
            ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) *
              ∫⁻ om, ENNReal.ofReal
                ((Z om (clampIoc T hT s) y - Zε om (clampIcc T hT s) y) ^ 2) ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let fε : ℝ → ℝ → ℝ≥0∞ := fun s y ↦
    ∫⁻ om, ENNReal.ofReal ((Z om (clampIoc T hT s) y - Zε om (clampIcc T hT s) y) ^ 2) ∂μ
  have htIoc : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
  have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨hp1, heq1⟩ := hZ.mild_eq ⟨t, htIoc⟩ x
  obtain ⟨hp2, heq2⟩ := hZε.mild_eq ⟨t, htIcc⟩ ht.1 x
  let H₁ := lineNarrowWedgeMildIntegrand α lam Z ⟨t, htIoc⟩ x
  let H₂ := lineSheMildIntegrand α lam Zε ⟨t, htIcc⟩ x
  have hp_sub : IsLinePredictableWalshIntegrand μ ℱ T (H₁ - H₂) := hp1.sub hp2
  have hprop : lineHeatPropagator α t (lineHeatKernel α ε) x = lineHeatKernel α (t + ε) x :=
    lineHeatPropagator_lineHeatKernel hα ht.1 hε x
  have hdiff_ae : (fun om ↦ Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x) =ᵐ[μ]
      fun om ↦ (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) + J (H₁ - H₂) om := by
    filter_upwards [heq1, heq2, hJ.map_sub hp1 hp2] with om h1 h2 hsub
    rw [clampIoc_of_mem hT htIoc, clampIcc_of_mem hT htIcc, h1, h2]
    change lineHeatKernel α t x + J H₁ om -
      (lineHeatPropagator α t (lineHeatKernel α ε) x + J H₂ om) = _
    rw [hprop, hsub, Pi.sub_apply]; ring
  have hsq_ae : (fun om ↦ (Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x) ^ 2) ≤ᵐ[μ]
      fun om ↦ 2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2 +
        2 * (J (H₁ - H₂) om) ^ 2 := by
    filter_upwards [hdiff_ae] with om hom
    rw [hom]
    nlinarith [sq_nonneg ((lineHeatKernel α t x - lineHeatKernel α (t + ε) x) - J (H₁ - H₂) om)]
  have hiso := hJ.isometry (H₁ - H₂) hp_sub
  have hlint_J : ∫⁻ om, ENNReal.ofReal ((J (H₁ - H₂) om) ^ 2) ∂μ =
      ∫⁻ zom, ENNReal.ofReal (((H₁ - H₂) zom.1 zom.2) ^ 2)
        ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hiso.1.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    have h2 := ofReal_integral_eq_lintegral_ofReal hp_sub.1.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    change ∫⁻ om, ENNReal.ofReal ((J (H₁ - H₂) om) ^ 2) ∂μ = _
    rw [← h1, hiso.2.2]
    exact h2
  have hsub_pt : ∀ (s y : ℝ) (om : Ω),
      ENNReal.ofReal (((H₁ - H₂) (s, y) om) ^ 2) =
        (Ioo (0 : ℝ) t).indicator
          (fun s ↦ ENNReal.ofReal (lam ^ 2 * lineHeatKernel α (t - s) (x - y) ^ 2) *
            ENNReal.ofReal ((Z om (clampIoc T hT s) y - Zε om (clampIcc T hT s) y) ^ 2)) s := by
    intro s y om
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · rw [indicator_of_mem hs, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : 0 < s ∧ s < t := hs
      have h2 : 0 < s ∧ s ≤ t := ⟨hs.1, hs.2.le⟩
      have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2.le⟩
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      simp only [Pi.sub_apply, H₁, H₂, lineNarrowWedgeMildIntegrand_def,
        lineSheMildIntegrand_def, dite_eq_left h1, dite_eq_left h2]
      rw [clampIoc_of_mem hT hsIoc, clampIcc_of_mem hT hsIcc]; ring
    · rw [indicator_of_notMem hs]
      have hzero : (H₁ - H₂) (s, y) om = 0 := by
        simp only [Pi.sub_apply, H₁, H₂, lineNarrowWedgeMildIntegrand_def,
          lineSheMildIntegrand_def]
        by_cases hlt : 0 < s ∧ s < t
        · exact (hs hlt).elim
        · rw [dite_eq_right hlt]
          by_cases hle : 0 < s ∧ s ≤ t
          · have heq : s = t := le_antisymm hle.2 (le_of_not_gt fun h ↦ hlt ⟨hle.1, h⟩)
            rw [dite_eq_left hle]
            have hK0 : lineHeatKernel α (t - s) (x - y) = 0 := by
              rw [heq, sub_self, lineHeatKernel_def]; simp
            rw [hK0]; ring
          · rw [dite_eq_right hle, sub_self]
      rw [hzero, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero]
  have hprod_eq : ∫⁻ zom, ENNReal.ofReal (((H₁ - H₂) zom.1 zom.2) ^ 2)
        ∂(posHalfLineSpaceTimeMeasure.prod μ) =
      ENNReal.ofReal (lam ^ 2) * ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
        ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y := by
    let body : (ℝ × ℝ) × Ω → ℝ≥0∞ := fun p ↦
      (Ioo (0 : ℝ) t).indicator
        (fun s ↦ ENNReal.ofReal (lam ^ 2 * lineHeatKernel α (t - s) (x - p.1.2) ^ 2) *
          ENNReal.ofReal ((Z p.2 (clampIoc T hT s) p.1.2 -
            Zε p.2 (clampIcc T hT s) p.1.2) ^ 2)) p.1.1
    have hker_m : Measurable body := by
      have hs_set : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioo (0 : ℝ) t} :=
        measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst)
      have hK : Measurable (fun p : (ℝ × ℝ) × Ω ↦
          lineHeatKernel α (t - p.1.1) (x - p.1.2)) :=
        (measurable_lineHeatKernel α).comp
          ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
            (measurable_const.sub (measurable_snd.comp measurable_fst)))
      have hraw : Measurable (fun p : (ℝ × ℝ) × Ω ↦
          ENNReal.ofReal (lam ^ 2 * lineHeatKernel α (t - p.1.1) (x - p.1.2) ^ 2) *
            ENNReal.ofReal ((Z p.2 (clampIoc T hT p.1.1) p.1.2 -
              Zε p.2 (clampIcc T hT p.1.1) p.1.2) ^ 2)) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (hK.pow_const 2))).mul hdiff_m
      have heq_body : body = fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ∈ Ioo (0 : ℝ) t then
            ENNReal.ofReal (lam ^ 2 * lineHeatKernel α (t - p.1.1) (x - p.1.2) ^ 2) *
              ENNReal.ofReal ((Z p.2 (clampIoc T hT p.1.1) p.1.2 -
                Zε p.2 (clampIcc T hT p.1.1) p.1.2) ^ 2) else 0 := by
        ext p; dsimp only [body]
        by_cases h : p.1.1 ∈ Ioo (0 : ℝ) t <;> simp [h]
      rw [heq_body]
      exact Measurable.ite hs_set hraw measurable_const
    have hcongr_prod : (fun zom : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal (((H₁ - H₂) zom.1 zom.2) ^ 2)) =
        body := by ext ⟨⟨s, y⟩, om⟩; exact hsub_pt s y om
    rw [hcongr_prod, lintegral_prod _ hker_m.aemeasurable, posHalfLineSpaceTimeMeasure_def]
    rw [lintegral_prod _ hker_m.lintegral_prod_right'.aemeasurable]
    have heq_s : ∀ s : ℝ, (∫⁻ y : ℝ, ∫⁻ om, body ((s, y), om) ∂μ) =
        (Ioo (0 : ℝ) t).indicator (fun s ↦ ENNReal.ofReal (lam ^ 2) *
          ∫⁻ y : ℝ, ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) s := by
      intro s
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · rw [indicator_of_mem hs]
        have h1 : ∀ y : ℝ, (∫⁻ om, body ((s, y), om) ∂μ) =
            ENNReal.ofReal (lam ^ 2) *
              (ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) := fun y ↦ by
          dsimp only [body]
          simp_rw [indicator_of_mem hs]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ENNReal.ofReal_mul (sq_nonneg lam), mul_assoc]
        simp_rw [h1]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      · rw [indicator_of_notMem hs]
        have h0 : ∀ y om, body ((s, y), om) = 0 := fun y om ↦ indicator_of_notMem hs _
        simp [h0]
    simp_rw [heq_s]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc fε t x
      ≤ ∫⁻ om, (ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
          ENNReal.ofReal 2 * ENNReal.ofReal ((J (H₁ - H₂) om) ^ 2)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsq_ae] with om hom
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hom
    _ = ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
          ENNReal.ofReal 2 * ∫⁻ om, ENNReal.ofReal ((J (H₁ - H₂) om) ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
          ENNReal.ofReal (2 * lam ^ 2) * ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
            ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y := by
        rw [hlint_J, hprod_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Step 3: Integrate the pointwise inequality over $x \in \mathbb{R}$ with weight $e^{-|x|}$
and apply Tonelli's theorem to pull out the spatial kernel bound. -/
private lemma spatial_weight_step {T α lam ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {fε : ℝ → ℝ → ℝ≥0∞} (hfε_m : Measurable (Function.uncurry fε))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hfε_ineq : ∀ x : ℝ,
      fε t x ≤ ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
        ENNReal.ofReal (2 * lam ^ 2) *
          ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
            ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * fε t x) ≤
      ENNReal.ofReal (2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
        ENNReal.ofReal (2 * lam ^ 2 * (Real.exp (α * T / 4) / √(Real.pi * α))) *
          ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) *
            ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-|y|)) * fε s y := by
  let Ksp : ℝ := Real.exp (α * T / 4) / √(Real.pi * α)
  have hKsp_nn : 0 ≤ Ksp := by positivity
  have hm_first : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-|x|)) *
        ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2)) :=
    measurable_ofReal_exp_neg_abs.mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((lineHeatKernel_continuous hα ht.1).sub
          (lineHeatKernel_continuous hα (add_pos ht.1 hε))).measurable.pow_const 2)))
  have h1 : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * fε t x) ≤
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
        ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2)) +
      ENNReal.ofReal (2 * lam ^ 2) *
        (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
          ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
            ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) := by
    calc ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * fε t x
        ≤ ∫⁻ x : ℝ, (ENNReal.ofReal (Real.exp (-|x|)) *
            ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
            ENNReal.ofReal (2 * lam ^ 2) * (ENNReal.ofReal (Real.exp (-|x|)) *
              ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
                ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y)) :=
          lintegral_mono fun x ↦ by
            have hle : ENNReal.ofReal (Real.exp (-|x|)) * fε t x ≤
                ENNReal.ofReal (Real.exp (-|x|)) *
                  (ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
                    ENNReal.ofReal (2 * lam ^ 2) *
                      ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
                        ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) := by
              gcongr; exact hfε_ineq x
            rw [mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (-|x|)))
              (ENNReal.ofReal (2 * lam ^ 2)), mul_assoc] at hle
            exact hle
      _ = _ := by
          rw [lintegral_add_left hm_first, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hfirst : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
        ENNReal.ofReal (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2)) ≤
      ENNReal.ofReal (2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) := by
    have hint_x : Integrable (fun x : ℝ ↦
        (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) := by
      have h1i : Integrable (fun x : ℝ ↦ lineHeatKernel α t x ^ 2) :=
        (integrable_lineHeatKernel_sq hα ht.1 0).congr (.of_forall fun x ↦ by
          dsimp only; rw [zero_sub, lineHeatKernel_neg])
      have h2i : Integrable (fun x : ℝ ↦ lineHeatKernel α (t + ε) x ^ 2) :=
        (integrable_lineHeatKernel_sq hα (add_pos ht.1 hε) 0).congr (.of_forall fun x ↦ by
          dsimp only; rw [zero_sub, lineHeatKernel_neg])
      refine ((h1i.add h2i).const_mul 2).mono'
        ((((lineHeatKernel_continuous hα ht.1).sub
          (lineHeatKernel_continuous hα (add_pos ht.1 hε))).pow 2).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (lineHeatKernel α t x + lineHeatKernel α (t + ε) x)]
    calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal
            (2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) :=
          lintegral_mono fun x ↦ mul_le_of_le_one_left zero_le
            (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])))
      _ = ENNReal.ofReal (∫ x : ℝ,
            2 * (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal (hint_x.const_mul 2)
            (.of_forall fun _ ↦ by positivity)).symm
      _ = _ := by rw [MeasureTheory.integral_const_mul]
  let Gkern : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x s y ↦
    ENNReal.ofReal (Real.exp (-|x|) * lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y
  have hGkern_m : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ Gkern p.1 p.2.1 p.2.2) := by
    have hK : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ lineHeatKernel α (t - p.2.1) (p.1 - p.2.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    exact (ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.comp continuous_abs.neg).measurable.comp measurable_fst).mul
        (hK.pow_const 2))).mul (hfε_m.comp measurable_snd)
  have hswap : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
        ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
          ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) =
      ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
        (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|) * lineHeatKernel α (t - s) (x - y) ^ 2)) *
          fε s y := by
    have hstep1 : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
        (∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
          ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) =
        ∫⁻ sy : ℝ × ℝ, Gkern x sy.1 sy.2 ∂((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
      intro x
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hm_sy : Measurable (fun sy : ℝ × ℝ ↦ Gkern x sy.1 sy.2) :=
        hGkern_m.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm_sy.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      dsimp only [Gkern]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hstep1]
    rw [lintegral_lintegral_swap hGkern_m.aemeasurable]
    rw [lintegral_prod _ hGkern_m.lintegral_prod_left'.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ lintegral_congr fun y ↦ ?_
    have hkm : Measurable (fun x : ℝ ↦
        ENNReal.ofReal (Real.exp (-|x|) * lineHeatKernel α (t - s) (x - y) ^ 2)) := by
      have hK : Measurable (fun x : ℝ ↦ lineHeatKernel α (t - s) (x - y)) :=
        (measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_id.sub measurable_const))
      exact ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.comp continuous_abs.neg).measurable.mul (hK.pow_const 2))
    dsimp only [Gkern]
    exact lintegral_mul_const _ hkm
  have hsecond : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
        ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ y : ℝ,
          ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2) * fε s y) ≤
      ENNReal.ofReal Ksp * ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) *
        ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-|y|)) * fε s y := by
    rw [hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hts_le : t - s ≤ T := by linarith [hs.1, ht.2]
    have hker_le : Real.exp (α * (t - s) / 4) / √(Real.pi * α * (t - s)) ≤
        Ksp * (√(t - s))⁻¹ := by
      dsimp only [Ksp]
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
      have h1 : Real.exp (α * (t - s) / 4) ≤ Real.exp (α * T / 4) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpa : √(Real.pi * α) ≠ 0 := by positivity
      have hsr : √(t - s) ≠ 0 := (Real.sqrt_pos.mpr hts).ne'
      calc Real.exp (α * (t - s) / 4) / (√(Real.pi * α) * √(t - s))
          ≤ Real.exp (α * T / 4) / (√(Real.pi * α) * √(t - s)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = Real.exp (α * T / 4) / √(Real.pi * α) * (√(t - s))⁻¹ := by
            field_simp [hpa, hsr]
    calc ∫⁻ y : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal
          (Real.exp (-|x|) * lineHeatKernel α (t - s) (x - y) ^ 2)) * fε s y
        ≤ ∫⁻ y : ℝ, (ENNReal.ofReal (Ksp * (√(t - s))⁻¹) *
            (ENNReal.ofReal (Real.exp (-|y|)) * fε s y)) := by
          refine lintegral_mono fun y ↦ ?_
          rw [← mul_assoc]
          have hstep := lintegral_lineHeatKernel_sq_mul_exp_neg_abs_le hα hts y
          have hmul : ENNReal.ofReal (Real.exp (α * (t - s) / 4) / √(Real.pi * α * (t - s))) ≤
              ENNReal.ofReal (Ksp * (√(t - s))⁻¹) := ENNReal.ofReal_le_ofReal hker_le
          gcongr
          exact hstep.trans (by gcongr)
      _ = ENNReal.ofReal Ksp * (ENNReal.ofReal (√(t - s))⁻¹ *
            ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-|y|)) * fε s y) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ENNReal.ofReal_mul hKsp_nn, mul_assoc]
  calc ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * fε t x
      ≤ _ := h1
    _ ≤ ENNReal.ofReal (2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
          ENNReal.ofReal (2 * lam ^ 2) * (ENNReal.ofReal Ksp *
            ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) *
              ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-|y|)) * fε s y) := by
        gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Step 4: Integrate over $t \in (0, T)$ with weight $e^{-\gamma t}$, apply Tonelli, and cancel
$\frac{1}{2} M_\varepsilon$ to obtain $M_\varepsilon \le 4 P_\varepsilon$. -/
private lemma time_gronwall_bound {T α lam ε γ c₀ : ℝ} (hα : 0 < α) (hT : 0 < T) (hε : 0 < ε)
    (hγ : 0 ≤ γ)
    (hγ_T : ∫ r in Ioo (0 : ℝ) T, Real.exp (-(γ * (T - r))) * (√(T - r))⁻¹ ≤ c₀)
    (hcontr : 2 * lam ^ 2 * (Real.exp (α * T / 4) / √(Real.pi * α)) * c₀ ≤ 1 / 2)
    {F : ℝ → ℝ≥0∞} (hF_m : Measurable F)
    (hM_lt : (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) * F t) < ⊤)
    (hF_ineq : ∀ t ∈ Ioo (0 : ℝ) T,
      F t ≤ ENNReal.ofReal (2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
        ENNReal.ofReal (2 * lam ^ 2 * (Real.exp (α * T / 4) / √(Real.pi * α))) *
          ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) * F s) :
    (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) * F t) ≤
      ENNReal.ofReal (4 * ∫ t in Ioo (0 : ℝ) T,
        ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) := by
  let Ksp : ℝ := Real.exp (α * T / 4) / √(Real.pi * α)
  let Mε : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) * F t
  let Pε : ℝ := ∫ t in Ioo (0 : ℝ) T,
    ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2
  have hPε_nn : 0 ≤ Pε := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hPε_int := integrableOn_heatKernel_diff_sq hα hT hε
  let term1 : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.exp (-(γ * t))) *
      ENNReal.ofReal (2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2)
  have ht1_aem : AEMeasurable term1 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (measurable_ofReal_exp_neg_mul γ).aemeasurable.mul
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hPε_int.aestronglyMeasurable.const_mul 2).aemeasurable)
  have hstep_t : Mε ≤ (∫⁻ t in Ioo (0 : ℝ) T, term1 t) +
      ENNReal.ofReal (2 * lam ^ 2 * Ksp) *
        ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) *
            (ENNReal.ofReal (Real.exp (-(γ * s))) * F s) := by
    calc Mε ≤ ∫⁻ t in Ioo (0 : ℝ) T, (term1 t +
          ENNReal.ofReal (2 * lam ^ 2 * Ksp) *
            (ENNReal.ofReal (Real.exp (-(γ * t))) *
              ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) * F s)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
          have hle : ENNReal.ofReal (Real.exp (-(γ * t))) * F t ≤
              ENNReal.ofReal (Real.exp (-(γ * t))) *
                (ENNReal.ofReal
                    (2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
                  ENNReal.ofReal (2 * lam ^ 2 * Ksp) *
                    ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) * F s) := by
            gcongr; exact hF_ineq t ht
          rw [mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (-(γ * t))))
            (ENNReal.ofReal (2 * lam ^ 2 * Ksp)), mul_assoc] at hle
          exact hle
      _ = (∫⁻ t in Ioo (0 : ℝ) T, term1 t) +
          (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (2 * lam ^ 2 * Ksp) *
            (ENNReal.ofReal (Real.exp (-(γ * t))) *
              ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) * F s)) :=
          lintegral_add_left' ht1_aem _
      _ = (∫⁻ t in Ioo (0 : ℝ) T, term1 t) +
          ENNReal.ofReal (2 * lam ^ 2 * Ksp) *
            ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioo (0 : ℝ) t,
              ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) *
                (ENNReal.ofReal (Real.exp (-(γ * s))) * F s) := by
          congr 1
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          have hexp : ENNReal.ofReal (Real.exp (-(γ * t))) =
              ENNReal.ofReal (Real.exp (-(γ * (t - s)))) *
                ENNReal.ofReal (Real.exp (-(γ * s))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hexp]; ring
  have hterm1_le : ∫⁻ t in Ioo (0 : ℝ) T, term1 t ≤ ENNReal.ofReal (2 * Pε) := by
    calc ∫⁻ t in Ioo (0 : ℝ) T, term1 t
        ≤ ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal
            (2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
          exact mul_le_of_le_one_left zero_le
            (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hγ, ht.1])))
      _ = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) T,
            2 * ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal (hPε_int.const_mul 2)
            (.of_forall fun _ ↦ mul_nonneg (by norm_num)
              (integral_nonneg fun _ ↦ sq_nonneg _))).symm
      _ = ENNReal.ofReal (2 * Pε) := by rw [MeasureTheory.integral_const_mul]
  let Kts : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    if s < t then
      ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) *
        (ENNReal.ofReal (Real.exp (-(γ * s))) * F s)
    else 0
  have hKts_m : Measurable (Function.uncurry Kts) := by
    have hlt_set : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hker : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (-(γ * (p.1 - p.2))) * (√(p.1 - p.2))⁻¹)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hbody : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (-(γ * (p.1 - p.2))) * (√(p.1 - p.2))⁻¹) *
          (ENNReal.ofReal (Real.exp (-(γ * p.2))) * F p.2)) :=
      hker.mul (((measurable_ofReal_exp_neg_mul γ).comp measurable_snd).mul
        (hF_m.comp measurable_snd))
    exact Measurable.ite hlt_set hbody measurable_const
  have hts_swap : (∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioo (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) *
          (ENNReal.ofReal (Real.exp (-(γ * s))) * F s)) ≤
      ENNReal.ofReal c₀ * Mε := by
    have hlhs : ∀ t ∈ Ioo (0 : ℝ) T,
        (∫⁻ s in Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) *
            (ENNReal.ofReal (Real.exp (-(γ * s))) * F s)) =
        ∫⁻ s in Ioo (0 : ℝ) T, Kts t s := fun t ht ↦ by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [indicator_of_mem hs, indicator_of_mem hsT]
        dsimp only [Kts]; rw [ite_eq_left hs.2]
      · by_cases hsT : s ∈ Ioo (0 : ℝ) T
        · have hnot : ¬ s < t := fun h ↦ hs ⟨hsT.1, h⟩
          rw [indicator_of_notMem hs, indicator_of_mem hsT]
          dsimp only [Kts]; rw [ite_eq_right hnot]
        · rw [indicator_of_notMem hs, indicator_of_notMem hsT]
    calc ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) *
            (ENNReal.ofReal (Real.exp (-(γ * s))) * F s)
        = ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ s in Ioo (0 : ℝ) T, Kts t s :=
          setLIntegral_congr_fun measurableSet_Ioo hlhs
      _ = ∫⁻ s in Ioo (0 : ℝ) T, ∫⁻ t in Ioo (0 : ℝ) T, Kts t s :=
          lintegral_lintegral_swap hKts_m.aemeasurable
      _ = ∫⁻ s in Ioo (0 : ℝ) T,
            (∫⁻ t in Ioo s T, ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹)) *
              (ENNReal.ofReal (Real.exp (-(γ * s))) * F s) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hm_t : Measurable (fun t : ℝ ↦
              ENNReal.ofReal (Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹)) :=
            ENNReal.measurable_ofReal.comp (by fun_prop)
          rw [← lintegral_mul_const _ hm_t,
            ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Ioo s T
          · have htT : t ∈ Ioo (0 : ℝ) T := ⟨hs.1.trans ht.1, ht.2⟩
            rw [indicator_of_mem htT, indicator_of_mem ht]
            dsimp only [Kts]; rw [ite_eq_left ht.1]
          · by_cases htT : t ∈ Ioo (0 : ℝ) T
            · have hnot : ¬ s < t := fun h ↦ ht ⟨h, htT.2⟩
              rw [indicator_of_mem htT, indicator_of_notMem ht]
              dsimp only [Kts]; rw [ite_eq_right hnot]
            · rw [indicator_of_notMem htT, indicator_of_notMem ht]
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) T,
            ENNReal.ofReal c₀ * (ENNReal.ofReal (Real.exp (-(γ * s))) * F s) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
          gcongr; exact lintegral_time_kernel_shift_le hT hγ hγ_T hs
      _ = ENNReal.ofReal c₀ * Mε := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hMε_ineq : Mε ≤ ENNReal.ofReal (2 * Pε) + ENNReal.ofReal (1 / 2) * Mε := by
    calc Mε ≤ _ := hstep_t
      _ ≤ ENNReal.ofReal (2 * Pε) +
          ENNReal.ofReal (2 * lam ^ 2 * Ksp) * (ENNReal.ofReal c₀ * Mε) := by gcongr
      _ = ENNReal.ofReal (2 * Pε) + ENNReal.ofReal (2 * lam ^ 2 * Ksp * c₀) * Mε := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * Pε) + ENNReal.ofReal (1 / 2) * Mε := by gcongr
  have hr : Mε.toReal ≤ (2 * Pε) + (1 / 2) * Mε.toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_lt.ne⟩) hMε_ineq
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_lt.ne),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1
  have h2 : Mε.toReal ≤ 4 * Pε := by linarith
  rw [← ENNReal.ofReal_toReal hM_lt.ne]
  exact ENNReal.ofReal_le_ofReal h2

/-- Step 5: Vanishing of the weighted negative-part energy implies a.s. everywhere nonnegativity
on $(0, T] \times \mathbb{R}$ by sample-path continuity. -/
private lemma ae_nonneg_of_negEnergy_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T γ : ℝ} (hT : 0 < T) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_m : Measurable Z)
    (hzero : (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) *
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
        ∫⁻ om, ENNReal.ofReal ((max (-(Z om (clampIoc T hT t) x)) 0) ^ 2) ∂μ) = 0) :
    ∀ᵐ om ∂μ, ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 ≤ Z om t x := by
  let negSq : ℝ → ℝ → Ω → ℝ≥0∞ := fun t x om ↦
    ENNReal.ofReal ((max (-(Z om (clampIoc T hT t) x)) 0) ^ 2)
  have hnegSq_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ negSq p.1.1 p.1.2 p.2) := by
    have hev : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampIoc T hT p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ_m).comp
        ((((measurable_clampIoc hT).comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact ENNReal.measurable_ofReal.comp ((hev.neg.max measurable_const).pow_const 2)
  let Wneg : Ω → (ℝ × ℝ) → ℝ≥0∞ := fun om p ↦
    ENNReal.ofReal (Real.exp (-(γ * p.1))) *
      (ENNReal.ofReal (Real.exp (-|p.2|)) * negSq p.1 p.2 om)
  have hWneg_m : Measurable (Function.uncurry Wneg) :=
    ((measurable_ofReal_exp_neg_mul γ).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_ofReal_exp_neg_abs.comp (measurable_snd.comp measurable_snd)).mul
        (hnegSq_m.comp (measurable_snd.prodMk measurable_fst)))
  let μtx : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) T)).prod volume
  have hN_swap : ∫⁻ om, ∫⁻ p, Wneg om p ∂μtx ∂μ = 0 := by
    rw [lintegral_lintegral_swap hWneg_m.aemeasurable]
    have h1 : ∫⁻ p, ∫⁻ om, Wneg om p ∂μ ∂μtx =
        ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) *
          ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) * ∫⁻ om, negSq t x om ∂μ := by
      have hm_p : AEMeasurable (fun p : ℝ × ℝ ↦ ∫⁻ om, Wneg om p ∂μ)
          ((volume.restrict (Ioo (0 : ℝ) T)).prod volume) :=
        hWneg_m.lintegral_prod_left'.aemeasurable
      dsimp only [μtx]
      rw [lintegral_prod _ hm_p]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [Wneg]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [h1, hzero]
  have hae_om : ∀ᵐ om ∂μ, ∫⁻ p, Wneg om p ∂μtx = 0 :=
    (lintegral_eq_zero_iff hWneg_m.lintegral_prod_right').mp hN_swap
  filter_upwards [hae_om] with om hom t x
  by_contra hlt
  have hlt' : Z om t x < 0 := lt_of_not_ge hlt
  have hopen_neg : IsOpen {p : Ioc (0 : ℝ) T × ℝ | Z om p.1 p.2 < 0} :=
    isOpen_lt (Z om).uncurry.continuous continuous_const
  obtain ⟨u, v, hu_open, hv_open, htu, hxv, hsub⟩ := isOpen_prod_iff.mp hopen_neg t x hlt'
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hu_open t htu
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hv_open x hxv
  let t' : ℝ := max (t.val - r₁ / 2) (t.val / 2)
  have ht'_pos : 0 < t' := lt_max_of_lt_right (half_pos t.property.1)
  have ht'_lt_t : t' < t.val := max_lt (by linarith) (half_lt_self t.property.1)
  have ht'_sub : Ioo t' t.val ⊆ Ioo (0 : ℝ) T := fun s hs ↦
    ⟨ht'_pos.trans hs.1, hs.2.trans_le t.property.2⟩
  let A : Set (ℝ × ℝ) := Ioo t' t.val ×ˢ Ioo (x - r₂ / 2) (x + r₂ / 2)
  have hA_pos : 0 < μtx A := by
    dsimp only [μtx, A]
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr ht'_sub, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht'_lt_t)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hzero_ae : ∀ᵐ p ∂μtx, Wneg om p = 0 :=
    (lintegral_eq_zero_iff (hWneg_m.comp (measurable_const.prodMk measurable_id))).mp hom
  have hA_null : μtx A = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hzero_ae)
    change ¬ Wneg om p = 0
    have hs_in : p.1 ∈ Ioo (0 : ℝ) T := ht'_sub hp.1
    have hsIoc : p.1 ∈ Ioc (0 : ℝ) T := ⟨hs_in.1, hs_in.2.le⟩
    have hs_u : (⟨p.1, hsIoc⟩ : Ioc (0 : ℝ) T) ∈ u := by
      refine hr₁_sub ?_
      change |p.1 - t.val| < r₁
      have hlo : t.val - r₁ / 2 ≤ t' := le_max_left _ _
      exact abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hy_v : p.2 ∈ v := by
      refine hr₂_sub ?_
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hneg : Z om ⟨p.1, hsIoc⟩ p.2 < 0 := hsub (mk_mem_prod hs_u hy_v)
    have hpos_val : 0 < max (-(Z om (clampIoc T hT p.1) p.2)) 0 := by
      rw [clampIoc_of_mem hT hsIoc]; exact lt_max_of_lt_left (neg_pos.mpr hneg)
    dsimp only [Wneg, negSq]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hpos_val)).ne').ne').ne'
  exact hA_pos.ne' hA_null

end WeightedL2Steps

/-! ### 3. Main Nonnegativity Theorem -/

section Nonnegativity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Almost-sure nonnegativity of any narrow-wedge mild SHE solution on $(0, T] \times \mathbb{R}$.
Proved by comparing with whole-line mild solutions starting from $G_\alpha(\varepsilon, \cdot)$
via uniform exponentially weighted $L^2$ bounds and sending $\varepsilon \downarrow 0$. -/
public theorem narrowWedgeMildShe_nonneg {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) :
    ∀ᵐ om ∂μ, ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 ≤ Z om t x := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases hZ.growth with ⟨Mnw, hMnw, hZ_bd⟩
  let Ksp : ℝ := Real.exp (α * T / 4) / √(Real.pi * α)
  let c₀ : ℝ := (4 * lam ^ 2 * Ksp + 1)⁻¹
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀, Ksp]; positivity
  obtain ⟨γ, hγ, hγ_all⟩ := exists_exp_weight_inv_sqrt_le hT hc₀_pos
  have hγ_T : ∫ r in Ioo (0 : ℝ) T, Real.exp (-(γ * (T - r))) * (√(T - r))⁻¹ ≤ c₀ :=
    hγ_all T ⟨hT.le, le_rfl⟩
  have hcontr : 2 * lam ^ 2 * Ksp * c₀ ≤ 1 / 2 := by
    have hden_pos : 0 < 4 * lam ^ 2 * Ksp + 1 := by dsimp only [Ksp]; positivity
    dsimp only [c₀]; rw [mul_inv_le_iff₀ hden_pos]; linarith
  let N : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) *
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|)) *
      ∫⁻ om, ENNReal.ofReal ((max (-(Z om (clampIoc T hT t) x)) 0) ^ 2) ∂μ
  have hN_le : ∀ ε : ℝ, 0 < ε →
      N ≤ ENNReal.ofReal (4 * ∫ t in Ioo (0 : ℝ) T,
        ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) := by
    intro ε hε
    let zε : C(ℝ, ℝ) := ⟨fun x ↦ lineHeatKernel α ε x, lineHeatKernel_continuous hα hε⟩
    have hzε_nn : ∀ x : ℝ, 0 ≤ zε x := fun x ↦ lineHeatKernel_nonneg α ε x
    let Cε : ℝ := (2 * Real.pi * α * ε) ^ (-(1 / 2 : ℝ))
    have hzε_le : ∀ x : ℝ, zε x ≤ Cε := fun x ↦ lineHeatKernel_le hα hε x
    have hzε_sub : HasSubexpGrowth zε :=
      ⟨Cε, Real.rpow_nonneg (by positivity) _, 0, le_rfl, fun x ↦ by
        rw [abs_of_nonneg (hzε_nn x), zero_mul, Real.exp_zero, mul_one]; exact hzε_le x⟩
    obtain ⟨Zε, hZε, -⟩ := exists_wholeLineMildShe_on (lam := lam) hα hT hJ hzε_sub
    have hZε_nn : ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Zε om t x :=
      wholeLineMildShe_nonneg hα hT hJ hzε_nn hZε
    obtain ⟨Bε, hBε_nn, hZε_bd⟩ := wholeLineMildShe_bdd_second_moment hα hT hJ hzε_nn hzε_le hZε
    have hZε_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun om ↦ Zε om t x) 2 μ := fun t x ↦ by
      rcases hZε.growth with ⟨_, _, _, _, hg⟩; exact (hg t x).1
    let fε : ℝ → ℝ → ℝ≥0∞ := fun t x ↦
      ∫⁻ om, ENNReal.ofReal ((Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x) ^ 2) ∂μ
    have hdiff_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦
        ENNReal.ofReal ((Z p.2 (clampIoc T hT p.1.1) p.1.2 -
          Zε p.2 (clampIcc T hT p.1.1) p.1.2) ^ 2)) := by
      have hev1 : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampIoc T hT p.1.1) p.1.2) :=
        (measurable_eval_Ioc_path hZ.measurable).comp
          ((((measurable_clampIoc hT).comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have hev2 : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Zε p.2 (clampIcc T hT p.1.1) p.1.2) :=
        (measurable_eval_Icc_path hZε.measurable).comp
          ((((measurable_clampIcc hT).comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      exact ENNReal.measurable_ofReal.comp ((hev1.sub hev2).pow_const 2)
    have hfε_m : Measurable (Function.uncurry fε) := hdiff_m.lintegral_prod_right'
    let F : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-|y|)) * fε s y
    have hF_m : Measurable F :=
      ((measurable_ofReal_exp_neg_abs.comp measurable_snd).mul hfε_m).lintegral_prod_right'
    have hN_le_M : N ≤ ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) * F t := by
      refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
      refine mul_le_mul_of_nonneg_left (lintegral_mono fun x ↦
        mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le) zero_le
      filter_upwards [hZε_nn] with om hom
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : 0 ≤ Zε om (clampIcc T hT t) x := hom (clampIcc T hT t) x
      have hle : max (-(Z om (clampIoc T hT t) x)) 0 ≤
          |Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x| := by
        refine max_le ?_ (abs_nonneg _)
        have h1 : -(Z om (clampIoc T hT t) x) ≤
            Zε om (clampIcc T hT t) x - Z om (clampIoc T hT t) x := by linarith
        exact h1.trans (by rw [← neg_sub]; exact neg_le_abs _)
      calc (max (-(Z om (clampIoc T hT t) x)) 0) ^ 2
          ≤ |Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x| ^ 2 :=
            pow_le_pow_left₀ (le_max_right _ _) hle 2
        _ = (Z om (clampIoc T hT t) x - Zε om (clampIcc T hT t) x) ^ 2 := sq_abs _
    have hM_lt : (∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-(γ * t))) * F t) < ⊤ :=
      diff_energy_lt_top hα hT hγ hMnw hBε_nn hZ.measurable hZ_bd hZε_lp hZε_bd
    have hF_ineq : ∀ t ∈ Ioo (0 : ℝ) T,
        F t ≤ ENNReal.ofReal (2 * ∫ x : ℝ,
            (lineHeatKernel α t x - lineHeatKernel α (t + ε) x) ^ 2) +
          ENNReal.ofReal (2 * lam ^ 2 * (Real.exp (α * T / 4) / √(Real.pi * α))) *
            ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal ((√(t - s))⁻¹) * F s := fun t ht ↦
      spatial_weight_step hα hε hfε_m ht fun x ↦
        diff_pointwise_l2_ineq hα hT hε hJ hZ hZε hdiff_m ht x
    exact hN_le_M.trans (time_gronwall_bound hα hT hε hγ hγ_T hcontr hF_m hM_lt hF_ineq)
  have hN_zero : N = 0 := by
    refine le_antisymm ?_ zero_le
    have hzero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (4 * ∫ t in Ioo (0 : ℝ) T,
        ∫ x : ℝ, (lineHeatKernel α t x - lineHeatKernel α (t + ((n : ℝ) + 1)⁻¹) x) ^ 2))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      simpa only [mul_zero] using (tendsto_integral_heatKernel_diff_sq hα hT).const_mul 4
    exact ge_of_tendsto hzero (.of_forall fun n ↦ hN_le ((n : ℝ) + 1)⁻¹ (by positivity))
  exact ae_nonneg_of_negEnergy_zero hT hZ.measurable hN_zero

end Nonnegativity

end ProbabilityTheory

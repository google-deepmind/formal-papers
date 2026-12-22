/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import PaperLib.Statistics.Survival.Orderings

import PaperLib.InformationTheory.Renyi.LogConcave
import PaperLib.Probability.Density.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Dispersive Order Under Log-Concave Convolution

This module proves **Shaked–Shanthikumar Theorem 3.B.7**, established unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): convolving a log-concave Borel
probability measure $\mu$ on $\mathbb{R}$ with any Borel probability measure $\nu$ on $\mathbb{R}$
expands dispersion in the dispersive order (`ProbabilityTheory.DispersiveLe μ (μ ∗ ν)`).

The proof reduces $\mu$ via `MeasureTheory.isLogConcaveMeasure_iff_exists_isLogConcaveDensity` to
a regular density $f_0 = \mathbf{1}_U \varphi$ supported on the open convex set
$U = \mathrm{interior}(\mathrm{supp}\,\varphi)$, proves Karlin's $TP_2$ determinant inequality
$f_0(a - y_2) f_0(b - y_1) \le f_0(a - y_1) f_0(b - y_2)$ for $a \le b$ and $y_1 \le y_2$,
expresses $F_{\mu * \nu}(x + c) - F_\mu(x) = P(x) - N(x)$ as the difference of nonnegative
integrals on $(-\infty, 0)$ and $[0, \infty)$, and establishes the single-crossing sign change
$F_{\mu * \nu}(Q_{\mu * \nu}(p) + Q_\mu(r) - Q_\mu(p)) \le r$ for all $0 < p < r < 1$.

## Main definitions

- `ProbabilityTheory.bimodalUniformMixture`: symmetric bimodal mixture of uniform distributions on
  `(0, 1]` and `(100, 101]` witnessing the necessity of log-concavity.

## Main results

- `ProbabilityTheory.logConcave_mul_sub_le_mul_sub`: Karlin $TP_2$ inequality for log-concave
  functions on `ℝ`.
- `ProbabilityTheory.IsLogConcaveMeasure.dispersiveLe_conv_right`,
  `ProbabilityTheory.IsLogConcaveMeasure.dispersiveLe_conv_left`,
  `ProbabilityTheory.IsLogConcaveMeasure.dispersiveLe_conv_self`: Shaked–Shanthikumar Theorem
  3.B.7 for log-concave probability measures on `ℝ`.
- `ProbabilityTheory.IsLogConcaveDensity.dispersiveLe_conv_right`,
  `ProbabilityTheory.IsLogConcaveDensity.dispersiveLe_conv_left`: Lebesgue density formulations.
- `ProbabilityTheory.IndepFun.dispersiveLe_add_left`,
  `ProbabilityTheory.IndepFun.dispersiveLe_add_right`: independent random-variable formulations.
- `ProbabilityTheory.integral_comp_survivalFun_le_conv_of_isLogConcaveMeasure`: concave survival
  functional comparison under log-concave convolution.
- `ProbabilityTheory.isLogConcaveMeasure_expMeasure`,
  `ProbabilityTheory.dispersiveLe_expMeasure_conv_right`,
  `ProbabilityTheory.dispersiveLe_expMeasure_one_conv_self`,
  `ProbabilityTheory.isLogConcaveMeasure_gaussianReal`,
  `ProbabilityTheory.dispersiveLe_gaussianReal_conv_right`,
  `ProbabilityTheory.isLogConcaveMeasure_uniformMeasure`,
  `ProbabilityTheory.dispersiveLe_uniformMeasure_conv_right`: exponential, Gaussian, and uniform
  log-concavity and dispersive-order witnesses.
- `ProbabilityTheory.cdf_bimodalUniformMixture_eq`,
  `ProbabilityTheory.cdf_self_conv_bimodalUniformMixture_100`,
  `ProbabilityTheory.cdf_self_conv_bimodalUniformMixture_102`,
  `ProbabilityTheory.not_dispersiveLe_self_conv_bimodalUniformMixture`,
  `ProbabilityTheory.not_isLogConcaveMeasure_bimodalUniformMixture`,
  `ProbabilityTheory.exists_isProbabilityMeasure_not_dispersiveLe_conv_self`: bimodal sharpness
  counterexample showing log-concavity cannot be omitted.

## References

- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 3.B.7,
  `doi:10.1007/978-0-387-34675-5`.
- M. Gasca and C. A. Micchelli (eds.), *Total Positivity and Its Applications*, Springer, 1996,
  `doi:10.1007/978-94-015-8674-0`.
- M. E. Bagnoli and T. C. Bergstrom, *Log-concave probability and its applications*, Economic Theory
  **26** (2005), 445–469, `doi:10.1007/s00199-004-0514-4`.
- A. Saumard and J. A. Wellner, *Log-concavity and strong log-concavity: A review*, Statistics
  Surveys **8** (2014), 45–114, `doi:10.1214/14-ss107`.
- S. G. Bobkov, *Extremal properties of half-spaces for log-concave distributions*, Ann. Probab.
  **24** (1996), 35–48, `doi:10.1214/aop/1042644706`.
* Suchandan Kayal, N. Balakrishnan, *Weighted fractional generalized cumulative past entropy and
  its properties*, arXiv:2106.10312 (2021) (source licensed under CC BY 4.0).

## Tags

survival analysis, dispersive order, log-concave measure, convolution, total positivity
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Karlin $TP_2$ inequality and single-crossing CDF reduction -/

section KarlinCrossing

/-- **Karlin's $TP_2$ determinant inequality for log-concave functions on `ℝ`**:
if `f : ℝ → ℝ` is everywhere nonnegative and `x ↦ ENNReal.ofReal (f x)` is `TauCeti.LogConcave`,
then for all `a ≤ b` and `y₁ ≤ y₂`,
$$f(a - y_2)\, f(b - y_1) \le f(a - y_1)\, f(b - y_2).$$ -/
theorem logConcave_mul_sub_le_mul_sub {f : ℝ → ℝ} (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave fun x ↦ ENNReal.ofReal (f x)) {a b y₁ y₂ : ℝ} (hab : a ≤ b)
    (hy : y₁ ≤ y₂) : f (a - y₂) * f (b - y₁) ≤ f (a - y₁) * f (b - y₂) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [mul_comm]
  rcases hy.eq_or_lt with rfl | hy_lt
  · rw [mul_comm]
  set L : ℝ := (b - a) + (y₂ - y₁)
  have hL : 0 < L := by linarith
  set α : ℝ := (b - a) / L
  set β : ℝ := (y₂ - y₁) / L
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hab_lt.le) hL.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hy_lt.le) hL.le
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hL.ne']; simp [L]
  have hz1 : α • (a - y₂) + β • (b - y₁) = a - y₁ := by
    simp only [α, β, smul_eq_mul]; field_simp [hL.ne']; simp only [L]; ring
  have hx2 : β • (a - y₂) + α • (b - y₁) = b - y₂ := by
    simp only [α, β, smul_eq_mul]; field_simp [hL.ne']; simp only [L]; ring
  have h1 := hf_lc.rpow_mul_rpow_le hα hβ hαβ (x := a - y₂) (y := b - y₁)
  have h2 := hf_lc.rpow_mul_rpow_le hβ hα (add_comm α β ▸ hαβ) (x := a - y₂) (y := b - y₁)
  rw [hz1] at h1
  rw [hx2] at h2
  have hmul : ENNReal.ofReal (f (a - y₂)) * ENNReal.ofReal (f (b - y₁)) ≤
      ENNReal.ofReal (f (a - y₁)) * ENNReal.ofReal (f (b - y₂)) := by
    calc ENNReal.ofReal (f (a - y₂)) * ENNReal.ofReal (f (b - y₁))
        = (ENNReal.ofReal (f (a - y₂)) ^ α * ENNReal.ofReal (f (a - y₂)) ^ β) *
            (ENNReal.ofReal (f (b - y₁)) ^ β * ENNReal.ofReal (f (b - y₁)) ^ α) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hα hβ, hαβ, ENNReal.rpow_one,
            ← ENNReal.rpow_add_of_nonneg _ _ hβ hα, add_comm β α, hαβ, ENNReal.rpow_one]
      _ = (ENNReal.ofReal (f (a - y₂)) ^ α * ENNReal.ofReal (f (b - y₁)) ^ β) *
            (ENNReal.ofReal (f (a - y₂)) ^ β * ENNReal.ofReal (f (b - y₁)) ^ α) := by ring
      _ ≤ ENNReal.ofReal (f (a - y₁)) * ENNReal.ofReal (f (b - y₂)) := mul_le_mul' h1 h2
  rw [← ENNReal.ofReal_mul (hf_nn _), ← ENNReal.ofReal_mul (hf_nn _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hf_nn _) (hf_nn _))] at hmul
  exact hmul

private theorem quantile_sub_le_of_cdf_le_on_Ioo {μ ν : Measure ℝ}
    (hstep : ∀ ⦃p r : ℝ⦄, 0 < p → p < r → r < 1 →
      cdf ν (ν.quantile p + (μ.quantile r - μ.quantile p)) ≤ r) :
    DispersiveLe μ ν := dispersiveLe_iff.mpr fun p q hp hpq hq ↦ by
  refine le_of_tendsto
    ((Measure.continuousWithinAt_Iio_quantile μ hq).sub tendsto_const_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hpq] with r hr
  have hlt := (hstep hp hr.1 (hr.2.trans hq)).trans_lt hr.2
  change μ.quantile r - μ.quantile p ≤ ν.quantile q - ν.quantile p
  linarith [(Measure.lt_quantile_iff ν (hp.trans hpq) hq).mpr hlt]

private theorem integrable_cdf_mul_sub {f₀ : ℝ → ℝ} (hf₀_int : Integrable f₀ volume)
    (ν : Measure ℝ) (x c : ℝ) :
    Integrable (fun y : ℝ ↦ cdf ν (y + c) * f₀ (x - y)) volume := by
  have hsub : Integrable (fun y : ℝ ↦ f₀ (x - y)) volume := hf₀_int.comp_sub_left x
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ cdf ν (y + c)) volume :=
    ((monotone_cdf ν).measurable.comp (measurable_id.add_const c)).aestronglyMeasurable
  exact hsub.bdd_mul hmeas (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (cdf_nonneg ν _)]
    exact cdf_le_one ν _)

private theorem integrable_one_sub_cdf_mul_sub {f₀ : ℝ → ℝ} (hf₀_int : Integrable f₀ volume)
    (ν : Measure ℝ) (x c : ℝ) :
    Integrable (fun y : ℝ ↦ (1 - cdf ν (y + c)) * f₀ (x - y)) volume := by
  have h1 : Integrable (fun y : ℝ ↦ f₀ (x - y)) volume := hf₀_int.comp_sub_left x
  have h2 := integrable_cdf_mul_sub hf₀_int ν x c
  exact (h1.sub h2).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)

private theorem cdf_conv_eq_integral_cdf_mul_sub {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f₀ : ℝ → ℝ} (hf₀_meas : Measurable f₀) (hf₀_nn : ∀ x : ℝ, 0 ≤ f₀ x)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) (x c : ℝ) :
    cdf (μ ∗ ν) (x + c) = ∫ y : ℝ, cdf ν (y + c) * f₀ (x - y) := by
  rw [Measure.cdf_conv μ ν (x + c), hμ,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hf₀_meas.aemeasurable (ae_of_all _ hf₀_nn)]
  rw [← integral_sub_left_eq_self (fun y : ℝ ↦ cdf ν (y + c) * f₀ (x - y)) volume x]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul, sub_sub_cancel, mul_comm (f₀ t)]
  congr 2
  ring

private theorem cdf_eq_setIntegral_Ici_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {f₀ : ℝ → ℝ}
    (hf₀_nn : ∀ x : ℝ, 0 ≤ f₀ x) (hf₀_int : Integrable f₀ volume)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) (x : ℝ) :
    cdf μ x = ∫ y in Set.Ici (0 : ℝ), f₀ (x - y) := by
  rw [cdf_eq_real, hμ,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal (ae_of_all _ hf₀_nn)
      measurableSet_Iic.nullMeasurableSet hf₀_int.aemeasurable.restrict,
    ← integral_indicator measurableSet_Iic]
  have hcongr : (fun t : ℝ ↦ (Set.Iic x).indicator f₀ t) =
      fun t ↦ (Set.Ici (0 : ℝ)).indicator (fun y ↦ f₀ (x - y)) (x - t) := by
    ext t
    by_cases ht : t ≤ x
    · have hmem : x - t ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr ht
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), Set.indicator_of_mem hmem, sub_sub_cancel]
    · have hmem : x - t ∉ Set.Ici (0 : ℝ) := fun h ↦ ht (sub_nonneg.mp h)
      rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr ht), Set.indicator_of_notMem hmem]
  rw [hcongr,
    integral_sub_left_eq_self ((Set.Ici (0 : ℝ)).indicator (fun y ↦ f₀ (x - y))) volume x,
    integral_indicator measurableSet_Ici]

private theorem cdf_conv_sub_cdf_eq_integral_sub {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f₀ : ℝ → ℝ} (hf₀_meas : Measurable f₀) (hf₀_nn : ∀ x : ℝ, 0 ≤ f₀ x)
    (hf₀_int : Integrable f₀ volume)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) (x c : ℝ) :
    cdf (μ ∗ ν) (x + c) - cdf μ x =
      (∫ y in Set.Iio (0 : ℝ), cdf ν (y + c) * f₀ (x - y)) -
        ∫ y in Set.Ici (0 : ℝ), (1 - cdf ν (y + c)) * f₀ (x - y) := by
  have hint := integrable_cdf_mul_sub hf₀_int ν x c
  have hsplit : (∫ y : ℝ, cdf ν (y + c) * f₀ (x - y)) =
      (∫ y in Set.Iio (0 : ℝ), cdf ν (y + c) * f₀ (x - y)) +
        ∫ y in Set.Ici (0 : ℝ), cdf ν (y + c) * f₀ (x - y) := by
    rw [← setIntegral_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)),
      setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hint.integrableOn
        hint.integrableOn]
  have hsub_Ici : (∫ y in Set.Ici (0 : ℝ), cdf ν (y + c) * f₀ (x - y)) -
        ∫ y in Set.Ici (0 : ℝ), f₀ (x - y) =
      -(∫ y in Set.Ici (0 : ℝ), (1 - cdf ν (y + c)) * f₀ (x - y)) := by
    rw [← integral_sub hint.integrableOn (hf₀_int.comp_sub_left x).integrableOn, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
    ring
  rw [cdf_conv_eq_integral_cdf_mul_sub hf₀_meas hf₀_nn hμ x c,
    cdf_eq_setIntegral_Ici_sub hf₀_nn hf₀_int hμ x, hsplit]
  linarith

private theorem crossing_ineq_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsLogConcaveDensity φ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r < 1) :
    let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
    cdf (μ ∗ ν) ((μ ∗ ν).quantile p + (μ.quantile r - μ.quantile p)) ≤ r := by
  intro μ
  -- Step 1: Replace φ by its regular restriction f₀ = U.indicator φ on the open convex support U.
  let U : Set ℝ := interior (Function.support φ)
  let f₀ : ℝ → ℝ := U.indicator φ
  have hf₀_meas : Measurable f₀ := hφ.measurable_indicator_interior_support
  have hf₀_lc : MeasureTheory.IsLogConcaveDensity f₀ := hφ.indicator_interior_support
  have hf₀_nn : ∀ x : ℝ, 0 ≤ f₀ x := hf₀_lc.isProbabilityDensity.nonneg
  have hf₀_int : Integrable f₀ volume := hf₀_lc.isProbabilityDensity.integrable
  have hμ_f₀ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x) :=
    withDensity_congr_ae (hφ.indicator_interior_support_ae_eq.symm.fun_comp ENNReal.ofReal)
  have : IsProbabilityMeasure μ := hφ.isProbabilityDensity.isProbabilityMeasure_withDensity
  have hμ_ac : μ ≪ volume := hμ_f₀ ▸ withDensity_absolutelyContinuous _ _
  have hconv_ac : (μ ∗ ν) ≪ volume := conv_absolutelyContinuous_left hμ_ac
  have : NullSingletonClass μ := ⟨fun x ↦ hμ_ac (measure_singleton x)⟩
  have : NullSingletonClass (μ ∗ ν) := ⟨fun x ↦ hconv_ac (measure_singleton x)⟩
  -- Step 2: Set quantiles a < b and shift c, and decompose F_{μ ∗ ν}(x + c) - F_μ(x) = P x - N x.
  set a : ℝ := μ.quantile p
  set b : ℝ := μ.quantile r
  set c : ℝ := (μ ∗ ν).quantile p - a
  have hc_add : a + c = (μ ∗ ν).quantile p := by simp [c]
  have hbc_add : b + c = (μ ∗ ν).quantile p + (μ.quantile r - μ.quantile p) := by
    simp only [a, b, c]; ring
  have hcdf_a : cdf μ a = p := Measure.cdf_quantile_of_noAtoms μ hp (hpr.trans hr)
  have hcdf_b : cdf μ b = r := Measure.cdf_quantile_of_noAtoms μ (hp.trans hpr) hr
  have hcdf_conv : cdf (μ ∗ ν) (a + c) = p := by
    rw [hc_add]; exact Measure.cdf_quantile_of_noAtoms (μ ∗ ν) hp (hpr.trans hr)
  have hab : a < b := not_le.mp fun hba ↦
    hpr.not_ge (hcdf_a ▸ hcdf_b ▸ monotone_cdf μ hba)
  let P : ℝ → ℝ := fun x ↦ ∫ y in Set.Iio (0 : ℝ), cdf ν (y + c) * f₀ (x - y)
  let N : ℝ → ℝ := fun x ↦ ∫ y in Set.Ici (0 : ℝ), (1 - cdf ν (y + c)) * f₀ (x - y)
  have hdiff_a : P a - N a = 0 := by
    rw [← cdf_conv_sub_cdf_eq_integral_sub hf₀_meas hf₀_nn hf₀_int hμ_f₀ a c, hcdf_conv, hcdf_a,
      sub_self]
  have hPa_eq : P a = N a := sub_eq_zero.mp hdiff_a
  have hP_nn : ∀ x : ℝ, 0 ≤ P x := fun x ↦
    setIntegral_nonneg measurableSet_Iio fun y _ ↦ mul_nonneg (cdf_nonneg ν _) (hf₀_nn _)
  have hN_nn : ∀ x : ℝ, 0 ≤ N x := fun x ↦
    setIntegral_nonneg measurableSet_Ici fun y _ ↦
      mul_nonneg (sub_nonneg.mpr (cdf_le_one ν _)) (hf₀_nn _)
  -- Step 3: Deduce P b ≤ N b via convexity of U (if P a = 0) or Karlin TP₂ (if 0 < P a).
  have hPb_le : P b ≤ N b := by
    rcases (hP_nn a).eq_or_lt with hPa0 | hPa_pos
    · have ha_mem : a ∈ U := by
        have hae_U : ∀ᵐ x ∂μ, x ∈ U := by
          rw [ae_iff, hμ_f₀]
          change (volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) Uᶜ = 0
          rw [withDensity_apply _ isOpen_interior.measurableSet.compl]
          refine lintegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [ae_restrict_mem isOpen_interior.measurableSet.compl] with x hx
          simp [f₀, Set.indicator_of_notMem (show x ∉ U from hx)]
        exact hφ.convex_support.interior.ordConnected.mem_of_measureReal_Iio_le_of_le_cdf hae_U
          (Measure.measureReal_Iio_quantile_le μ hp) (Measure.le_cdf_quantile μ (hpr.trans hr)) hp
          (hpr.trans hr)
      have hae_zero : ∀ᵐ y ∂volume.restrict (Set.Iio (0 : ℝ)), cdf ν (y + c) * f₀ (a - y) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun y ↦ mul_nonneg (cdf_nonneg ν _) (hf₀_nn _))
          (integrable_cdf_mul_sub hf₀_int ν a c).integrableOn).mp hPa0.symm
      have hb_ae : ∀ᵐ y ∂volume.restrict (Set.Iio (0 : ℝ)), cdf ν (y + c) * f₀ (b - y) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Iio, hae_zero] with y hy hya
        rcases mul_eq_zero.mp hya with hcdf0 | hf0
        · rw [hcdf0, zero_mul]
        · have hby_zero : f₀ (b - y) = 0 := by
            by_contra hne
            have hby_mem : b - y ∈ U := by
              by_contra hnot
              exact hne (Set.indicator_of_notMem hnot φ)
            have hay_mem : a - y ∈ U :=
              hφ.convex_support.interior.ordConnected.out ha_mem hby_mem
                ⟨by linarith [Set.mem_Iio.mp hy], by linarith⟩
            have hφ_ne : φ (a - y) ≠ 0 := Function.mem_support.mp (interior_subset hay_mem)
            exact hφ_ne (by simpa [f₀, hay_mem] using hf0)
          rw [hby_zero, mul_zero]
      have hPb0 : P b = 0 := integral_eq_zero_of_ae hb_ae
      rw [hPb0]
      exact hN_nn b
    · have hinner : ∀ y₂ ∈ Set.Ici (0 : ℝ),
          P b * ((1 - cdf ν (y₂ + c)) * f₀ (a - y₂)) ≤
            P a * ((1 - cdf ν (y₂ + c)) * f₀ (b - y₂)) := fun y₂ hy₂ ↦ by
        have hc₂ : 0 ≤ 1 - cdf ν (y₂ + c) := sub_nonneg.mpr (cdf_le_one ν _)
        have hm₁ : IntegrableOn
            (fun y₁ ↦ (cdf ν (y₁ + c) * f₀ (b - y₁)) * ((1 - cdf ν (y₂ + c)) * f₀ (a - y₂)))
            (Set.Iio (0 : ℝ)) :=
          (integrable_cdf_mul_sub hf₀_int ν b c).integrableOn.mul_const _
        have hm₂ : IntegrableOn
            (fun y₁ ↦ (cdf ν (y₁ + c) * f₀ (a - y₁)) * ((1 - cdf ν (y₂ + c)) * f₀ (b - y₂)))
            (Set.Iio (0 : ℝ)) :=
          (integrable_cdf_mul_sub hf₀_int ν a c).integrableOn.mul_const _
        have hmono := setIntegral_mono_on hm₁ hm₂ measurableSet_Iio fun y₁ hy₁ ↦ by
          have htp2 := logConcave_mul_sub_le_mul_sub hf₀_nn hf₀_lc.logConcave hab.le
            ((Set.mem_Iio.mp hy₁).le.trans (Set.mem_Ici.mp hy₂))
          have hfac : 0 ≤ cdf ν (y₁ + c) * (1 - cdf ν (y₂ + c)) :=
            mul_nonneg (cdf_nonneg ν _) hc₂
          have hineq := mul_le_mul_of_nonneg_left htp2 hfac
          linarith
        simpa only [integral_mul_const] using hmono
      have hm_lhs : IntegrableOn
          (fun y₂ ↦ P b * ((1 - cdf ν (y₂ + c)) * f₀ (a - y₂))) (Set.Ici (0 : ℝ)) :=
        (integrable_one_sub_cdf_mul_sub hf₀_int ν a c).integrableOn.const_mul _
      have hm_rhs : IntegrableOn
          (fun y₂ ↦ P a * ((1 - cdf ν (y₂ + c)) * f₀ (b - y₂))) (Set.Ici (0 : ℝ)) :=
        (integrable_one_sub_cdf_mul_sub hf₀_int ν b c).integrableOn.const_mul _
      have houter := setIntegral_mono_on hm_lhs hm_rhs measurableSet_Ici hinner
      simp only [integral_const_mul] at houter
      have hmul : P b * N a ≤ P a * N b := houter
      rw [← hPa_eq, mul_comm (P b) (P a)] at hmul
      exact le_of_mul_le_mul_left hmul hPa_pos
  -- Step 4: Conclude cdf (μ ∗ ν) (b + c) ≤ cdf μ b = r.
  have hdiff_b : cdf (μ ∗ ν) (b + c) - cdf μ b ≤ 0 := by
    rw [cdf_conv_sub_cdf_eq_integral_sub hf₀_meas hf₀_nn hf₀_int hμ_f₀ b c]
    exact sub_nonpos.mpr hPb_le
  rw [← hbc_add, ← hcdf_b]
  linarith

private theorem dispersiveLe_conv_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsLogConcaveDensity φ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    DispersiveLe (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) ∗ ν) :=
  quantile_sub_le_of_cdf_le_on_Ioo fun _ _ hp hpr hr ↦
    crossing_ineq_of_isLogConcaveDensity hφ ν hp hpr hr

end KarlinCrossing

/-! ### 2. Shaked–Shanthikumar Theorem 3.B.7: log-concave convolution dispersive order -/

section MainTheorems

/-- **Shaked–Shanthikumar Theorem 3.B.7 (right convolution)**: if `μ` is a log-concave Borel
probability measure on `ℝ` and `ν` is any Borel probability measure on `ℝ`, then `μ ≤_disp μ ∗ ν`.
-/
theorem IsLogConcaveMeasure.dispersiveLe_conv_right {μ ν : Measure ℝ}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) [IsProbabilityMeasure ν] :
    DispersiveLe μ (μ ∗ ν) := by
  obtain ⟨φ, hφ, hμφ⟩ := (MeasureTheory.isLogConcaveMeasure_iff_exists_isLogConcaveDensity μ).mp hμ
  rw [hμφ]
  exact dispersiveLe_conv_of_isLogConcaveDensity hφ ν

/-- **Shaked–Shanthikumar Theorem 3.B.7 (left convolution)**: if `μ` is any Borel probability
measure on `ℝ` and `ν` is a log-concave Borel probability measure on `ℝ`, then `ν ≤_disp μ ∗ ν`.
-/
theorem IsLogConcaveMeasure.dispersiveLe_conv_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hν : MeasureTheory.IsLogConcaveMeasure ν) :
    DispersiveLe ν (μ ∗ ν) := by
  have : IsProbabilityMeasure ν := hν.1
  rw [Measure.conv_comm μ ν]
  exact IsLogConcaveMeasure.dispersiveLe_conv_right hν

/-- Self-convolution corollary of Shaked–Shanthikumar Theorem 3.B.7: every log-concave Borel
probability measure `μ` on `ℝ` satisfies `μ ≤_disp μ ∗ μ`. -/
theorem IsLogConcaveMeasure.dispersiveLe_conv_self {μ : Measure ℝ}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) :
    DispersiveLe μ (μ ∗ μ) := by
  have : IsProbabilityMeasure μ := hμ.1
  exact IsLogConcaveMeasure.dispersiveLe_conv_right hμ

/-- Density formulation (right convolution) of Shaked–Shanthikumar Theorem 3.B.7 for a Lebesgue
probability measure with log-concave density `φ`. -/
theorem IsLogConcaveDensity.dispersiveLe_conv_right {φ : ℝ → ℝ} {ν : Measure ℝ}
    (hφ : MeasureTheory.IsLogConcaveDensity φ) [IsProbabilityMeasure ν] :
    DispersiveLe (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) ∗ ν) :=
  dispersiveLe_conv_of_isLogConcaveDensity hφ ν

/-- Density formulation (left convolution) of Shaked–Shanthikumar Theorem 3.B.7 for a Lebesgue
probability measure with log-concave density `φ`. -/
theorem IsLogConcaveDensity.dispersiveLe_conv_left {μ : Measure ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hφ : MeasureTheory.IsLogConcaveDensity φ) :
    DispersiveLe (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))
      (μ ∗ (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))) :=
  IsLogConcaveMeasure.dispersiveLe_conv_left hφ.isLogConcaveMeasure_withDensity

/-- Random-variable formulation (left summand log-concave) of Shaked–Shanthikumar Theorem 3.B.7:
if `X` and `Y` are independent real random variables and `P.map X` is log-concave, then
`P.map X ≤_disp P.map (X + Y)`. -/
theorem IndepFun.dispersiveLe_add_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hlc : MeasureTheory.IsLogConcaveMeasure (P.map X)) :
    DispersiveLe (P.map X) (P.map (X + Y)) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [hXY.map_add_eq_map_conv_map₀ hX hY]
  exact IsLogConcaveMeasure.dispersiveLe_conv_right hlc

/-- Random-variable formulation (right summand log-concave) of Shaked–Shanthikumar Theorem 3.B.7:
if `X` and `Y` are independent real random variables and `P.map Y` is log-concave, then
`P.map Y ≤_disp P.map (X + Y)`. -/
theorem IndepFun.dispersiveLe_add_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hlc : MeasureTheory.IsLogConcaveMeasure (P.map Y)) :
    DispersiveLe (P.map Y) (P.map (X + Y)) := by
  rw [add_comm X Y]
  exact IndepFun.dispersiveLe_add_left hY hX hXY.symm hlc

/-- Concave survival-functional comparison under log-concave convolution: if `μ` is log-concave and
`μ, ν` are nonnegative-supported Borel probability measures on `ℝ`, then every continuous concave
functional `g` on `[0, 1]` with `g 0 = g 1 = 0` satisfies
$$\int_{(0, \infty)} g(S_\mu(t))\,\mathrm{d}t \le
  \int_{(0, \infty)} g(S_{\mu * \nu}(t))\,\mathrm{d}t$$
whenever the right-hand side is integrable on `(0, ∞)`. -/
theorem integral_comp_survivalFun_le_conv_of_isLogConcaveMeasure {μ ν : Measure ℝ}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 1)) (hconc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hint : IntegrableOn (fun t ↦ g (survivalFun (μ ∗ ν) t)) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), g (survivalFun μ t) ≤
      ∫ t in Set.Ioi (0 : ℝ), g (survivalFun (μ ∗ ν) t) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hdisp := IsLogConcaveMeasure.dispersiveLe_conv_right (ν := ν) hμ
  obtain ⟨_, f, _, _, hμf⟩ := hμ
  have hμ_ac : μ ≪ volume := hμf ▸ withDensity_absolutelyContinuous _ _
  have hconv_ac : (μ ∗ ν) ≪ volume := conv_absolutelyContinuous_left hμ_ac
  have : NullSingletonClass μ := ⟨fun x ↦ hμ_ac (measure_singleton x)⟩
  have : NullSingletonClass (μ ∗ ν) := ⟨fun x ↦ hconv_ac (measure_singleton x)⟩
  have hconv0 : (μ ∗ ν) (Set.Iio 0) = 0 := by
    rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iio 0 ⊆
        (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) := by
      rintro ⟨x, y⟩ hxy
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true, true_and,
        not_or, not_lt] at hnot
      exact absurd (add_nonneg hnot.1 hnot.2) (not_le.mpr (Set.mem_Iio.mp hxy))
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμ0, zero_mul]
    · rw [Measure.prod_prod, hν0, mul_zero]
  exact integral_comp_survivalFun_le_of_dispersiveLe hμ0 hconv0 hdisp hcont hconc hg0 hg1 hint

end MainTheorems

/-! ### 3. Non-vacuity witnesses: exponential, Gaussian, and uniform laws -/

section NonVacuityWitnesses

/-- Every exponential distribution `expMeasure r` with rate `r > 0` is log-concave. -/
theorem isLogConcaveMeasure_expMeasure {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IsLogConcaveMeasure (expMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine ⟨inferInstance, exponentialPDF r, (measurable_exponentialPDFReal r).ennreal_ofReal, ?_,
    rfl⟩
  have heq : exponentialPDF r = (fun _ ↦ ENNReal.ofReal r) *
      (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-r * x))) *
      (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    rw [Pi.mul_apply, Pi.mul_apply, exponentialPDF_eq]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, Set.indicator_of_mem (Set.mem_Ici.mpr hx), mul_one,
        ← ENNReal.ofReal_mul hr.le, neg_mul]
    · rw [ite_eq_right hx, Set.indicator_of_notMem (Set.mem_Ici.not.mpr hx), mul_zero,
        ENNReal.ofReal_zero]
  rw [heq]
  refine ((TauCeti.logConcave_const _).mul (TauCeti.logConcave_ofReal_exp_iff.mpr ?_)).mul
    ((convex_Ici (0 : ℝ)).logConcave_indicator 1)
  have hconc : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -r * x) := by
    convert ((convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).smul hr.le).neg using 1
    ext x
    simp [smul_eq_mul, neg_mul]
  exact hconc

/-- Non-vacuity witness: for any `r > 0` and any Borel probability measure `ν`,
`expMeasure r ≤_disp expMeasure r ∗ ν`. -/
theorem dispersiveLe_expMeasure_conv_right {r : ℝ} (hr : 0 < r) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] : DispersiveLe (expMeasure r) (expMeasure r ∗ ν) :=
  IsLogConcaveMeasure.dispersiveLe_conv_right (isLogConcaveMeasure_expMeasure hr)

/-- Concrete non-vacuity witness: `expMeasure 1 ≤_disp expMeasure 1 ∗ expMeasure 1`. -/
theorem dispersiveLe_expMeasure_one_conv_self :
    DispersiveLe (expMeasure 1) (expMeasure 1 ∗ expMeasure 1) :=
  IsLogConcaveMeasure.dispersiveLe_conv_self (isLogConcaveMeasure_expMeasure one_pos)

/-- Every nondegenerate real Gaussian distribution `gaussianReal m v` (`v ≠ 0`) is log-concave. -/
theorem isLogConcaveMeasure_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    MeasureTheory.IsLogConcaveMeasure (gaussianReal m v) := by
  have _hv_pos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have h0 : MeasureTheory.IsLogConcaveMeasure (gaussianReal 0 v) := by
    refine ⟨inferInstance, gaussianPDF 0 v, measurable_gaussianPDF 0 v, ?_,
      gaussianReal_of_var_ne_zero 0 hv⟩
    have heq : gaussianPDF 0 v = (fun _ : ℝ ↦ ENNReal.ofReal (√(2 * Real.pi * v))⁻¹) *
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(2 * (v : ℝ))⁻¹ * ‖x‖ ^ 2)) := by
      ext x
      rw [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def,
        ← ENNReal.ofReal_mul (by positivity)]
      dsimp only
      congr 3
      rw [sub_zero, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
      ring
    rw [heq]
    exact (TauCeti.logConcave_const _).mul
      (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by positivity))
  have hmap : (gaussianReal 0 v).map (fun x ↦ m + x) = gaussianReal m v := by
    simpa only [zero_add, add_comm m] using gaussianReal_map_const_add (μ := 0) (v := v) m
  simpa only [hmap] using h0.map_add_left m

/-- Non-vacuity witness: for any `m : ℝ`, `v ≠ 0`, and Borel probability measure `ν`,
`gaussianReal m v ≤_disp gaussianReal m v ∗ ν`. -/
theorem dispersiveLe_gaussianReal_conv_right {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] : DispersiveLe (gaussianReal m v) (gaussianReal m v ∗ ν) :=
  IsLogConcaveMeasure.dispersiveLe_conv_right (isLogConcaveMeasure_gaussianReal hv)

/-- Every nondegenerate uniform distribution `uniformMeasure a b` (`a < b`) is log-concave. -/
theorem isLogConcaveMeasure_uniformMeasure {a b : ℝ} (hab : a < b) :
    MeasureTheory.IsLogConcaveMeasure (TauCeti.Probability.uniformMeasure a b) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ← Real.volume_Ioc]
  exact MeasureTheory.isLogConcaveMeasure_uniform (convex_Ioc a b)
    (by rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith) (by rw [Real.volume_Ioc]; simp)

/-- Non-vacuity witness: for any `a < b` and Borel probability measure `ν`,
`uniformMeasure a b ≤_disp uniformMeasure a b ∗ ν`. -/
theorem dispersiveLe_uniformMeasure_conv_right {a b : ℝ} (hab : a < b) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] :
    DispersiveLe (TauCeti.Probability.uniformMeasure a b)
      (TauCeti.Probability.uniformMeasure a b ∗ ν) :=
  IsLogConcaveMeasure.dispersiveLe_conv_right (isLogConcaveMeasure_uniformMeasure hab)

end NonVacuityWitnesses

/-! ### 4. Sharpness counterexample: bimodal uniform mixture -/

section BimodalCounterexample

/-- Symmetric bimodal mixture `2⁻¹ • uniformMeasure 0 1 + 2⁻¹ • uniformMeasure 100 101`,
demonstrating that log-concavity in `IsLogConcaveMeasure.dispersiveLe_conv_right` cannot be
omitted. -/
@[expose] noncomputable def bimodalUniformMixture : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 1 +
    (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 100 101

/-- Definitional expansion of `bimodalUniformMixture`. -/
theorem bimodalUniformMixture_def :
    bimodalUniformMixture =
      (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 1 +
        (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 100 101 := rfl

/-- `bimodalUniformMixture` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_bimodalUniformMixture :
    IsProbabilityMeasure bimodalUniformMixture := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 100 101) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  refine ⟨?_⟩
  rw [bimodalUniformMixture_def]
  simp [ENNReal.inv_two_add_inv_two]

/-- Closed-form CDF of `bimodalUniformMixture`: the average of the two component uniform CDFs. -/
theorem cdf_bimodalUniformMixture_eq (x : ℝ) :
    cdf bimodalUniformMixture x =
      (cdf (TauCeti.Probability.uniformMeasure 0 1) x +
        cdf (TauCeti.Probability.uniformMeasure 100 101) x) / 2 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 100 101) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [cdf_eq_real, measureReal_def, bimodalUniformMixture_def]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hfin1 : (2⁻¹ : ℝ≥0∞) * TauCeti.Probability.uniformMeasure 0 1 (Set.Iic x) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hfin2 : (2⁻¹ : ℝ≥0∞) * TauCeti.Probability.uniformMeasure 100 101 (Set.Iic x) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def,
    ← cdf_eq_real, ← cdf_eq_real]
  ring

private theorem integral_cdf_bimodal_eq (x : ℝ) :
    ∫ y : ℝ, cdf bimodalUniformMixture (x - y) ∂bimodalUniformMixture =
      ((∫ y : ℝ, cdf bimodalUniformMixture (x - y) ∂TauCeti.Probability.uniformMeasure 0 1) +
        ∫ y : ℝ, cdf bimodalUniformMixture (x - y)
          ∂TauCeti.Probability.uniformMeasure 100 101) / 2 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 100 101) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hint0 : Integrable (fun y : ℝ ↦ cdf bimodalUniformMixture (x - y))
      (TauCeti.Probability.uniformMeasure 0 1) :=
    (Measure.memLp_cdf_comp bimodalUniformMixture
      (measurable_const.sub measurable_id).aemeasurable 1).integrable le_rfl
  have hint1 : Integrable (fun y : ℝ ↦ cdf bimodalUniformMixture (x - y))
      (TauCeti.Probability.uniformMeasure 100 101) :=
    (Measure.memLp_cdf_comp bimodalUniformMixture
      (measurable_const.sub measurable_id).aemeasurable 1).integrable le_rfl
  let g : ℝ → ℝ := fun y ↦ cdf bimodalUniformMixture (x - y)
  change ∫ y : ℝ, g y ∂bimodalUniformMixture =
    ((∫ y : ℝ, g y ∂TauCeti.Probability.uniformMeasure 0 1) +
      ∫ y : ℝ, g y ∂TauCeti.Probability.uniformMeasure 100 101) / 2
  rw [bimodalUniformMixture_def,
    integral_add_measure (hint0.smul_measure (by simp)) (hint1.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private theorem integral_cdf_bimodal_uniform_const {a b x c : ℝ} (hab : a < b)
    (hae : ∀ y ∈ Set.Ioc a b, cdf bimodalUniformMixture (x - y) = c) :
    ∫ y : ℝ, cdf bimodalUniformMixture (x - y) ∂TauCeti.Probability.uniformMeasure a b = c := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hae' : (fun y : ℝ ↦ cdf bimodalUniformMixture (x - y)) =ᵐ[
      TauCeti.Probability.uniformMeasure a b] fun _ ↦ c :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun y hy ↦ hae y hy
  rw [integral_congr_ae hae', integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Exact self-convolution CDF of `bimodalUniformMixture` at `x = 100`: `1 / 4`. -/
theorem cdf_self_conv_bimodalUniformMixture_100 :
    cdf (bimodalUniformMixture ∗ bimodalUniformMixture) 100 = 1 / 4 := by
  have hI0 : ∫ y : ℝ, cdf bimodalUniformMixture (100 - y)
      ∂TauCeti.Probability.uniformMeasure 0 1 = 1 / 2 :=
    integral_cdf_bimodal_uniform_const (by norm_num) fun y hy ↦ by
      rw [cdf_bimodalUniformMixture_eq,
        TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) (by norm_num),
        TauCeti.Probability.cdf_uniformMeasure (a := 100) (b := 101) (by norm_num),
        ite_eq_right (by linarith [hy.2] : ¬ 100 - y ≤ 0),
        ite_eq_left (by linarith [hy.2] : 1 ≤ 100 - y),
        ite_eq_left (by linarith [hy.1] : 100 - y ≤ 100)]
      norm_num
  have hI1 : ∫ y : ℝ, cdf bimodalUniformMixture (100 - y)
      ∂TauCeti.Probability.uniformMeasure 100 101 = 0 :=
    integral_cdf_bimodal_uniform_const (by norm_num) fun y hy ↦ by
      rw [cdf_bimodalUniformMixture_eq,
        TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) (by norm_num),
        TauCeti.Probability.cdf_uniformMeasure (a := 100) (b := 101) (by norm_num),
        ite_eq_left (by linarith [hy.1] : 100 - y ≤ 0),
        ite_eq_left (by linarith [hy.1] : 100 - y ≤ 100)]
      norm_num
  rw [Measure.cdf_conv, integral_cdf_bimodal_eq, hI0, hI1]
  norm_num

/-- Exact self-convolution CDF of `bimodalUniformMixture` at `x = 102`: `3 / 4`. -/
theorem cdf_self_conv_bimodalUniformMixture_102 :
    cdf (bimodalUniformMixture ∗ bimodalUniformMixture) 102 = 3 / 4 := by
  have hI0 : ∫ y : ℝ, cdf bimodalUniformMixture (102 - y)
      ∂TauCeti.Probability.uniformMeasure 0 1 = 1 :=
    integral_cdf_bimodal_uniform_const (by norm_num) fun y hy ↦ by
      rw [cdf_bimodalUniformMixture_eq,
        TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) (by norm_num),
        TauCeti.Probability.cdf_uniformMeasure (a := 100) (b := 101) (by norm_num),
        ite_eq_right (by linarith [hy.2] : ¬ 102 - y ≤ 0),
        ite_eq_left (by linarith [hy.2] : 1 ≤ 102 - y),
        ite_eq_right (by linarith [hy.2] : ¬ 102 - y ≤ 100),
        ite_eq_left (by linarith [hy.2] : 101 ≤ 102 - y)]
      norm_num
  have hI1 : ∫ y : ℝ, cdf bimodalUniformMixture (102 - y)
      ∂TauCeti.Probability.uniformMeasure 100 101 = 1 / 2 :=
    integral_cdf_bimodal_uniform_const (by norm_num) fun y hy ↦ by
      rw [cdf_bimodalUniformMixture_eq,
        TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) (by norm_num),
        TauCeti.Probability.cdf_uniformMeasure (a := 100) (b := 101) (by norm_num),
        ite_eq_right (by linarith [hy.2] : ¬ 102 - y ≤ 0),
        ite_eq_left (by linarith [hy.2] : 1 ≤ 102 - y),
        ite_eq_left (by linarith [hy.1] : 102 - y ≤ 100)]
      norm_num
  rw [Measure.cdf_conv, integral_cdf_bimodal_eq, hI0, hI1]
  norm_num

/-- **Sharpness counterexample**: the bimodal mixture `bimodalUniformMixture` is a Borel
probability measure that is *not* dispersively dominated by its self-convolution (`μ ≰_disp μ ∗ μ`),
since `Q_μ(2/3) - Q_μ(1/3) > 99` while `Q_{μ∗μ}(2/3) - Q_{μ∗μ}(1/3) < 2`. -/
theorem not_dispersiveLe_self_conv_bimodalUniformMixture :
    ¬ DispersiveLe bimodalUniformMixture (bimodalUniformMixture ∗ bimodalUniformMixture) := by
  intro hdisp
  have hle := (dispersiveLe_iff.mp hdisp) (p := 1 / 3) (q := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hμ1 : cdf bimodalUniformMixture 1 = 1 / 2 := by
    rw [cdf_bimodalUniformMixture_eq,
      TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) (by norm_num),
      TauCeti.Probability.cdf_uniformMeasure (a := 100) (b := 101) (by norm_num)]
    norm_num
  have hμ100 : cdf bimodalUniformMixture 100 = 1 / 2 := by
    rw [cdf_bimodalUniformMixture_eq,
      TauCeti.Probability.cdf_uniformMeasure (a := 0) (b := 1) (by norm_num),
      TauCeti.Probability.cdf_uniformMeasure (a := 100) (b := 101) (by norm_num)]
    norm_num
  have hqμ_low : bimodalUniformMixture.quantile (1 / 3) ≤ 1 :=
    (Measure.quantile_le_iff bimodalUniformMixture (by norm_num) (by norm_num)).mpr
      (by linarith [hμ1])
  have hqμ_high : 100 < bimodalUniformMixture.quantile (2 / 3) :=
    (Measure.lt_quantile_iff bimodalUniformMixture (by norm_num) (by norm_num)).mpr
      (by linarith [hμ100])
  have hqconv_low : 100 < (bimodalUniformMixture ∗ bimodalUniformMixture).quantile (1 / 3) :=
    (Measure.lt_quantile_iff (bimodalUniformMixture ∗ bimodalUniformMixture)
      (by norm_num) (by norm_num)).mpr
      (by linarith [cdf_self_conv_bimodalUniformMixture_100])
  have hqconv_high : (bimodalUniformMixture ∗ bimodalUniformMixture).quantile (2 / 3) ≤ 102 :=
    (Measure.quantile_le_iff (bimodalUniformMixture ∗ bimodalUniformMixture)
      (by norm_num) (by norm_num)).mpr
      (by linarith [cdf_self_conv_bimodalUniformMixture_102])
  linarith

/-- The bimodal mixture `bimodalUniformMixture` is not log-concave. -/
theorem not_isLogConcaveMeasure_bimodalUniformMixture :
    ¬ MeasureTheory.IsLogConcaveMeasure bimodalUniformMixture := fun hlc ↦
  not_dispersiveLe_self_conv_bimodalUniformMixture (IsLogConcaveMeasure.dispersiveLe_conv_self hlc)

/-- Existence witness showing that log-concavity cannot be omitted from
`IsLogConcaveMeasure.dispersiveLe_conv_right`: there exists a Borel probability measure `μ` on `ℝ`
satisfying `¬ DispersiveLe μ (μ ∗ μ)`. -/
theorem exists_isProbabilityMeasure_not_dispersiveLe_conv_self :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ DispersiveLe μ (μ ∗ μ) :=
  ⟨bimodalUniformMixture, inferInstance, not_dispersiveLe_self_conv_bimodalUniformMixture⟩

end BimodalCounterexample

end ProbabilityTheory

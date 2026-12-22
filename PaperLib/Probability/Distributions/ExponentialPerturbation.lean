module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exponential Perturbation Bounds and Laplace–Kolmogorov Comparison

This module establishes quantitative Kolmogorov–Smirnov stability bounds for positive rescalings
and nonnegative independent additive perturbations of the exponential distribution, together with
a Laplace-transform lower bound on the Kolmogorov–Smirnov distance between nonnegative random
variables, and concrete non-vacuity benchmarks on `ProbabilityTheory.expMeasure 1`:

1. **Scaling perturbation (`kolmogorovSmirnovDist_map_const_mul_expMeasure_le`)**:
   for any nonnegative random variable $X$ and scale factor $r \in (0, 1)$,
   $D_{\mathrm{KS}}(r X, \mathrm{Exp}(\lambda)) \le
     D_{\mathrm{KS}}(X, \mathrm{Exp}(\lambda)) + (1 - r)$,
   via the convexity estimate $e^{-t} - e^{-t/r} \le 1 - r$ for $t \ge 0$.
2. **Additive perturbation (`kolmogorovSmirnovDist_map_add_expMeasure_le`)**:
   for independent nonnegative random variables $X, Y$ with $Y \in L^1(P)$,
   $D_{\mathrm{KS}}(X + Y, \mathrm{Exp}(\lambda)) \le
     D_{\mathrm{KS}}(X, \mathrm{Exp}(\lambda)) + \lambda \mathbb{E}[Y]$,
   by monotonicity on the upper CDF tail and convolution conditioning on the lower CDF tail.
3. **Laplace–Kolmogorov comparison (`abs_integral_exp_neg_sub_le_kolmogorovSmirnovDist`)**:
   for nonnegative random variables $W, Z$ and every $\theta > 0$,
   $|\mathbb{E}[e^{-\theta W}] - \mathbb{E}[e^{-\theta Z}]| \le D_{\mathrm{KS}}(W, Z)$,
   via the layer-cake identity
   $\mathbb{E}[e^{-\theta W}] = 1 - \theta \int_0^\infty e^{-\theta t} (1 - F_W(t))\,dt$.
4. **Concrete benchmarks**: exact KS values and non-vacuous perturbation bounds for
   `expMeasure 1` under scaling by $1 / 2$, deterministic shift by $c \ge 0$, independent
   exponential addition `Exp(1) * Exp(r)`, and Laplace comparison at $\theta = 1$.

## Main declarations

- `ProbabilityTheory.kolmogorovSmirnovDist_map_const_mul_expMeasure_of_pos_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_const_mul_expMeasure_le`:
  scaling perturbation bounds against `expMeasure λ` (`0 < λ`) and `expMeasure 1`.
- `ProbabilityTheory.kolmogorovSmirnovDist_map_add_expMeasure_of_pos_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_add_expMeasure_le`:
  independent additive perturbation bounds against `expMeasure λ` (`0 < λ`) and `expMeasure 1`.
- `ProbabilityTheory.integral_exp_neg_mul_eq_one_sub_setIntegral_Ioi_cdf`,
  `ProbabilityTheory.abs_integral_exp_neg_sub_le_kolmogorovSmirnovDist`:
  exponential Laplace–CDF identity and Laplace–Kolmogorov distance inequality.
- `ProbabilityTheory.kolmogorovSmirnovDist_map_const_mul_half_expMeasure_one`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_add_const_expMeasure_one`,
  `ProbabilityTheory.kolmogorovSmirnovDist_prod_add_expMeasure_one_bounds`,
  `ProbabilityTheory.abs_integral_exp_neg_sub_expMeasure_one_half`:
  concrete non-vacuity and sharpness benchmarks on `expMeasure 1`.

## References

* Sichen Wang, Zhipeng Lu, *On Completion Times under Memoryless Catastrophe*, arXiv:2609.16566
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Scaling Perturbation for Exponential Approximations -/

section ScalingPerturbation

private lemma cdf_map_const_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    cdf (P.map (fun ω ↦ r * X ω)) t = cdf (P.map X) (t / r) := by
  have hrX : AEMeasurable (fun ω ↦ r * X ω) P :=
    (measurable_const_mul r).aemeasurable.comp_aemeasurable hX
  rw [Measure.cdf_map P (fun ω ↦ r * X ω) hrX t, Measure.cdf_map P X hX (t / r)]
  congr 1
  ext ω
  simp only [mem_preimage, mem_Iic]
  exact ⟨fun h ↦ (le_div_iff₀' hr).mpr h, fun h ↦ (le_div_iff₀' hr).mp h⟩

private lemma cdf_expMeasure_div_sub_cdf_expMeasure_le {lam r t : ℝ} (hlam : 0 < lam)
    (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 ≤ t) :
    0 ≤ cdf (expMeasure lam) (t / r) - cdf (expMeasure lam) t ∧
      cdf (expMeasure lam) (t / r) - cdf (expMeasure lam) t ≤ 1 - r := by
  have htr : 0 ≤ t / r := div_nonneg ht hr0.le
  rw [cdf_expMeasure_eq hlam (t / r), cdf_expMeasure_eq hlam t, ite_eq_left htr, ite_eq_left ht]
  have hdiff : (1 - Real.exp (-(lam * (t / r)))) - (1 - Real.exp (-(lam * t))) =
      Real.exp (-(lam * t)) - Real.exp (-(lam * (t / r))) := by ring
  rw [hdiff]
  have hle_tr : t ≤ t / r := (le_div_iff₀ hr0).mpr (mul_le_of_le_one_right ht hr1.le)
  have hle_exp : Real.exp (-(lam * (t / r))) ≤ Real.exp (-(lam * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hle_tr hlam.le))
  have hconv := convexOn_exp.2 (Set.mem_univ (-(lam * (t / r)))) (Set.mem_univ (0 : ℝ))
    hr0.le (sub_nonneg.mpr hr1.le) (by ring : r + (1 - r) = 1)
  have harg : r • (-(lam * (t / r))) + (1 - r) • (0 : ℝ) = -(lam * t) := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [hr0.ne']
  rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have hr_mul : r * Real.exp (-(lam * (t / r))) ≤ Real.exp (-(lam * (t / r))) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hr1.le
  exact ⟨sub_nonneg.mpr hle_exp, by linarith⟩

/-- Positive scaling perturbation bound against an exponential distribution of positive rate `lam`:
for any almost-everywhere nonnegative random variable `X` and `r ∈ (0, 1)`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ r * X ω)) (expMeasure lam) ≤
  kolmogorovSmirnovDist (P.map X) (expMeasure lam) + (1 - r)`. -/
theorem kolmogorovSmirnovDist_map_const_mul_expMeasure_of_pos_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r) (hr1 : r < 1) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ r * X ω)) (expMeasure lam) ≤
      kolmogorovSmirnovDist (P.map X) (expMeasure lam) + (1 - r) := by
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  rw [cdf_map_const_mul_eq hX hr0 t]
  rcases lt_or_ge t 0 with ht | ht
  · have htr : t / r < 0 := div_neg_of_neg_of_pos ht hr0
    have hnull : P (X ⁻¹' Set.Iic (t / r)) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr
        (hX_nn.mono fun ω hω hle ↦ not_le_of_gt htr (hω.trans hle))
    have hcdf_X : cdf (P.map X) (t / r) = 0 := by
      rw [Measure.cdf_map P X hX (t / r), measureReal_def, hnull, ENNReal.toReal_zero]
    have hcdf_E : cdf (expMeasure lam) t = 0 := by
      rw [cdf_expMeasure_eq hlam t, ite_eq_right (not_le_of_gt ht)]
    rw [hcdf_X, hcdf_E, sub_zero, abs_zero]
    linarith [kolmogorovSmirnovDist_nonneg (P.map X) (expMeasure lam)]
  · obtain ⟨h0, h1⟩ := cdf_expMeasure_div_sub_cdf_expMeasure_le hlam hr0 hr1 ht
    calc |cdf (P.map X) (t / r) - cdf (expMeasure lam) t|
        ≤ |cdf (P.map X) (t / r) - cdf (expMeasure lam) (t / r)| +
            |cdf (expMeasure lam) (t / r) - cdf (expMeasure lam) t| := abs_sub_le _ _ _
      _ ≤ kolmogorovSmirnovDist (P.map X) (expMeasure lam) + (1 - r) := by
          gcongr
          · exact abs_cdf_sub_le_kolmogorovSmirnovDist (P.map X) (expMeasure lam) (t / r)
          · rwa [abs_of_nonneg h0]

/-- Scaling perturbation bound for the standard exponential law `expMeasure 1`: for any
almost-everywhere nonnegative random variable `X` and `r ∈ (0, 1)`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ r * X ω)) (expMeasure 1) ≤
  kolmogorovSmirnovDist (P.map X) (expMeasure 1) + (1 - r)`. -/
theorem kolmogorovSmirnovDist_map_const_mul_expMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ r * X ω)) (expMeasure 1) ≤
      kolmogorovSmirnovDist (P.map X) (expMeasure 1) + (1 - r) :=
  kolmogorovSmirnovDist_map_const_mul_expMeasure_of_pos_le hX hX_nn one_pos hr0 hr1

end ScalingPerturbation

/-! ### Independent Additive Perturbation for Exponential Approximations -/

section AdditivePerturbation

private lemma cdf_expMeasure_sub_cdf_map_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    {lam t y : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    cdf (expMeasure lam) t - cdf (P.map X) (t - y) ≤
      kolmogorovSmirnovDist (P.map X) (expMeasure lam) + lam * y := by
  have hks_nonneg : 0 ≤ kolmogorovSmirnovDist (P.map X) (expMeasure lam) :=
    kolmogorovSmirnovDist_nonneg _ _
  rw [cdf_expMeasure_eq hlam t, ite_eq_left ht]
  by_cases hyt : y ≤ t
  · have hty : 0 ≤ t - y := sub_nonneg.mpr hyt
    have hks : (1 - Real.exp (-(lam * (t - y)))) - cdf (P.map X) (t - y) ≤
        kolmogorovSmirnovDist (P.map X) (expMeasure lam) := by
      have h := abs_le.mp (abs_cdf_sub_le_kolmogorovSmirnovDist (P.map X) (expMeasure lam) (t - y))
      rw [cdf_expMeasure_eq hlam (t - y), ite_eq_left hty] at h
      linarith [h.1]
    have hexp : Real.exp (-(lam * (t - y))) - Real.exp (-(lam * t)) ≤ lam * y := by
      have hfactor : Real.exp (-(lam * (t - y))) - Real.exp (-(lam * t)) =
          Real.exp (-(lam * (t - y))) * (1 - Real.exp (-(lam * y))) := by
        rw [mul_sub (Real.exp _), mul_one, ← Real.exp_add,
          show -(lam * (t - y)) + -(lam * y) = -(lam * t) by ring]
      have hle1 : Real.exp (-(lam * (t - y))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hty))
      have h1exp : 1 - Real.exp (-(lam * y)) ≤ lam * y := by
        linarith [Real.add_one_le_exp (-(lam * y))]
      have hnn : 0 ≤ 1 - Real.exp (-(lam * y)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hy)))
      calc Real.exp (-(lam * (t - y))) - Real.exp (-(lam * t))
          = Real.exp (-(lam * (t - y))) * (1 - Real.exp (-(lam * y))) := hfactor
        _ ≤ 1 * (1 - Real.exp (-(lam * y))) := mul_le_mul_of_nonneg_right hle1 hnn
        _ ≤ lam * y := by linarith
    linarith
  · have hcdf_nonneg : 0 ≤ cdf (P.map X) (t - y) := cdf_nonneg _ _
    have h1exp : 1 - Real.exp (-(lam * t)) ≤ lam * t := by
      linarith [Real.add_one_le_exp (-(lam * t))]
    have hty_lt : t ≤ y := le_of_not_ge hyt
    have hlam_ty : lam * t ≤ lam * y := mul_le_mul_of_nonneg_left hty_lt hlam.le
    linarith

/-- Independent additive perturbation bound against an exponential distribution of positive rate
`lam`: if `X` and `Y` are independent, almost-everywhere nonnegative, and `Y` is integrable, then
`kolmogorovSmirnovDist (P.map (fun ω ↦ X ω + Y ω)) (expMeasure lam) ≤
  kolmogorovSmirnovDist (P.map X) (expMeasure lam) + lam * ∫ ω, Y ω ∂P`. -/
theorem kolmogorovSmirnovDist_map_add_expMeasure_of_pos_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hX_nn : 0 ≤ᵐ[P] X) (hY_nn : 0 ≤ᵐ[P] Y)
    (hind : IndepFun X Y P) (hY_int : Integrable Y P) {lam : ℝ} (hlam : 0 < lam) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ X ω + Y ω)) (expMeasure lam) ≤
      kolmogorovSmirnovDist (P.map X) (expMeasure lam) + lam * ∫ ω, Y ω ∂P := by
  have hXY : AEMeasurable (fun ω ↦ X ω + Y ω) P := hX.add hY
  have hY_int_nonneg : 0 ≤ ∫ ω, Y ω ∂P := integral_nonneg_of_ae hY_nn
  have hks_nonneg : 0 ≤ kolmogorovSmirnovDist (P.map X) (expMeasure lam) :=
    kolmogorovSmirnovDist_nonneg _ _
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hmono : P ((fun ω ↦ X ω + Y ω) ⁻¹' Set.Iic t) ≤ P (X ⁻¹' Set.Iic t) := by
      refine measure_mono_ae ?_
      filter_upwards [hY_nn] with ω hω hle
      exact (le_add_of_nonneg_right hω).trans hle
    have hcdf_le : cdf (P.map (fun ω ↦ X ω + Y ω)) t ≤ cdf (P.map X) t := by
      rw [Measure.cdf_map P (fun ω ↦ X ω + Y ω) hXY t, Measure.cdf_map P X hX t,
        measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hmono
    have hks_t := (abs_le.mp (abs_cdf_sub_le_kolmogorovSmirnovDist (P.map X) (expMeasure lam) t)).2
    have hlam_int : 0 ≤ lam * ∫ ω, Y ω ∂P := mul_nonneg hlam.le hY_int_nonneg
    linarith
  · rcases lt_or_ge t 0 with ht | ht
    · have hXY_nn : 0 ≤ᵐ[P] fun ω ↦ X ω + Y ω := by
        filter_upwards [hX_nn, hY_nn] with ω hx hy
        exact add_nonneg hx hy
      have hnull : P ((fun ω ↦ X ω + Y ω) ⁻¹' Set.Iic t) = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr
          (hXY_nn.mono fun ω hω hle ↦ not_le_of_gt ht (hω.trans hle))
      have hcdf_XY : cdf (P.map (fun ω ↦ X ω + Y ω)) t = 0 := by
        rw [Measure.cdf_map P (fun ω ↦ X ω + Y ω) hXY t, measureReal_def, hnull,
          ENNReal.toReal_zero]
      have hcdf_E : cdf (expMeasure lam) t = 0 := by
        rw [cdf_expMeasure_eq hlam t, ite_eq_right (not_le_of_gt ht)]
      rw [hcdf_XY, hcdf_E, sub_self]
      linarith [mul_nonneg hlam.le hY_int_nonneg]
    · have hmap_conv : P.map (fun ω ↦ X ω + Y ω) = (P.map Y) ∗ (P.map X) := by
        have hcomm : (fun ω ↦ X ω + Y ω) = Y + X := funext fun ω ↦ add_comm (X ω) (Y ω)
        rw [hcomm]
        exact hind.symm.map_add_eq_map_conv_map₀ hY hX
      have hmeas_cdf : Measurable (fun y : ℝ ↦ cdf (P.map X) (t - y)) :=
        (monotone_cdf (P.map X)).measurable.comp (measurable_const.sub measurable_id)
      have hconv_eq : cdf (P.map (fun ω ↦ X ω + Y ω)) t = ∫ ω, cdf (P.map X) (t - Y ω) ∂P := by
        rw [hmap_conv, Measure.cdf_conv (P.map Y) (P.map X) t,
          integral_map hY hmeas_cdf.aestronglyMeasurable]
      have hcomp_int : Integrable (fun ω ↦ cdf (P.map X) (t - Y ω)) P := by
        refine (integrable_const (1 : ℝ)).mono'
          (hmeas_cdf.comp_aemeasurable hY).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _
      have hdiff_int : Integrable (fun ω ↦ cdf (expMeasure lam) t - cdf (P.map X) (t - Y ω)) P :=
        (integrable_const _).sub hcomp_int
      have hrhs_int : Integrable
          (fun ω ↦ kolmogorovSmirnovDist (P.map X) (expMeasure lam) + lam * Y ω) P :=
        (integrable_const _).add (hY_int.const_mul lam)
      have hae_le : ∀ᵐ ω ∂P,
          cdf (expMeasure lam) t - cdf (P.map X) (t - Y ω) ≤
            kolmogorovSmirnovDist (P.map X) (expMeasure lam) + lam * Y ω := by
        filter_upwards [hY_nn] with ω hy
        exact cdf_expMeasure_sub_cdf_map_le hlam ht hy
      have hint_le := integral_mono_ae hdiff_int hrhs_int hae_le
      have hleft_eq : ∫ ω, (cdf (expMeasure lam) t - cdf (P.map X) (t - Y ω)) ∂P =
          cdf (expMeasure lam) t - cdf (P.map (fun ω ↦ X ω + Y ω)) t := by
        rw [integral_sub (integrable_const _) hcomp_int, integral_const, probReal_univ, one_smul,
          hconv_eq]
      have hright_eq : ∫ ω, (kolmogorovSmirnovDist (P.map X) (expMeasure lam) + lam * Y ω) ∂P =
          kolmogorovSmirnovDist (P.map X) (expMeasure lam) + lam * ∫ ω, Y ω ∂P := by
        rw [integral_add (integrable_const _) (hY_int.const_mul lam), integral_const, probReal_univ,
          one_smul, integral_const_mul]
      linarith

/-- Independent additive perturbation bound for the standard exponential law `expMeasure 1`: if
`X` and `Y` are independent, almost-everywhere nonnegative, and `Y` is integrable, then
`kolmogorovSmirnovDist (P.map (fun ω ↦ X ω + Y ω)) (expMeasure 1) ≤
  kolmogorovSmirnovDist (P.map X) (expMeasure 1) + ∫ ω, Y ω ∂P`. -/
theorem kolmogorovSmirnovDist_map_add_expMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hX_nn : 0 ≤ᵐ[P] X) (hY_nn : 0 ≤ᵐ[P] Y)
    (hind : IndepFun X Y P) (hY_int : Integrable Y P) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ X ω + Y ω)) (expMeasure 1) ≤
      kolmogorovSmirnovDist (P.map X) (expMeasure 1) + ∫ ω, Y ω ∂P := by
  simpa only [one_mul] using
    kolmogorovSmirnovDist_map_add_expMeasure_of_pos_le hX hY hX_nn hY_nn hind hY_int one_pos

end AdditivePerturbation

/-! ### Laplace-Transform Distance Bound via Kolmogorov–Smirnov Distance -/

section LaplaceComparison

private lemma integrable_exp_neg_mul_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hW_nn : 0 ≤ᵐ[P] W) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun ω ↦ Real.exp (-θ * W ω)) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (-θ * W ω)) P :=
    ((Real.continuous_exp.measurable.comp (measurable_const_mul (-θ))).comp_aemeasurable
      hW).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hm ?_
  filter_upwards [hW_nn] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hω

private lemma integrableOn_one_sub_cdf_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun t : ℝ ↦ (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t))) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ θ * Real.exp (-θ * t)) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-θ * t)) (Set.Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0
    exact h0.const_mul θ
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t)))
      (volume.restrict (Set.Ioi 0)) := by
    have h1 : Measurable (fun t : ℝ ↦ 1 - cdf (P.map W) t) :=
      measurable_const.sub (monotone_cdf (P.map W)).measurable
    have h2 : Measurable (fun t : ℝ ↦ θ * Real.exp (-θ * t)) := by fun_prop
    exact (h1.mul h2).aestronglyMeasurable
  refine hdom.mono' hm (ae_of_all _ fun t ↦ ?_)
  have h01 : 0 ≤ 1 - cdf (P.map W) t := sub_nonneg.mpr (cdf_le_one _ t)
  have hle1 : 1 - cdf (P.map W) t ≤ 1 := sub_le_self 1 (cdf_nonneg _ t)
  have hg : 0 ≤ θ * Real.exp (-θ * t) := mul_nonneg hθ.le (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg h01 hg)]
  exact mul_le_of_le_one_left hg hle1

/-- Layer-cake Laplace–CDF identity for an almost-everywhere nonnegative random variable `W`:
for every `θ > 0`,
`∫ ω, Real.exp (-θ * W ω) ∂P =
  1 - ∫ t in Set.Ioi 0, (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t))`. -/
theorem integral_exp_neg_mul_eq_one_sub_setIntegral_Ioi_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hW_nn : 0 ≤ᵐ[P] W) {θ : ℝ} (hθ : 0 < θ) :
    ∫ ω, Real.exp (-θ * W ω) ∂P =
      1 - ∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t)) := by
  have hW_int := integrable_exp_neg_mul_of_ae_nonneg hW hW_nn hθ
  have hsub_int : Integrable (fun ω ↦ 1 - Real.exp (-θ * W ω)) P :=
    (integrable_const 1).sub hW_int
  have hsub_nn : 0 ≤ᵐ[P] fun ω ↦ 1 - Real.exp (-θ * W ω) := by
    filter_upwards [hW_nn] with ω hω
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hω))
  have hlhs_int : ∫ ω, (1 - Real.exp (-θ * W ω)) ∂P = 1 - ∫ ω, Real.exp (-θ * W ω) ∂P := by
    rw [integral_sub (integrable_const 1) hW_int, integral_const, probReal_univ, one_smul]
  have hlhs_lin : ENNReal.ofReal (1 - ∫ ω, Real.exp (-θ * W ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-θ * W ω)) ∂P := by
    rw [← hlhs_int, ← ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn]
  have hg_int : ∀ t > 0, IntervalIntegrable (fun u : ℝ ↦ θ * Real.exp (-θ * u)) volume 0 t :=
    fun t _ ↦ (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hg_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), 0 ≤ θ * Real.exp (-θ * t) :=
    ae_of_all _ fun t ↦ mul_nonneg hθ.le (Real.exp_pos _).le
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P hW_nn hW hg_int hg_nn
  have hinterval : ∀ᵐ ω ∂P,
      ENNReal.ofReal (∫ t in (0 : ℝ)..W ω, θ * Real.exp (-θ * t)) =
        ENNReal.ofReal (1 - Real.exp (-θ * W ω)) := by
    filter_upwards [hW_nn] with ω hω
    congr 1
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (W ω),
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-(θ * u))) (θ * Real.exp (-θ * x)) x := by
      intro x _
      simpa only [neg_mul] using (hasDerivAt_neg_exp_mul_exp (r := θ) (x := x))
    have hcont : IntervalIntegrable (fun u : ℝ ↦ θ * Real.exp (-θ * u)) volume 0 (W ω) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (W ω)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp only [mul_zero, neg_zero, Real.exp_zero, neg_mul]
    ring
  rw [lintegral_congr_ae hinterval, ← hlhs_lin] at hlayer
  have hrhs_lin :
      ∫⁻ t in Set.Ioi (0 : ℝ), P {a : Ω | t < W a} * ENNReal.ofReal (θ * Real.exp (-θ * t)) =
      ENNReal.ofReal
        (∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t))) := by
    have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ),
        P {a : Ω | t < W a} * ENNReal.ofReal (θ * Real.exp (-θ * t)) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hset : {a : Ω | t < W a} = W ⁻¹' Set.Ioi t := rfl
      have hmeas_eq : P {a : Ω | t < W a} = ENNReal.ofReal (1 - cdf (P.map W) t) := by
        rw [hset, ← Measure.map_apply_of_aemeasurable hW measurableSet_Ioi,
          ← Measure.measureReal_Ioi_eq_one_sub_cdf (P.map W) t, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hmeas_eq, ← ENNReal.ofReal_mul (sub_nonneg.mpr (cdf_le_one _ t))]
    have hrhs_int := integrableOn_one_sub_cdf_mul_exp P W hθ
    have hrhs_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
        fun t : ℝ ↦ (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t)) :=
      ae_of_all _ fun t ↦ mul_nonneg (sub_nonneg.mpr (cdf_le_one _ t))
        (mul_nonneg hθ.le (Real.exp_pos _).le)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn]
  rw [hrhs_lin] at hlayer
  have hlhs_nonneg : 0 ≤ 1 - ∫ ω, Real.exp (-θ * W ω) ∂P := by
    rw [← hlhs_int]
    exact integral_nonneg_of_ae hsub_nn
  have hrhs_nonneg :
      0 ≤ ∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t)) :=
    integral_nonneg_of_ae (ae_of_all _ fun t ↦
      mul_nonneg (sub_nonneg.mpr (cdf_le_one _ t)) (mul_nonneg hθ.le (Real.exp_pos _).le))
  have heq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nonneg hrhs_nonneg).mp hlayer
  linarith

/-- Laplace-transform distance bound: for any two almost-everywhere nonnegative random variables `W`
and `Z` on probability spaces `(Ω, P)` and `(Ω', P')` and any `θ > 0`,
`|∫ ω, Real.exp (-θ * W ω) ∂P - ∫ ω', Real.exp (-θ * Z ω') ∂P'| ≤
  kolmogorovSmirnovDist (P.map W) (P'.map Z)`. -/
theorem abs_integral_exp_neg_sub_le_kolmogorovSmirnovDist {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {W : Ω → ℝ} {Z : Ω' → ℝ}
    (hW : AEMeasurable W P) (hZ : AEMeasurable Z P') (hW_nn : 0 ≤ᵐ[P] W) (hZ_nn : 0 ≤ᵐ[P'] Z)
    {θ : ℝ} (hθ : 0 < θ) :
    |∫ ω, Real.exp (-θ * W ω) ∂P - ∫ ω', Real.exp (-θ * Z ω') ∂P'| ≤
      kolmogorovSmirnovDist (P.map W) (P'.map Z) := by
  rw [integral_exp_neg_mul_eq_one_sub_setIntegral_Ioi_cdf hW hW_nn hθ,
    integral_exp_neg_mul_eq_one_sub_setIntegral_Ioi_cdf hZ hZ_nn hθ]
  have hsub_eq :
      (1 - ∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t))) -
        (1 - ∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t))) =
        ∫ t in Set.Ioi (0 : ℝ),
          (cdf (P.map W) t - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t)) := by
    have h1 := integrableOn_one_sub_cdf_mul_exp P W hθ
    have h2 := integrableOn_one_sub_cdf_mul_exp P' Z hθ
    rw [show (1 - ∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t))) -
        (1 - ∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t))) =
        (∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t))) -
        (∫ t in Set.Ioi (0 : ℝ), (1 - cdf (P.map W) t) * (θ * Real.exp (-θ * t))) by ring]
    rw [← integral_sub h2 h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [hsub_eq]
  have hdiff_int : IntegrableOn
      (fun t : ℝ ↦ (cdf (P.map W) t - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t)))
      (Set.Ioi 0) := by
    have h1 := integrableOn_one_sub_cdf_mul_exp P W hθ
    have h2 := integrableOn_one_sub_cdf_mul_exp P' Z hθ
    refine (h2.sub h1).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hdom : IntegrableOn
      (fun t : ℝ ↦ kolmogorovSmirnovDist (P.map W) (P'.map Z) * (θ * Real.exp (-θ * t)))
      (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-θ * t)) (Set.Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0
    exact (h0.const_mul θ).const_mul _
  have hnorm_le :
      ‖∫ t in Set.Ioi (0 : ℝ), (cdf (P.map W) t - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t))‖ ≤
        ∫ t in Set.Ioi (0 : ℝ),
          ‖(cdf (P.map W) t - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t))‖ :=
    norm_integral_le_integral_norm _
  have hmono :
      ∫ t in Set.Ioi (0 : ℝ), ‖(cdf (P.map W) t - cdf (P'.map Z) t) * (θ * Real.exp (-θ * t))‖ ≤
        ∫ t in Set.Ioi (0 : ℝ),
          kolmogorovSmirnovDist (P.map W) (P'.map Z) * (θ * Real.exp (-θ * t)) := by
    refine integral_mono hdiff_int.norm hdom fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hθ.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      (abs_cdf_sub_le_kolmogorovSmirnovDist (P.map W) (P'.map Z) t)
      (mul_nonneg hθ.le (Real.exp_pos _).le)
  have heval :
      ∫ t in Set.Ioi (0 : ℝ),
          kolmogorovSmirnovDist (P.map W) (P'.map Z) * (θ * Real.exp (-θ * t)) =
        kolmogorovSmirnovDist (P.map W) (P'.map Z) := by
    rw [integral_const_mul, integral_const_mul]
    have hexp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-θ * t) = θ⁻¹ := by
      simpa only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] using
        integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0
    rw [hexp, mul_inv_cancel₀ hθ.ne', mul_one]
  simpa only [Real.norm_eq_abs] using hnorm_le.trans (hmono.trans_eq heval)

end LaplaceComparison

/-! ### Concrete Benchmarks on `expMeasure 1` -/

section Benchmarks

/-- Concrete scaling benchmark: pushing `expMeasure 1` forward by `x ↦ (1 / 2) * x` yields exact
Kolmogorov–Smirnov distance `1 / 4` from `expMeasure 1`, strictly inside the scaling upper bound
`1 - 1 / 2 = 1 / 2`. -/
theorem kolmogorovSmirnovDist_map_const_mul_half_expMeasure_one :
    kolmogorovSmirnovDist ((expMeasure 1).map (fun x : ℝ ↦ (1 / 2 : ℝ) * x)) (expMeasure 1) =
        1 / 4 ∧
      kolmogorovSmirnovDist ((expMeasure 1).map (fun x : ℝ ↦ (1 / 2 : ℝ) * x)) (expMeasure 1) ≤
        1 - 1 / 2 := by
  have hexp1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hupper := kolmogorovSmirnovDist_map_const_mul_expMeasure_le (P := expMeasure 1)
    (X := id) measurable_id.aemeasurable
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [Measure.map_id, kolmogorovSmirnovDist_self, zero_add] at hupper
  refine ⟨?_, hupper⟩
  have hmap : (expMeasure 1).map (fun x : ℝ ↦ (1 / 2 : ℝ) * x) = expMeasure 2 := by
    simp [one_div]
  rw [hmap]
  refine le_antisymm ?_ ?_
  · rw [kolmogorovSmirnovDist_le_iff]
    intro t
    by_cases ht : 0 ≤ t
    · rw [cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 2) t, cdf_expMeasure_eq one_pos t,
        ite_eq_left ht, ite_eq_left ht]
      have hsq : Real.exp (-t) - Real.exp (-(2 * t)) =
          1 / 4 - (Real.exp (-t) - 1 / 2) ^ 2 := by
        have h2 : Real.exp (-(2 * t)) = (Real.exp (-t)) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
        rw [h2]
        ring
      have hnn : 0 ≤ Real.exp (-t) - Real.exp (-(2 * t)) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
      rw [one_mul, show (1 - Real.exp (-(2 * t))) - (1 - Real.exp (-t)) =
          Real.exp (-t) - Real.exp (-(2 * t)) by ring, abs_of_nonneg hnn, hsq]
      linarith [sq_nonneg (Real.exp (-t) - 1 / 2)]
    · rw [cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 2) t, cdf_expMeasure_eq one_pos t,
        ite_eq_right ht, ite_eq_right ht]
      norm_num
  · have hle := abs_cdf_sub_le_kolmogorovSmirnovDist (expMeasure 2) (expMeasure 1) (Real.log 2)
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 2) (Real.log 2),
      cdf_expMeasure_eq one_pos (Real.log 2), ite_eq_left hlog_nn, ite_eq_left hlog_nn] at hle
    have h1 : Real.exp (-(1 * Real.log 2)) = 1 / 2 := by
      rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have h2 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      norm_num
    rw [h1, h2] at hle
    norm_num at hle
    exact hle

/-- Concrete additive-shift benchmark: shifting `expMeasure 1` by a nonnegative constant `c ≥ 0`
gives exact Kolmogorov–Smirnov distance `1 - Real.exp (-c)`, bounded above by the additive
perturbation bound `c`. -/
theorem kolmogorovSmirnovDist_map_add_const_expMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    kolmogorovSmirnovDist ((expMeasure 1).map (fun x : ℝ ↦ x + c)) (expMeasure 1) =
        1 - Real.exp (-c) ∧
      kolmogorovSmirnovDist ((expMeasure 1).map (fun x : ℝ ↦ x + c)) (expMeasure 1) ≤ c := by
  have hexp1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hind : IndepFun (id : ℝ → ℝ) (fun _ : ℝ ↦ c) (expMeasure 1) :=
    indepFun_const_right id c
  have hupper := kolmogorovSmirnovDist_map_add_expMeasure_le (P := expMeasure 1)
    measurable_id.aemeasurable measurable_const.aemeasurable
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le)
    (ae_of_all _ fun _ ↦ hc) hind (integrable_const c)
  have hupper' :
      kolmogorovSmirnovDist ((expMeasure 1).map (fun x : ℝ ↦ x + c)) (expMeasure 1) ≤ c := by
    simpa [Measure.map_id, kolmogorovSmirnovDist_self, integral_const, probReal_univ] using hupper
  refine ⟨?_, hupper'⟩
  have hcdf_shift (t : ℝ) :
      cdf ((expMeasure 1).map (fun x : ℝ ↦ x + c)) t = cdf (expMeasure 1) (t - c) := by
    rw [Measure.cdf_map (expMeasure 1) (fun x : ℝ ↦ x + c)
      (measurable_id.add_const c).aemeasurable t, cdf_eq_real]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iic]
    exact le_sub_iff_add_le.symm
  refine le_antisymm ?_ ?_
  · rw [kolmogorovSmirnovDist_le_iff]
    intro t
    rw [hcdf_shift t]
    rcases lt_or_ge t 0 with ht0 | ht0
    · have htc : t - c < 0 := by linarith
      rw [cdf_expMeasure_eq one_pos (t - c), cdf_expMeasure_eq one_pos t,
        ite_eq_right (not_le_of_gt htc), ite_eq_right (not_le_of_gt ht0), sub_self, abs_zero]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc))
    · rcases lt_or_ge t c with htc | htc
      · have htc' : ¬ 0 ≤ t - c := not_le.mpr (sub_neg.mpr htc)
        rw [cdf_expMeasure_eq one_pos (t - c), cdf_expMeasure_eq one_pos t,
          ite_eq_right htc', ite_eq_left ht0, zero_sub, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
        linarith [Real.exp_le_exp.mpr (show -c ≤ -(1 * t) by linarith)]
      · have htc' : 0 ≤ t - c := sub_nonneg.mpr htc
        rw [cdf_expMeasure_eq one_pos (t - c), cdf_expMeasure_eq one_pos t,
          ite_eq_left htc', ite_eq_left ht0]
        have hnn : 0 ≤ Real.exp (-(t - c)) - Real.exp (-t) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        rw [one_mul, one_mul, show (1 - Real.exp (-(t - c))) - (1 - Real.exp (-t)) =
            -(Real.exp (-(t - c)) - Real.exp (-t)) by ring, abs_neg, abs_of_nonneg hnn]
        have hfac : Real.exp (-(t - c)) - Real.exp (-t) =
            Real.exp (-(t - c)) * (1 - Real.exp (-c)) := by
          rw [mul_sub (Real.exp _), mul_one, ← Real.exp_add, show -(t - c) + -c = -t by ring]
        rw [hfac]
        exact mul_le_of_le_one_left
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr htc'))
  · have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      ((expMeasure 1).map (fun x : ℝ ↦ x + c)) (expMeasure 1) c
    rw [hcdf_shift c, cdf_expMeasure_eq one_pos (c - c), cdf_expMeasure_eq one_pos c,
      sub_self, ite_eq_left le_rfl, ite_eq_left hc, mul_zero, neg_zero, Real.exp_zero,
      sub_self, zero_sub, abs_neg, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)))] at hle
    exact hle

/-- Genuine stochastic additive perturbation benchmark: adding an independent `expMeasure r`
variable (`0 < r`) to `expMeasure 1` yields a strictly positive Kolmogorov–Smirnov distance from
`expMeasure 1` bounded above by `r⁻¹ = ∫ y, y ∂(expMeasure r)`. -/
theorem kolmogorovSmirnovDist_prod_add_expMeasure_one_bounds {r : ℝ} (hr : 0 < r) :
    0 < kolmogorovSmirnovDist
        (((expMeasure 1).prod (expMeasure r)).map (fun p : ℝ × ℝ ↦ p.1 + p.2))
        (expMeasure 1) ∧
      kolmogorovSmirnovDist
        (((expMeasure 1).prod (expMeasure r)).map (fun p : ℝ × ℝ ↦ p.1 + p.2))
        (expMeasure 1) ≤ r⁻¹ := by
  have hexp1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hexpr : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let P : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure r)
  have hmap1 : P.map Prod.fst = expMeasure 1 := by simp [P, Measure.map_fst_prod]
  have hmap2 : P.map Prod.snd = expMeasure r := by simp [P, Measure.map_snd_prod]
  have hx_nn : 0 ≤ᵐ[P] Prod.fst := by
    have h1 : ∀ᵐ x ∂expMeasure 1, 0 ≤ x :=
      (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
    exact (Measure.quasiMeasurePreserving_fst.ae h1).mono fun _ hx ↦ hx
  have hy_nn : 0 ≤ᵐ[P] Prod.snd := by
    have h2 : ∀ᵐ y ∂expMeasure r, 0 ≤ y :=
      (TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hy ↦ hy.le
    exact (Measure.quasiMeasurePreserving_snd.ae h2).mono fun _ hy ↦ hy
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hy_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) P := by
    have hid : Integrable (fun x : ℝ ↦ x) (P.map Prod.snd) := by
      rw [hmap2]
      simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1
    exact hid.comp_measurable measurable_snd
  have hupper := kolmogorovSmirnovDist_map_add_expMeasure_le
    measurable_fst.aemeasurable measurable_snd.aemeasurable hx_nn hy_nn hind hy_int
  rw [hmap1, kolmogorovSmirnovDist_self, zero_add] at hupper
  have hint_snd : ∫ p : ℝ × ℝ, p.2 ∂P = r⁻¹ := by
    have heq := integral_map (μ := P) (φ := Prod.snd) (f := fun y : ℝ ↦ y)
      measurable_snd.aemeasurable measurable_id.aestronglyMeasurable
    rw [← heq, hmap2]
    exact TauCeti.Probability.integral_id_expMeasure hr
  rw [hint_snd] at hupper
  refine ⟨?_, hupper⟩
  have hle_at_one :
      cdf (P.map (fun p : ℝ × ℝ ↦ p.1 + p.2)) 1 < cdf (expMeasure 1) 1 := by
    have hsub : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic 1) ≤ᵐ[P]
        (Set.Iic (1 : ℝ) ×ˢ Set.Iic (1 : ℝ)) := by
      filter_upwards [hx_nn, hy_nn] with p hx hy hp
      dsimp only [Pi.zero_apply] at hx hy
      simp only [mem_preimage, mem_Iic, mem_prod] at hp ⊢
      exact ⟨by linarith, by linarith⟩
    have hmeas_le :
        P.real ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic 1) ≤
          P.real (Set.Iic (1 : ℝ) ×ˢ Set.Iic (1 : ℝ)) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    have hprod_eval : P.real (Set.Iic (1 : ℝ) ×ˢ Set.Iic (1 : ℝ)) =
        cdf (expMeasure 1) 1 * cdf (expMeasure r) 1 := by
      rw [measureReal_prod_prod, cdf_eq_real, cdf_eq_real]
    have hcdf1_pos : 0 < cdf (expMeasure 1) 1 := by
      rw [cdf_expMeasure_eq one_pos 1, ite_eq_left zero_le_one]
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 * (1 : ℝ)) < 0)]
    have hcdfr_lt : cdf (expMeasure r) 1 < 1 := by
      rw [cdf_expMeasure_eq hr 1, ite_eq_left zero_le_one]
      linarith [Real.exp_pos (-(r * 1))]
    calc cdf (P.map (fun p : ℝ × ℝ ↦ p.1 + p.2)) 1
        = P.real ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic 1) :=
          Measure.cdf_map P (fun p : ℝ × ℝ ↦ p.1 + p.2)
            (measurable_fst.add measurable_snd).aemeasurable 1
      _ ≤ cdf (expMeasure 1) 1 * cdf (expMeasure r) 1 := hprod_eval ▸ hmeas_le
      _ < cdf (expMeasure 1) 1 * 1 := mul_lt_mul_of_pos_left hcdfr_lt hcdf1_pos
      _ = cdf (expMeasure 1) 1 := mul_one _
  have hks_at_one := abs_cdf_sub_le_kolmogorovSmirnovDist
    (P.map (fun p : ℝ × ℝ ↦ p.1 + p.2)) (expMeasure 1) 1
  exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hle_at_one.ne)) hks_at_one

/-- Concrete Laplace–Kolmogorov benchmark: at `θ = 1`, comparing `W ~ expMeasure 1` with its
half-scaling `Z = (1 / 2) * W` yields exact Laplace gap `1 / 6` bounded above by the exact
Kolmogorov–Smirnov distance `1 / 4`. -/
theorem abs_integral_exp_neg_sub_expMeasure_one_half :
    |∫ x, Real.exp (-(1 : ℝ) * x) ∂expMeasure 1 -
        ∫ x, Real.exp (-(1 : ℝ) * ((1 / 2 : ℝ) * x)) ∂expMeasure 1| = 1 / 6 ∧
      |∫ x, Real.exp (-(1 : ℝ) * x) ∂expMeasure 1 -
          ∫ x, Real.exp (-(1 : ℝ) * ((1 / 2 : ℝ) * x)) ∂expMeasure 1| ≤
        kolmogorovSmirnovDist (expMeasure 1)
          ((expMeasure 1).map (fun x : ℝ ↦ (1 / 2 : ℝ) * x)) := by
  have hexp1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hx_nn : 0 ≤ᵐ[expMeasure 1] (id : ℝ → ℝ) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  have hz_nn : 0 ≤ᵐ[expMeasure 1] fun x : ℝ ↦ (1 / 2 : ℝ) * x :=
    hx_nn.mono fun _ hx ↦ mul_nonneg (by norm_num) hx
  have hks := abs_integral_exp_neg_sub_le_kolmogorovSmirnovDist
    measurable_id.aemeasurable (measurable_const_mul (1 / 2 : ℝ)).aemeasurable
    hx_nn hz_nn one_pos
  rw [Measure.map_id] at hks
  have h1 : ∫ x : ℝ, Real.exp (-(1 : ℝ) * x) ∂expMeasure 1 = 1 / 2 := by
    have hm := TauCeti.Probability.mgf_id_expMeasure (r := (1 : ℝ)) (t := (-1 : ℝ))
      one_pos (by norm_num)
    rw [mgf] at hm
    norm_num at hm
    simpa [one_div] using hm
  have h2 : ∫ x : ℝ, Real.exp (-(1 : ℝ) * ((1 / 2 : ℝ) * x)) ∂expMeasure 1 = 2 / 3 := by
    have heq : ∫ x : ℝ, Real.exp (-(1 : ℝ) * ((1 / 2 : ℝ) * x)) ∂expMeasure 1 =
        mgf id (expMeasure 1) (-(1 / 2 : ℝ)) := by
      rw [mgf]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [id]
      rw [show -(1 : ℝ) * ((1 / 2 : ℝ) * x) = -(1 / 2 : ℝ) * x by ring]
    rw [heq, TauCeti.Probability.mgf_id_expMeasure (r := (1 : ℝ)) (t := (-(1 / 2 : ℝ)))
      one_pos (by norm_num)]
    norm_num
  refine ⟨?_, hks⟩
  rw [h1, h2]
  norm_num

end Benchmarks

end ProbabilityTheory

end

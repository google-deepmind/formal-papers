module

public import PaperLib.InformationTheory.RateDistortion.RateDistortionPerception.ScalarGaussian
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Linear Gaussian Channel Capacity and Product Mutual Information Superadditivity

This module establishes the information-theoretic capacity and worst-case additive-noise bounds
for the scalar linear additive-Gaussian channel `PaperLib.InformationTheory.linearGaussianKernel`,
together with superadditivity of pairwise mutual information across finite product inputs:

1. **AWGN Channel Capacity Upper Bound**
   (`InformationTheory.channelMutualInfo_linearGaussianKernel_le`): For any square-integrable
   input probability measure $\mu$ on $\mathbb{R}$ with second moment $\int x^2\,d\mu = V_0 \ge 0$,
   gain $a \in \mathbb{R}$, and noise variance $N > 0$,
   $I(\mu, K_{0, a, N}) \le \frac{1}{2}\log(1 + a^2 V_0 / N)$ nats.
2. **Worst-Case Gaussian Additive Noise Lower Bound**
   (`InformationTheory.ofReal_gaussianChannel_le_mutualInfo`): For any joint probability measure
   $\rho$ on $\mathbb{R} \times \mathbb{R}$ with centered Gaussian first marginal
   $\mathcal{N}(0, V_0)$ ($V_0 > 0$), square-integrable second coordinate, uncorrelated residual
   $\mathbb{E}[X(Y - a X)] = 0$, and $\mathbb{E}[(Y - a X)^2] \le N$ ($N > 0$),
   $I(\rho) \ge \frac{1}{2}\log(1 + a^2 V_0 / N)$ nats.
3. **Exact Linear Gaussian Channel Mutual Information**
   (`InformationTheory.mutualInfo_linearGaussianKernel_gaussianReal`): Under centered Gaussian
   input $\mathcal{N}(0, V_0)$ ($V_0 > 0$) and noise variance $N > 0$,
   $I(\mathcal{N}(0, V_0), K_{0, a, N}) = \frac{1}{2}\log(1 + a^2 V_0 / N)$ nats.
4. **Superadditivity of Mutual Information for Independent Product Inputs**
   (`InformationTheory.sum_mutualInfo_eval_le_of_fst_eq_pi`): For any finite family of probability
   measures $(\mu_i)_{i \in \iota}$ and joint probability measure $\rho$ on
   $(\prod_i X_i) \times (\prod_i Y_i)$ with first marginal $\bigotimes_i \mu_i$,
   $\sum_{i \in \iota} I(\rho_i) \le I(\rho)$.

## References

* Liang Chen, *A Law of Emergence: Maximum Causal Power at the Mesoscale*, arXiv:2508.12016
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set PaperLib.InformationTheory
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### AWGN Channel Capacity Upper Bound -/

section AWGNUpperBound

private lemma integral_toReal_klDiv_gaussianReal_channel_eq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (a : ℝ) {V₀ N : ℝ}
    (hV₀ : 0 ≤ V₀) (hN : 0 < N) (hm2 : (∫ x : ℝ, x ^ 2 ∂μ) = V₀) :
    Integrable (fun x : ℝ ↦
      (klDiv (gaussianReal (a * x) N.toNNReal)
        (gaussianReal 0 (a ^ 2 * V₀ + N).toNNReal)).toReal) μ ∧
      (∫ x : ℝ,
        (klDiv (gaussianReal (a * x) N.toNNReal)
          (gaussianReal 0 (a ^ 2 * V₀ + N).toNNReal)).toReal ∂μ) =
        2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N) := by
  have hOut_pos : 0 < a ^ 2 * V₀ + N := add_pos_of_nonneg_of_pos (by positivity) hN
  have hvN : N.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hvOut : (a ^ 2 * V₀ + N).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hOut_pos).ne'
  have hpoint : (fun x : ℝ ↦
      (klDiv (gaussianReal (a * x) N.toNNReal)
        (gaussianReal 0 (a ^ 2 * V₀ + N).toNNReal)).toReal) =
      fun x ↦ 2⁻¹ * (Real.log ((a ^ 2 * V₀ + N) / N) - 1 +
        N / (a ^ 2 * V₀ + N)) +
        (2⁻¹ * a ^ 2 / (a ^ 2 * V₀ + N)) * x ^ 2 := by
    funext x
    rw [toReal_klDiv_gaussianReal (a * x) 0 hvN hvOut,
      Real.coe_toNNReal N hN.le, Real.coe_toNNReal (a ^ 2 * V₀ + N) hOut_pos.le]
    have hOut_ne : a ^ 2 * V₀ + N ≠ 0 := hOut_pos.ne'
    field_simp [hOut_ne]
    ring
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ2.integrable_sq
  refine ⟨?_, ?_⟩
  · rw [hpoint]
    exact (integrable_const _).add (hint_sq.const_mul _)
  · rw [hpoint, integral_add (integrable_const _) (hint_sq.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hm2]
    have hratio : (a ^ 2 * V₀ + N) / N = 1 + a ^ 2 * V₀ / N := by
      field_simp [hN.ne']
      ring
    rw [hratio]
    have hOut_ne : a ^ 2 * V₀ + N ≠ 0 := hOut_pos.ne'
    field_simp [hOut_ne]
    ring

/-- **AWGN channel capacity upper bound**: for any square-integrable input probability measure
$\mu$ on $\mathbb{R}$ with second moment $\int x^2\,d\mu = V_0 \ge 0$, gain $a \in \mathbb{R}$,
and noise variance $N > 0$, the channel mutual information across the linear Gaussian channel
`linearGaussianKernel 0 a N.toNNReal` is at most $\frac{1}{2}\log(1 + a^2 V_0 / N)$ nats. -/
theorem channelMutualInfo_linearGaussianKernel_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (a : ℝ) {V₀ N : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N)
    (hm2 : (∫ x : ℝ, x ^ 2 ∂μ) = V₀) :
    channelMutualInfo μ (linearGaussianKernel 0 a N.toNNReal) ≤
      ENNReal.ofReal (2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N)) := by
  have hOut_pos : 0 < a ^ 2 * V₀ + N := add_pos_of_nonneg_of_pos (by positivity) hN
  have hvN : N.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hvOut : (a ^ 2 * V₀ + N).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hOut_pos).ne'
  obtain ⟨hint, heq⟩ := integral_toReal_klDiv_gaussianReal_channel_eq hμ2 a hV₀ hN hm2
  calc
    channelMutualInfo μ (linearGaussianKernel 0 a N.toNNReal)
      ≤ ∫⁻ x : ℝ, klDiv (linearGaussianKernel 0 a N.toNNReal x)
          (gaussianReal 0 (a ^ 2 * V₀ + N).toNNReal) ∂μ :=
        channelMutualInfo_le_lintegral_klDiv μ (linearGaussianKernel 0 a N.toNNReal)
          (gaussianReal 0 (a ^ 2 * V₀ + N).toNNReal)
    _ = ∫⁻ x : ℝ, ENNReal.ofReal
          (klDiv (gaussianReal (a * x) N.toNNReal)
            (gaussianReal 0 (a ^ 2 * V₀ + N).toNNReal)).toReal ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [linearGaussianKernel_apply, zero_add, sub_zero,
          ENNReal.ofReal_toReal (klDiv_gaussianReal_ne_top hvN hvOut)]
    _ = ENNReal.ofReal (∫ x : ℝ,
          (klDiv (gaussianReal (a * x) N.toNNReal)
            (gaussianReal 0 (a ^ 2 * V₀ + N).toNNReal)).toReal ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)).symm
    _ = ENNReal.ofReal (2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N)) := by
        rw [heq]

end AWGNUpperBound

/-! ### Worst-Case Gaussian Additive Noise Lower Bound and Exact Capacity Identity -/

section WorstCaseGaussianNoise

private lemma integral_sq_gaussianReal_zero {V₀ : ℝ} (hV₀ : 0 ≤ V₀) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 V₀.toNNReal) = V₀ := by
  have h := integral_sub_sq_eq_variance_add_sq (P := gaussianReal 0 V₀.toNNReal)
    (memLp_id_gaussianReal 2) 0
  simp only [sub_zero, variance_id_gaussianReal, integral_id_gaussianReal, zero_pow two_ne_zero,
    add_zero, Real.coe_toNNReal V₀ hV₀] at h
  exact h

private lemma exp_donsker_varadhan_mul_gaussianPDFReal {V₀ v_err α : ℝ}
    (hV₀ : 0 < V₀) (hv : 0 < v_err) (x y : ℝ) :
    Real.exp (2⁻¹ * Real.log (V₀ / v_err) - (x - α * y) ^ 2 / (2 * v_err) + x ^ 2 / (2 * V₀)) *
        gaussianPDFReal 0 V₀.toNNReal x =
      gaussianPDFReal (α * y) v_err.toNNReal x := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsqrt_ratio : Real.exp (2⁻¹ * Real.log (V₀ / v_err)) = Real.sqrt (V₀ / v_err) := by
    rw [inv_mul_eq_div, ← Real.log_sqrt (div_pos hV₀ hv).le,
      Real.exp_log (Real.sqrt_pos.mpr (div_pos hV₀ hv))]
  have hnorm : Real.sqrt (V₀ / v_err) * (Real.sqrt (2 * Real.pi * V₀))⁻¹ =
      (Real.sqrt (2 * Real.pi * v_err))⁻¹ := by
    rw [Real.sqrt_div hV₀.le, Real.sqrt_mul hpi.le, Real.sqrt_mul hpi.le]
    have hsV : Real.sqrt V₀ ≠ 0 := (Real.sqrt_pos.mpr hV₀).ne'
    have hsv : Real.sqrt v_err ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    field_simp [hsV, hsv, hsp]
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal V₀ hV₀.le, Real.coe_toNNReal v_err hv.le, sub_zero, Real.exp_add,
    Real.exp_sub, hsqrt_ratio]
  have hexp_cancel : Real.exp (x ^ 2 / (2 * V₀)) * Real.exp (-(x ^ 2) / (2 * V₀)) = 1 := by
    rw [← Real.exp_add]
    have : x ^ 2 / (2 * V₀) + -(x ^ 2) / (2 * V₀) = 0 := by ring
    rw [this, Real.exp_zero]
  have hdiv_exp : Real.exp (-(x - α * y) ^ 2 / (2 * v_err)) =
      (Real.exp ((x - α * y) ^ 2 / (2 * v_err)))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [hdiv_exp]
  calc
    Real.sqrt (V₀ / v_err) / Real.exp ((x - α * y) ^ 2 / (2 * v_err)) *
        Real.exp (x ^ 2 / (2 * V₀)) *
        ((Real.sqrt (2 * Real.pi * V₀))⁻¹ * Real.exp (-(x ^ 2) / (2 * V₀)))
      = (Real.sqrt (V₀ / v_err) * (Real.sqrt (2 * Real.pi * V₀))⁻¹) *
          (Real.exp ((x - α * y) ^ 2 / (2 * v_err)))⁻¹ *
          (Real.exp (x ^ 2 / (2 * V₀)) * Real.exp (-(x ^ 2) / (2 * V₀))) := by ring
    _ = (Real.sqrt (2 * Real.pi * v_err))⁻¹ *
          (Real.exp ((x - α * y) ^ 2 / (2 * v_err)))⁻¹ := by
        rw [hnorm, hexp_cancel, mul_one]

/-- **Worst-case Gaussian additive noise lower bound** (in nats): for any joint probability
measure $\rho$ on $\mathbb{R} \times \mathbb{R}$ whose first marginal is centered Gaussian
$\mathcal{N}(0, V_0)$ ($V_0 > 0$), whose second coordinate is square-integrable, and whose linear
residual $\eta = Y - a X$ is uncorrelated with $X$ and satisfies $\mathbb{E}[\eta^2] \le N$
($N > 0$), the mutual information $I(\rho)$ is at least $\frac{1}{2}\log(1 + a^2 V_0 / N)$
nats. -/
theorem ofReal_gaussianChannel_le_mutualInfo {ρ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ρ]
    {a V₀ N : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N)
    (hfst : ρ.fst = gaussianReal 0 V₀.toNNReal) (hsnd : MemLp Prod.snd 2 ρ)
    (huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - a * p.1) ∂ρ) = 0)
    (hnoise : (∫ p : ℝ × ℝ, (p.2 - a * p.1) ^ 2 ∂ρ) ≤ N) :
    ENNReal.ofReal (2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N)) ≤ mutualInfo ρ := by
  set D : ℝ := a ^ 2 * V₀ + N with hD_def
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (by positivity) hN
  set v_err : ℝ := V₀ * N / D with hv_err_def
  have hv_pos : 0 < v_err := div_pos (mul_pos hV₀ hN) hD_pos
  set α : ℝ := a * V₀ / D with hα_def
  set g : ℝ × ℝ → ℝ := fun p ↦
    2⁻¹ * Real.log (V₀ / v_err) - (p.1 - α * p.2) ^ 2 / (2 * v_err) + p.1 ^ 2 / (2 * V₀)
    with hg_def
  have hfst_lp : MemLp Prod.fst 2 ρ := by
    have hid : MemLp id 2 (ρ.map Prod.fst) := by
      rw [← Measure.fst, hfst]
      exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hid.aestronglyMeasurable measurable_fst.aemeasurable).mp hid
  have hfst_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) ρ := hfst_lp.integrable_sq
  have hres_lp : MemLp (fun p : ℝ × ℝ ↦ p.1 - α * p.2) 2 ρ :=
    hfst_lp.sub (hsnd.const_mul α)
  have hres_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 - α * p.2) ^ 2) ρ := hres_lp.integrable_sq
  have hnoise_lp : MemLp (fun p : ℝ × ℝ ↦ p.2 - a * p.1) 2 ρ :=
    hsnd.sub (hfst_lp.const_mul a)
  have hnoise_sq : Integrable (fun p : ℝ × ℝ ↦ (p.2 - a * p.1) ^ 2) ρ :=
    hnoise_lp.integrable_sq
  have hcross_int : Integrable (fun p : ℝ × ℝ ↦ p.1 * (p.2 - a * p.1)) ρ :=
    hfst_lp.integrable_mul hnoise_lp
  have hg_int : Integrable g ρ :=
    ((integrable_const _).sub (hres_sq.div_const _)).add (hfst_sq.div_const _)
  have hfst_m2 : (∫ p : ℝ × ℝ, p.1 ^ 2 ∂ρ) = V₀ := by
    have hmap : (∫ x : ℝ, x ^ 2 ∂(ρ.map Prod.fst)) = ∫ p : ℝ × ℝ, p.1 ^ 2 ∂ρ :=
      integral_map measurable_fst.aemeasurable (by fun_prop)
    rw [← hmap, ← Measure.fst, hfst, integral_sq_gaussianReal_zero hV₀.le]
  have hres_bound : (∫ p : ℝ × ℝ, (p.1 - α * p.2) ^ 2 ∂ρ) ≤ v_err := by
    have hexpand : (fun p : ℝ × ℝ ↦ (p.1 - α * p.2) ^ 2) = fun p ↦
        ((1 - α * a) ^ 2 * p.1 ^ 2 -
          2 * (1 - α * a) * α * (p.1 * (p.2 - a * p.1))) +
          α ^ 2 * (p.2 - a * p.1) ^ 2 := by
      funext p; ring
    have h1 : Integrable (fun p : ℝ × ℝ ↦
        (1 - α * a) ^ 2 * p.1 ^ 2 -
          2 * (1 - α * a) * α * (p.1 * (p.2 - a * p.1))) ρ :=
      (hfst_sq.const_mul _).sub (hcross_int.const_mul _)
    rw [hexpand, integral_add h1 (hnoise_sq.const_mul _),
      integral_sub (hfst_sq.const_mul _) (hcross_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hfst_m2, huncorr,
      mul_zero, sub_zero]
    have hv_id : (1 - α * a) ^ 2 * V₀ + α ^ 2 * N = v_err := by
      rw [hv_err_def, hα_def, hD_def]
      field_simp [hD_pos.ne']
      ring
    nlinarith [sq_nonneg α, hnoise]
  have hg_lower : 2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N) ≤ ∫ p : ℝ × ℝ, g p ∂ρ := by
    have hratio : V₀ / v_err = 1 + a ^ 2 * V₀ / N := by
      rw [hv_err_def, hD_def]
      field_simp [hV₀.ne', hN.ne', hD_pos.ne']
      ring
    have hg1 : Integrable (fun p : ℝ × ℝ ↦
        2⁻¹ * Real.log (V₀ / v_err) - (p.1 - α * p.2) ^ 2 / (2 * v_err)) ρ :=
      (integrable_const _).sub (hres_sq.div_const _)
    rw [hg_def]
    dsimp only
    rw [integral_add hg1 (hfst_sq.div_const _),
      integral_sub (integrable_const _) (hres_sq.div_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_div, hfst_m2,
      hratio]
    have hterm1 : (∫ p : ℝ × ℝ, (p.1 - α * p.2) ^ 2 ∂ρ) / (2 * v_err) ≤ 2⁻¹ := by
      calc
        (∫ p : ℝ × ℝ, (p.1 - α * p.2) ^ 2 ∂ρ) / (2 * v_err)
          ≤ v_err / (2 * v_err) := div_le_div_of_nonneg_right hres_bound (by positivity)
        _ = 2⁻¹ := by field_simp [hv_pos.ne']
    have hterm2 : V₀ / (2 * V₀) = 2⁻¹ := by field_simp [hV₀.ne']
    linarith
  have hlint_one :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (g p)) ∂(ρ.fst.prod ρ.snd)) = 1 := by
    have hmeas_g : Measurable g := by
      rw [hg_def]
      fun_prop
    have hmeas_exp : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (g p)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hmeas_g)
    rw [lintegral_prod_symm _ hmeas_exp.aemeasurable]
    have hinner : ∀ y : ℝ,
        (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (g (x, y))) ∂ρ.fst) = 1 := fun y ↦ by
      have hv0_ne : V₀.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hV₀).ne'
      have hverr_ne : v_err.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
      have hmeas_y : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (g (x, y))) :=
        hmeas_exp.comp (measurable_id.prodMk measurable_const)
      rw [hfst, gaussianReal_of_var_ne_zero 0 hv0_ne,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 V₀.toNNReal) hmeas_y]
      have hcongr : ∀ x : ℝ,
          gaussianPDF 0 V₀.toNNReal x * ENNReal.ofReal (Real.exp (g (x, y))) =
            gaussianPDF (α * y) v_err.toNNReal x := fun x ↦ by
        rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
          mul_comm, hg_def, exp_donsker_varadhan_mul_gaussianPDFReal hV₀ hv_pos x y]
      simp_rw [Pi.mul_apply, hcongr]
      exact lintegral_gaussianPDF_eq_one (α * y) hverr_ne
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, one_mul]
  have hexp_int : Integrable (fun p : ℝ × ℝ ↦ Real.exp (g p)) (ρ.fst.prod ρ.snd) := by
    have hmeas_g : Measurable g := by
      rw [hg_def]
      fun_prop
    refine ⟨(Real.measurable_exp.comp hmeas_g).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun p : ℝ × ℝ ↦ ‖Real.exp (g p)‖ₑ) =
        fun p ↦ ENNReal.ofReal (Real.exp (g p)) := by
      funext p
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq, hlint_one]
    exact ENNReal.one_lt_top
  have hexp_integral : (∫ p : ℝ × ℝ, Real.exp (g p) ∂(ρ.fst.prod ρ.snd)) = 1 := by
    have hof : ENNReal.ofReal (∫ p : ℝ × ℝ, Real.exp (g p) ∂(ρ.fst.prod ρ.snd)) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hexp_int
        (Filter.Eventually.of_forall fun p ↦ (Real.exp_pos _).le), hlint_one]
    have hnonneg : 0 ≤ ∫ p : ℝ × ℝ, Real.exp (g p) ∂(ρ.fst.prod ρ.snd) :=
      integral_nonneg fun p ↦ (Real.exp_pos _).le
    rw [← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff hnonneg zero_le_one).mp hof
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := ρ) (ν := ρ.fst.prod ρ.snd) hg_int hexp_int
  rw [hexp_integral, Real.log_one, sub_zero, ← mutualInfo_def] at hdv
  exact (ENNReal.ofReal_le_ofReal hg_lower).trans hdv

private lemma memLp_snd_compProd_linearGaussianKernel {a V₀ N : ℝ} (hN : 0 < N) :
    MemLp Prod.snd 2
      (gaussianReal 0 V₀.toNNReal ⊗ₘ linearGaussianKernel 0 a N.toNNReal) := by
  set μ : Measure ℝ := gaussianReal 0 V₀.toNNReal
  set K : Kernel ℝ ℝ := linearGaussianKernel 0 a N.toNNReal
  refine (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr ?_
  refine ⟨(measurable_snd.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun p : ℝ × ℝ ↦ ‖p.2 ^ 2‖ₑ) = fun p ↦ ENNReal.ofReal (p.2 ^ 2) := by
    funext p
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  have hmeas_sq : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)
  rw [heq, Measure.lintegral_compProd hmeas_sq]
  have hinner : ∀ x : ℝ,
      (∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂K x) =
        ENNReal.ofReal (N + (a * x) ^ 2) := fun x ↦ by
    have hm2 : (∫ y : ℝ, y ^ 2 ∂gaussianReal (a * x) N.toNNReal) =
        N + (a * x) ^ 2 := by
      have h := integral_sub_sq_eq_variance_add_sq
        (P := gaussianReal (a * x) N.toNNReal) (memLp_id_gaussianReal 2) 0
      simp only [sub_zero, variance_id_gaussianReal, integral_id_gaussianReal,
        Real.coe_toNNReal N hN.le] at h
      exact h
    rw [linearGaussianKernel_apply, zero_add, sub_zero, ← hm2]
    exact (ofReal_integral_eq_lintegral_ofReal (memLp_id_gaussianReal 2).integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  simp_rw [hinner]
  have hint_outer : Integrable (fun x : ℝ ↦ N + (a * x) ^ 2) μ := by
    have hfun : (fun x : ℝ ↦ N + (a * x) ^ 2) = fun x ↦ N + a ^ 2 * x ^ 2 := by
      funext x; ring
    rw [hfun]
    exact (integrable_const N).add ((memLp_id_gaussianReal 2).integrable_sq.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_outer
    (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-- **Exact linear Gaussian channel mutual information** (in nats): for $V_0 > 0$ and $N > 0$,
the channel mutual information of `linearGaussianKernel 0 a N.toNNReal` under the centered
Gaussian input $\mathcal{N}(0, V_0)$ equals $\frac{1}{2}\log(1 + a^2 V_0 / N)$ nats. -/
theorem mutualInfo_linearGaussianKernel_gaussianReal {a V₀ N : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N) :
    channelMutualInfo (gaussianReal 0 V₀.toNNReal) (linearGaussianKernel 0 a N.toNNReal) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N)) := by
  set μ : Measure ℝ := gaussianReal 0 V₀.toNNReal
  set K : Kernel ℝ ℝ := linearGaussianKernel 0 a N.toNNReal
  set ρ : Measure (ℝ × ℝ) := μ ⊗ₘ K
  have hle : channelMutualInfo μ K ≤
      ENNReal.ofReal (2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N)) :=
    channelMutualInfo_linearGaussianKernel_le (memLp_id_gaussianReal 2) a hV₀.le hN
      (integral_sq_gaussianReal_zero hV₀.le)
  have hge : ENNReal.ofReal (2⁻¹ * Real.log (1 + a ^ 2 * V₀ / N)) ≤
      channelMutualInfo μ K := by
    rw [channelMutualInfo_def]
    have hsnd : MemLp Prod.snd 2 ρ := memLp_snd_compProd_linearGaussianKernel hN
    have hfst_lp : MemLp Prod.fst 2 ρ := by
      have hid : MemLp id 2 (ρ.map Prod.fst) := by
        rw [← Measure.fst, Measure.fst_compProd]
        exact memLp_id_gaussianReal 2
      exact (memLp_map_measure_iff hid.aestronglyMeasurable measurable_fst.aemeasurable).mp hid
    have hnoise_lp : MemLp (fun p : ℝ × ℝ ↦ p.2 - a * p.1) 2 ρ :=
      hsnd.sub (hfst_lp.const_mul a)
    have hcross_int : Integrable (fun p : ℝ × ℝ ↦ p.1 * (p.2 - a * p.1)) ρ :=
      hfst_lp.integrable_mul hnoise_lp
    have hnoise_sq : Integrable (fun p : ℝ × ℝ ↦ (p.2 - a * p.1) ^ 2) ρ :=
      hnoise_lp.integrable_sq
    have huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - a * p.1) ∂ρ) = 0 := by
      rw [Measure.integral_compProd hcross_int]
      have hzero : ∀ x : ℝ, (∫ y : ℝ, x * (y - a * x) ∂K x) = 0 := fun x ↦ by
        have hid_int : Integrable (fun y : ℝ ↦ y) (gaussianReal (a * x) N.toNNReal) :=
          (memLp_id_gaussianReal 2).integrable one_le_two
        rw [linearGaussianKernel_apply, zero_add, sub_zero, integral_const_mul,
          integral_sub hid_int (integrable_const _),
          integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul,
          sub_self, mul_zero]
      simp_rw [hzero]
      exact integral_zero _ _
    have hnoise : (∫ p : ℝ × ℝ, (p.2 - a * p.1) ^ 2 ∂ρ) ≤ N := by
      rw [Measure.integral_compProd hnoise_sq]
      have hvar : ∀ x : ℝ, (∫ y : ℝ, (y - a * x) ^ 2 ∂K x) = N := fun x ↦ by
        rw [linearGaussianKernel_apply, zero_add, sub_zero]
        have h := integral_sub_sq_eq_variance_add_sq
          (P := gaussianReal (a * x) N.toNNReal) (memLp_id_gaussianReal 2) (a * x)
        simp only [variance_id_gaussianReal, integral_id_gaussianReal, sub_self,
          zero_pow two_ne_zero, add_zero, Real.coe_toNNReal N hN.le] at h
        exact h
      simp_rw [hvar]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact ofReal_gaussianChannel_le_mutualInfo hV₀ hN
      (Measure.fst_compProd μ K) hsnd huncorr hnoise
  exact le_antisymm hle hge

end WorstCaseGaussianNoise

/-! ### Superadditivity of Mutual Information for Independent Product Inputs -/

section ProductSuperadditivity

private lemma klDiv_map_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma measurable_removeNth {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (α k)] (i : Fin (n + 1)) :
    Measurable (Fin.removeNth (α := α) i) :=
  measurable_snd.comp (MeasurableEquiv.piFinSuccAbove α i).measurable

private lemma sum_mutualInfo_eval_le_of_fst_eq_pi_fin :
    ∀ (n : ℕ) {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
      {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
      (μX : Π i : Fin n, Measure (X i)) [∀ i, IsProbabilityMeasure (μX i)]
      (ρ : Measure ((Π i : Fin n, X i) × (Π i : Fin n, Y i))) [IsProbabilityMeasure ρ],
      ρ.fst = Measure.pi μX →
      ∑ i : Fin n, mutualInfo (ρ.map (Prod.map (Function.eval i) (Function.eval i))) ≤
        mutualInfo ρ
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, X, _, Y, _, μX, _, ρ, _, hfst => by
    let eX := MeasurableEquiv.piFinSuccAbove X 0
    let eAssoc := MeasurableEquiv.prodAssoc
      (α := X 0) (β := Π j : Fin n, X ((0 : Fin (n + 1)).succAbove j))
      (γ := Π i : Fin (n + 1), Y i)
    let Ψ : ((Π i : Fin (n + 1), X i) × (Π i : Fin (n + 1), Y i)) ≃ᵐ
        X 0 × ((Π j : Fin n, X ((0 : Fin (n + 1)).succAbove j)) × (Π i : Fin (n + 1), Y i)) :=
      (eX.prodCongr (MeasurableEquiv.refl _)).trans eAssoc
    let σ := ρ.map Ψ
    let μX_tail : Π j : Fin n, Measure (X ((0 : Fin (n + 1)).succAbove j)) :=
      fun j ↦ μX ((0 : Fin (n + 1)).succAbove j)
    have hfst_eX : ρ.fst.map eX = (μX 0).prod (Measure.pi μX_tail) := by
      rw [hfst]
      exact (measurePreserving_piFinSuccAbove μX 0).map_eq
    have hσ_fst : σ.fst = μX 0 := by
      rw [Measure.fst, Measure.map_map measurable_fst Ψ.measurable]
      have hcomp : (Prod.fst ∘ Ψ) = Function.eval 0 ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) measurable_fst, ← Measure.fst, hfst]
      exact (measurePreserving_eval μX 0).map_eq
    have hσ_snd : σ.snd = ρ.map (Prod.map (Fin.removeNth 0) id) := by
      rw [Measure.snd, Measure.map_map measurable_snd Ψ.measurable]
      rfl
    have hσ_snd_fst : σ.snd.fst = Measure.pi μX_tail := by
      rw [hσ_snd, Measure.fst,
        Measure.map_map measurable_fst ((measurable_removeNth 0).prodMap measurable_id),
        show Prod.fst ∘ Prod.map (Fin.removeNth (α := X) 0) id =
          Fin.removeNth 0 ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_removeNth 0) measurable_fst, ← Measure.fst, hfst]
      exact map_removeNth_pi μX 0
    have hσ_snd_snd : σ.snd.snd = ρ.snd := by
      rw [hσ_snd, Measure.snd,
        Measure.map_map measurable_snd ((measurable_removeNth 0).prodMap measurable_id)]
      rfl
    have hprod_map : (ρ.fst.prod ρ.snd).map Ψ = σ.fst.prod (σ.snd.fst.prod σ.snd.snd) := by
      have hcoe1 : (⇑(eX.prodCongr (MeasurableEquiv.refl (Π i : Fin (n + 1), Y i))) :
          ((Π i : Fin (n + 1), X i) × (Π i : Fin (n + 1), Y i)) →
            (X 0 × (Π j : Fin n, X ((0 : Fin (n + 1)).succAbove j))) ×
              (Π i : Fin (n + 1), Y i)) =
          Prod.map eX id := rfl
      have h1 : (ρ.fst.prod ρ.snd).map (eX.prodCongr (MeasurableEquiv.refl _)) =
          (ρ.fst.map eX).prod ρ.snd := by
        rw [hcoe1, ← Measure.map_prod_map ρ.fst ρ.snd eX.measurable measurable_id, Measure.map_id]
      have hcoeΨ : (⇑Ψ : ((Π i : Fin (n + 1), X i) × (Π i : Fin (n + 1), Y i)) →
          X 0 × ((Π j : Fin n, X ((0 : Fin (n + 1)).succAbove j)) × (Π i : Fin (n + 1), Y i))) =
          eAssoc ∘ (eX.prodCongr (MeasurableEquiv.refl _)) := rfl
      rw [hcoeΨ,
        ← Measure.map_map eAssoc.measurable (eX.prodCongr (MeasurableEquiv.refl _)).measurable,
        h1, hfst_eX, (measurePreserving_prodAssoc (μX 0) (Measure.pi μX_tail) ρ.snd).map_eq,
        hσ_fst, hσ_snd_fst, hσ_snd_snd]
    have hdecomp : mutualInfo ρ = mutualInfo σ + mutualInfo σ.snd := by
      rw [mutualInfo_def, ← klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) Ψ,
        hprod_map, klDiv_fst_prod_eq_mutualInfo_add σ (σ.snd.fst.prod σ.snd.snd),
        ← mutualInfo_def]
    have hhead : mutualInfo (ρ.map (Prod.map (Function.eval 0) (Function.eval 0))) ≤
        mutualInfo σ := by
      have hmap0 : σ.map (Prod.map id (Function.eval 0 ∘ Prod.snd)) =
          ρ.map (Prod.map (Function.eval 0) (Function.eval 0)) := by
        rw [Measure.map_map (measurable_id.prodMap ((measurable_pi_apply 0).comp measurable_snd))
          Ψ.measurable]
        rfl
      rw [← hmap0]
      exact mutualInfo_map_prodMap_le σ measurable_id
        ((measurable_pi_apply 0).comp measurable_snd)
    have hη_eq : σ.snd.map (Prod.map id (Fin.removeNth (α := Y) 0)) =
        ρ.map (Prod.map (Fin.removeNth (α := X) 0) (Fin.removeNth (α := Y) 0)) := by
      rw [hσ_snd, Measure.map_map (measurable_id.prodMap (measurable_removeNth (α := Y) 0))
        ((measurable_removeNth (α := X) 0).prodMap measurable_id)]
      rfl
    have hη_fst : (σ.snd.map (Prod.map id (Fin.removeNth (α := Y) 0))).fst =
        Measure.pi μX_tail := by
      rw [Measure.fst,
        Measure.map_map measurable_fst (measurable_id.prodMap (measurable_removeNth (α := Y) 0)),
        show Prod.fst ∘ Prod.map id (Fin.removeNth (α := Y) 0) = Prod.fst from rfl,
        ← Measure.fst, hσ_snd_fst]
    have htail_ih := sum_mutualInfo_eval_le_of_fst_eq_pi_fin n μX_tail
      (σ.snd.map (Prod.map id (Fin.removeNth (α := Y) 0))) hη_fst
    have htail_le :
        ∑ j : Fin n, mutualInfo (ρ.map (Prod.map (Function.eval j.succ) (Function.eval j.succ))) ≤
          mutualInfo σ.snd := by
      have hsum_eq :
          (∑ j : Fin n,
            mutualInfo (ρ.map (Prod.map (Function.eval j.succ) (Function.eval j.succ)))) =
            ∑ j : Fin n,
              mutualInfo ((σ.snd.map (Prod.map id (Fin.removeNth (α := Y) 0))).map
                (Prod.map (Function.eval j) (Function.eval j))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [hη_eq, Measure.map_map ((measurable_pi_apply j).prodMap (measurable_pi_apply j))
          ((measurable_removeNth (α := X) 0).prodMap (measurable_removeNth (α := Y) 0))]
        rfl
      rw [hsum_eq]
      exact htail_ih.trans (mutualInfo_map_prodMap_le σ.snd measurable_id (measurable_removeNth 0))
    rw [Fin.sum_univ_succ, hdecomp]
    exact add_le_add hhead htail_le

/-- **Superadditivity of mutual information for independent product inputs**: for any finite
family of probability measures $(\mu_i)_{i \in \iota}$ and any joint probability measure $\rho$ on
$(\prod_{i \in \iota} X_i) \times (\prod_{i \in \iota} Y_i)$ whose first marginal equals the
product measure $\bigotimes_{i \in \iota} \mu_i$, the sum of coordinate-pair mutual informations
$\sum_{i \in \iota} I(\rho_i)$ is at most $I(\rho)$. -/
theorem sum_mutualInfo_eval_le_of_fst_eq_pi {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (μX : Π i : ι, Measure (X i)) [∀ i, IsProbabilityMeasure (μX i)]
    (ρ : Measure ((Π i : ι, X i) × (Π i : ι, Y i))) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi μX) :
    ∑ i : ι, mutualInfo (ρ.map (Prod.map (Function.eval i) (Function.eval i))) ≤
      mutualInfo ρ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eX : (Π i : ι, X i) ≃ᵐ (Π j : Fin (Fintype.card ι), X (e.symm j)) :=
    (MeasurableEquiv.piCongrLeft X e.symm).symm
  let eY : (Π i : ι, Y i) ≃ᵐ (Π j : Fin (Fintype.card ι), Y (e.symm j)) :=
    (MeasurableEquiv.piCongrLeft Y e.symm).symm
  let Φ := eX.prodCongr eY
  let ρ' := ρ.map Φ
  let μX' : Π j : Fin (Fintype.card ι), Measure (X (e.symm j)) := fun j ↦ μX (e.symm j)
  have hρ'_fst : ρ'.fst = Measure.pi μX' := by
    rw [Measure.fst, Measure.map_map measurable_fst Φ.measurable,
      show Prod.fst ∘ Φ = eX ∘ Prod.fst from rfl,
      ← Measure.map_map eX.measurable measurable_fst, ← Measure.fst, hfst]
    exact (measurePreserving_piCongrLeft μX e.symm).symm.map_eq
  have hρ'_snd : ρ'.snd = ρ.snd.map eY := by
    rw [Measure.snd, Measure.map_map measurable_snd Φ.measurable,
      show Prod.snd ∘ Φ = eY ∘ Prod.snd from rfl,
      ← Measure.map_map eY.measurable measurable_snd, ← Measure.snd]
  have hcoeΦ : (⇑Φ : ((Π i : ι, X i) × (Π i : ι, Y i)) →
      ((Π j : Fin (Fintype.card ι), X (e.symm j)) ×
        (Π j : Fin (Fintype.card ι), Y (e.symm j)))) = Prod.map eX eY := rfl
  have hmi_eq : mutualInfo ρ' = mutualInfo ρ := by
    rw [mutualInfo_def, mutualInfo_def, hρ'_fst, hρ'_snd]
    have hfst_map : ρ.fst.map eX = Measure.pi μX' := by
      rw [hfst]
      exact (measurePreserving_piCongrLeft μX e.symm).symm.map_eq
    rw [← hfst_map, Measure.map_prod_map ρ.fst ρ.snd eX.measurable eY.measurable, ← hcoeΦ]
    exact klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) Φ
  have hfin := sum_mutualInfo_eval_le_of_fst_eq_pi_fin (Fintype.card ι) μX' ρ' hρ'_fst
  rw [← hmi_eq, ← Equiv.sum_comp e.symm]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).le.trans hfin
  congr 1
  have hcoord : Prod.map (Function.eval (e.symm j)) (Function.eval (e.symm j)) =
      Prod.map (Function.eval j) (Function.eval j) ∘ Φ := rfl
  rw [hcoord, ← Measure.map_map ((measurable_pi_apply j).prodMap (measurable_pi_apply j))
    Φ.measurable]

end ProductSuperadditivity

end InformationTheory

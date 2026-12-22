module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.InformationTheory.Entropy.HeatFlow
import PaperLib.InformationTheory.Renyi.Convolution
import PaperLib.InformationTheory.Renyi.LogConcave
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Quantitative Log-Concave and Independent-Sum Anti-Concentration

Quantitative small-ball and interval anti-concentration bounds for 1D log-concave probability
densities, log-concave probability measures, and finite sums of mutually independent random
variables with log-concave or uniform-interval marginals (Bobkov–Chistyakov 2015, Section 2 /
Proposition 2.1):

1. **Pointwise supremum vs. variance**: for any 1D log-concave probability density `φ : ℝ → ℝ`
   and any `m : ℝ`, `φ m ^ 2 * Var[id; μ_φ] ≤ 1` (`IsLogConcaveDensity.sq_mul_variance_le_one`),
   proved by shift-rescaling to `h 0 = 1` and comparing first and second half-line moments
   against exponential densities via convexity of superlevel crossings.
2. **Bobkov–Chistyakov interval anti-concentration**: every 1D log-concave probability measure
   `μ` satisfies `0 < Var[id; μ]` and, for any `x : ℝ` and `t ≥ 0`,
   `μ.real (Set.Icc x (x + t)) ≤ t / √(Var[id; μ] + t ^ 2 / 12)`
   (`IsLogConcaveMeasure.measureReal_Icc_le`), obtained by convolving `μ` with the uniform
   density on `[-t / 2, t / 2]` (variance `t ^ 2 / 12`) and applying the supremum bound at
   `m = x + t / 2`. Derived ball bounds give `μ.real {z | |z - b| ≤ t} ≤ 2 * t / √(Var[id; μ])`
   and the strict `< t` variant.
3. **Independent finite-sum corollaries**: for mutually independent real random variables
   `(X_i)_{i ∈ s}` with log-concave or `Uniform[a_i, b_i]` laws (`a_i < b_i`), closure under
   convolution (`IsLogConcaveMeasure.piMeasureConv`) yields explicit `L^2`-standard-deviation
   anti-concentration bounds for `∑ i ∈ s, X_i` and weighted combinations `∑ i ∈ s, c_i * X_i`
   allowing zero weights `c_i = 0` provided `0 < ∑ i ∈ s, c_i ^ 2 * (b_i - a_i) ^ 2`.
4. **Non-vacuity and sharpness witnesses**: standard Gaussian `stdGaussian ℝ`, exact equality at
   `0` for the one-sided exponential density `e^{-x} 1_{[0, ∞)}`, `Fin 2` weighted uniform-interval
   sums, zero-coefficient sharpness, and a bimodal non-log-concave counterexample.

## Main declarations

* `MeasureTheory.IsLogConcaveDensity.sq_mul_variance_le_one`,
  `MeasureTheory.IsLogConcaveDensity.le_inv_sqrt_variance`.
* `MeasureTheory.IsLogConcaveMeasure.memLp_id_two`,
  `MeasureTheory.IsLogConcaveMeasure.variance_id_pos`,
  `ProbabilityTheory.variance_id_cond_Icc`,
  `MeasureTheory.pdf.IsUniform.variance_Icc`,
  `MeasureTheory.pdf.IsUniform.isLogConcaveMeasure_map_Icc`,
  `MeasureTheory.IsLogConcaveMeasure.measureReal_Icc_le`,
  `MeasureTheory.IsLogConcaveMeasure.measureReal_Icc_le_div_sqrt_variance`,
  `MeasureTheory.IsLogConcaveMeasure.measureReal_abs_sub_le_le`,
  `MeasureTheory.IsLogConcaveMeasure.measureReal_abs_sub_lt_le`.
* `ProbabilityTheory.iIndepFun.isLogConcaveMeasure_map_sum`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mem_Icc_le_of_isLogConcaveMeasure`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_abs_sub_le_le_of_isLogConcaveMeasure`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_abs_sub_lt_le_of_isLogConcaveMeasure`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_abs_sub_le_le_of_isLogConcaveMeasure`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_abs_sub_lt_le_of_isLogConcaveMeasure`,
  `ProbabilityTheory.iIndepFun.variance_sum_of_isUniform_Icc`,
  `ProbabilityTheory.iIndepFun.variance_sum_mul_of_isUniform_Icc`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mem_Icc_le_of_isUniform_Icc`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_abs_sub_le_le_of_isUniform_Icc`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_abs_sub_lt_le_of_isUniform_Icc`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_abs_sub_le_le_of_isUniform_Icc_sum`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_abs_sub_lt_le_of_isUniform_Icc_sum`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_abs_sub_le_le_of_isUniform_Icc`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_abs_sub_le_le_of_isUniform_Icc_sum`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc_sum`.
* Witnesses: `ProbabilityTheory.logConcave_stdGaussian_real_witness`,
  `ProbabilityTheory.oneSidedExpPDF_sq_mul_variance_eq_one_witness`,
  `ProbabilityTheory.uniform_Icc_fin2_weighted_sum_witness`,
  `ProbabilityTheory.uniform_Icc_zero_coeff_sharpness_witness`,
  `ProbabilityTheory.bimodal_non_logConcave_counterexample_witness`.

## References

* Lisa Sauermann, Zixuan Xu, *Improved lower bound for hypercube edge slicing*, arXiv:2510.16592
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal NNReal Pointwise Topology

/-! ### 1. Pointwise supremum vs. variance for 1D log-concave densities -/

namespace MeasureTheory

section SupremumVariance

private lemma integral_sub_fn {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    ∫ x in s, (f x - g x) = (∫ x in s, f x) - ∫ x in s, g x := integral_sub hf hg

private lemma integral_add_fn {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    ∫ x in s, (f x + g x) = (∫ x in s, f x) + ∫ x in s, g x := integral_add hf hg

private lemma integral_const_mul_sub_fn (c : ℝ) {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    ∫ x in s, c * (f x - g x) = c * ((∫ x in s, f x) - ∫ x in s, g x) := by
  rw [integral_const_mul, integral_sub hf hg]

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) (Ioi (0 : ℝ)) volume := by
  simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hc

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-c * x) = c⁻¹ := by
  simpa [neg_mul] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hc

private lemma integral_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-c * x) = c⁻¹ ^ 2 := by
  simpa [neg_mul, div_eq_mul_inv, inv_pow] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hc

private lemma integral_sq_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-c * x) = 2 * c⁻¹ ^ 3 := by
  simpa [neg_mul, div_eq_mul_inv, inv_pow, mul_comm] using
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 hc

/-- A log-concave probability measure has finite `L²` moment of the identity. -/
theorem IsLogConcaveMeasure.memLp_id_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsLogConcaveMeasure μ) :
    MemLp (id : E → E) 2 μ :=
  hμ.memLp_id_nat 2

private lemma integrable_mul_of_isLogConcaveDensity {g : ℝ → ℝ} (hg : IsLogConcaveDensity g) :
    Integrable (fun x : ℝ ↦ x * g x) volume := by
  have hμ := hg.isLogConcaveMeasure_withDensity
  have h1 : Integrable (fun x : ℝ ↦ g x * |x|) volume := by
    have hpow := (integrable_withDensity_iff_integrable_smul₀'
      hg.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp (hμ.integrable_norm_pow 1)
    refine hpow.congr (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hg.isProbabilityDensity.nonneg x)]
  refine h1.mono' (continuous_id.aestronglyMeasurable.mul
    hg.isProbabilityDensity.integrable.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.isProbabilityDensity.nonneg x), mul_comm]

private lemma integrable_sq_mul_of_isLogConcaveDensity {g : ℝ → ℝ}
    (hg : IsLogConcaveDensity g) :
    Integrable (fun x : ℝ ↦ x ^ 2 * g x) volume := by
  have hμ := hg.isLogConcaveMeasure_withDensity
  have h2 := (integrable_withDensity_iff_integrable_smul₀'
    hg.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp (hμ.integrable_norm_pow 2)
  refine h2.congr (ae_of_all _ fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hg.isProbabilityDensity.nonneg x), mul_comm]

private lemma convex_setOf_exp_le_of_isLogConcaveDensity {g : ℝ → ℝ}
    (hg : IsLogConcaveDensity g) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Convex ℝ {x : ℝ | 0 ≤ x ∧ a * Real.exp (-b * x) ≤ g x} := by
  intro x₁ hx₁ x₂ hx₂ u v hu hv huv
  refine ⟨add_nonneg (mul_nonneg hu hx₁.1) (mul_nonneg hv hx₂.1), ?_⟩
  have h_enn : ENNReal.ofReal (a * Real.exp (-b * (u • x₁ + v • x₂))) ≤
      ENNReal.ofReal (g (u • x₁ + v • x₂)) := by
    have h1 := hg.logConcave.rpow_mul_rpow_le (x := x₁) (y := x₂) hu hv huv
    have hleft : ENNReal.ofReal (a * Real.exp (-b * (u • x₁ + v • x₂))) =
        ENNReal.ofReal (a * Real.exp (-b * x₁)) ^ u *
          ENNReal.ofReal (a * Real.exp (-b * x₂)) ^ v := by
      have hae₁ : 0 < a * Real.exp (-b * x₁) := mul_pos ha (Real.exp_pos _)
      have hae₂ : 0 < a * Real.exp (-b * x₂) := mul_pos ha (Real.exp_pos _)
      rw [ENNReal.ofReal_rpow_of_nonneg hae₁.le hu, ENNReal.ofReal_rpow_of_nonneg hae₂.le hv,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hae₁.le u), Real.mul_rpow ha.le (Real.exp_pos _).le,
        Real.mul_rpow ha.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
      congr 1
      calc a * Real.exp (-b * (u • x₁ + v • x₂))
          = (a ^ u * a ^ v) * (Real.exp (-b * x₁ * u) * Real.exp (-b * x₂ * v)) := by
            rw [← Real.rpow_add ha, huv, Real.rpow_one, ← Real.exp_add]
            congr 2; simp only [smul_eq_mul]; ring
        _ = (a ^ u * Real.exp (-b * x₁ * u)) * (a ^ v * Real.exp (-b * x₂ * v)) := by ring
    rw [hleft]
    exact (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx₁.2) hu)
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx₂.2) hv)).trans h1
  exact (ENNReal.ofReal_le_ofReal_iff (hg.isProbabilityDensity.nonneg _)).mp h_enn

private lemma halfLine_moments_of_isLogConcaveDensity {g : ℝ → ℝ}
    (hg : IsLogConcaveDensity g) (hg0 : g 0 = 1) :
    let p : ℝ := ∫ x in Ioi (0 : ℝ), g x
    0 ≤ p ∧ ∃ m : ℝ, 0 ≤ m ∧ m ≤ p ∧
      (∫ x in Ioi (0 : ℝ), x * g x) = p * m ∧
      (∫ x in Ioi (0 : ℝ), x ^ 2 * g x) ≤ 2 * p * m ^ 2 := by
  intro p
  have hp_nn : 0 ≤ p :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hg.isProbabilityDensity.nonneg x
  refine ⟨hp_nn, ?_⟩
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    hg.isProbabilityDensity.integrable.integrableOn
  have hxg_int : IntegrableOn (fun x : ℝ ↦ x * g x) (Ioi (0 : ℝ)) volume :=
    (integrable_mul_of_isLogConcaveDensity hg).integrableOn
  have hx2g_int : IntegrableOn (fun x : ℝ ↦ x ^ 2 * g x) (Ioi (0 : ℝ)) volume :=
    (integrable_sq_mul_of_isLogConcaveDensity hg).integrableOn
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · have hae0 : g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ hg.isProbabilityDensity.nonneg x) hg_int).mp hp0.symm
    have h1 : ∫ x in Ioi (0 : ℝ), x * g x = 0 := by
      have hae : (fun x : ℝ ↦ x * g x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ ↦ 0 :=
        hae0.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    have h2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * g x = 0 := by
      have hae : (fun x : ℝ ↦ x ^ 2 * g x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ ↦ 0 :=
        hae0.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    exact ⟨0, le_rfl, hp_nn, by simp [h1], by simp [h2]⟩
  · have hI₁_pos : 0 < ∫ x in Ioi (0 : ℝ), x * g x := by
      have hI₁_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), x * g x :=
        setIntegral_nonneg measurableSet_Ioi fun x hx ↦
          mul_nonneg (mem_Ioi.mp hx).le (hg.isProbabilityDensity.nonneg x)
      refine hI₁_nn.lt_of_ne' fun hzero ↦ ?_
      have hae_x : (fun x : ℝ ↦ x * g x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
            mul_nonneg (mem_Ioi.mp hx).le (hg.isProbabilityDensity.nonneg x)) hxg_int).mp hzero
      have hae_g : g =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ ↦ 0 := by
        filter_upwards [hae_x, ae_restrict_mem measurableSet_Ioi] with x hx hxg
        exact (mul_eq_zero.mp hx).resolve_left (mem_Ioi.mp hxg).ne'
      have hp_zero : p = 0 := by
        dsimp only [p]; rw [integral_congr_ae hae_g, integral_zero]
      exact hp_pos.ne' hp_zero
    let m : ℝ := p⁻¹ * ∫ x in Ioi (0 : ℝ), x * g x
    have hm_pos : 0 < m := mul_pos (inv_pos.mpr hp_pos) hI₁_pos
    have hI₁_eq : (∫ x in Ioi (0 : ℝ), x * g x) = p * m := by
      dsimp only [m]; field_simp [hp_pos.ne']
    have hm_le_p : m ≤ p := by
      suffices h : ∫ x in Ioi (0 : ℝ), x * g x ≤ p ^ 2 by
        dsimp only [m]; rw [inv_mul_le_iff₀ hp_pos]; nlinarith
      let ψ₁ : ℝ → ℝ := fun x ↦ Real.exp (-p⁻¹ * x)
      have hψ₁_0 : IntegrableOn ψ₁ (Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hp_pos)) 0
      have hψ₁_1 : IntegrableOn (fun x : ℝ ↦ x * ψ₁ x) (Ioi (0 : ℝ)) volume := by
        simpa [ψ₁] using integrableOn_pow_mul_exp_neg_mul_Ioi (inv_pos.mpr hp_pos) 1
      have hψ₁_int0 : ∫ x in Ioi (0 : ℝ), ψ₁ x = p := by
        rw [integral_exp_neg_mul_Ioi (inv_pos.mpr hp_pos), inv_inv]
      have hψ₁_int1 : ∫ x in Ioi (0 : ℝ), x * ψ₁ x = p ^ 2 := by
        simpa [ψ₁] using integral_mul_exp_neg_mul_Ioi (inv_pos.mpr hp_pos)
      let S₁ : Set ℝ := {x : ℝ | 0 ≤ x ∧ 1 * Real.exp (-p⁻¹ * x) ≤ g x}
      have hS₁_conv : Convex ℝ S₁ := convex_setOf_exp_le_of_isLogConcaveDensity hg one_pos p⁻¹
      have h0S₁ : (0 : ℝ) ∈ S₁ := ⟨le_rfl, by simp [hg0]⟩
      by_cases hbdd : BddAbove S₁
      · let c : ℝ := sSup S₁
        have hle_pt : ∀ x ∈ Ioi (0 : ℝ), (x - c) * (g x - ψ₁ x) ≤ 0 := fun x hx ↦ by
          have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
          rcases lt_trichotomy x c with hlt | rfl | hgt
          · obtain ⟨t, htS, hxt⟩ := exists_lt_of_lt_csSup ⟨0, h0S₁⟩ hlt
            have hxS : x ∈ S₁ := hS₁_conv.ordConnected.out h0S₁ htS ⟨hx0, hxt.le⟩
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le)
              (sub_nonneg.mpr (by simpa [ψ₁] using hxS.2))
          · simp
          · have hx_not : x ∉ S₁ := fun hm ↦ hgt.not_ge (le_csSup hbdd hm)
            have hle : g x - ψ₁ x ≤ 0 := by
              by_contra! hpos
              exact hx_not ⟨hx0, by simpa [ψ₁] using hpos.le⟩
            exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) hle
        have hnonpos : ∫ x in Ioi (0 : ℝ), (x - c) * (g x - ψ₁ x) ≤ 0 :=
          setIntegral_nonpos measurableSet_Ioi hle_pt
        have hcalc : ∫ x in Ioi (0 : ℝ), (x - c) * (g x - ψ₁ x) =
            (∫ x in Ioi (0 : ℝ), x * g x) - p ^ 2 := by
          have hrew : (fun x : ℝ ↦ (x - c) * (g x - ψ₁ x)) =
              fun x ↦ (x * g x - x * ψ₁ x) - c * (g x - ψ₁ x) := by ext x; ring
          rw [hrew, integral_sub_fn (f := fun x ↦ x * g x - x * ψ₁ x)
              (g := fun x ↦ c * (g x - ψ₁ x)) (hxg_int.sub hψ₁_1)
              ((hg_int.sub hψ₁_0).const_mul c),
            integral_sub_fn hxg_int hψ₁_1, integral_const_mul_sub_fn c hg_int hψ₁_0,
            hψ₁_int1, hψ₁_int0]
          change (∫ x in Ioi (0 : ℝ), x * g x) - p ^ 2 - c * (p - p) = _
          ring
        linarith
      · have hge_all : ∀ x ∈ Ioi (0 : ℝ), ψ₁ x ≤ g x := fun x hx ↦ by
          have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
          have hex : ∃ t ∈ S₁, x < t := by
            by_contra! hall
            exact hbdd ⟨x, hall⟩
          obtain ⟨t, htS, hxt⟩ := hex
          simpa [ψ₁] using (hS₁_conv.ordConnected.out h0S₁ htS ⟨hx0, hxt.le⟩).2
        have hdiff_zero : ∫ x in Ioi (0 : ℝ), (g x - ψ₁ x) = 0 := by
          rw [integral_sub_fn hg_int hψ₁_0, hψ₁_int0]; change p - p = 0; ring
        have hae_eq : (fun x : ℝ ↦ g x - ψ₁ x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
          (setIntegral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
              sub_nonneg.mpr (hge_all x hx))
            (hg_int.sub hψ₁_0)).mp hdiff_zero
        have heq1 : ∫ x in Ioi (0 : ℝ), x * g x = ∫ x in Ioi (0 : ℝ), x * ψ₁ x :=
          integral_congr_ae (hae_eq.mono fun x hx ↦ by
            have hgx : g x = ψ₁ x := sub_eq_zero.mp hx
            dsimp only; rw [hgx])
        rw [heq1, hψ₁_int1]
    have hI₂_le : ∫ x in Ioi (0 : ℝ), x ^ 2 * g x ≤ 2 * p * m ^ 2 := by
      let φp : ℝ → ℝ := fun x ↦ p⁻¹ * g x
      let ψp : ℝ → ℝ := fun x ↦ m⁻¹ * Real.exp (-m⁻¹ * x)
      have hφ_int0 : IntegrableOn φp (Ioi (0 : ℝ)) volume := hg_int.const_mul p⁻¹
      have hφ_int1 : IntegrableOn (fun x : ℝ ↦ x * φp x) (Ioi (0 : ℝ)) volume :=
        IntegrableOn.congr_fun (hxg_int.const_mul p⁻¹)
          (fun _ _ ↦ by dsimp only [φp]; ring) measurableSet_Ioi
      have hφ_int2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * φp x) (Ioi (0 : ℝ)) volume :=
        IntegrableOn.congr_fun (hx2g_int.const_mul p⁻¹)
          (fun _ _ ↦ by dsimp only [φp]; ring) measurableSet_Ioi
      have hψ_int0 : IntegrableOn ψp (Ioi (0 : ℝ)) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hm_pos)) 0).const_mul m⁻¹
      have hψ_int1 : IntegrableOn (fun x : ℝ ↦ x * ψp x) (Ioi (0 : ℝ)) volume :=
        IntegrableOn.congr_fun
          ((integrableOn_pow_mul_exp_neg_mul_Ioi (inv_pos.mpr hm_pos) 1).const_mul m⁻¹)
          (fun _ _ ↦ by dsimp only [ψp]; ring) measurableSet_Ioi
      have hψ_int2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * ψp x) (Ioi (0 : ℝ)) volume :=
        IntegrableOn.congr_fun
          ((integrableOn_pow_mul_exp_neg_mul_Ioi (inv_pos.mpr hm_pos) 2).const_mul m⁻¹)
          (fun _ _ ↦ by dsimp only [ψp]; ring) measurableSet_Ioi
      have hφ_val0 : ∫ x in Ioi (0 : ℝ), φp x = 1 := by
        dsimp only [φp]; rw [integral_const_mul]
        change p⁻¹ * p = 1; exact inv_mul_cancel₀ hp_pos.ne'
      have hφ_val1 : ∫ x in Ioi (0 : ℝ), x * φp x = m := by
        rw [show (fun x : ℝ ↦ x * φp x) = fun x ↦ p⁻¹ * (x * g x) from funext fun _ ↦ by ring,
          integral_const_mul]
      have hψ_val0 : ∫ x in Ioi (0 : ℝ), ψp x = 1 := by
        dsimp only [ψp]; rw [integral_const_mul, integral_exp_neg_mul_Ioi (inv_pos.mpr hm_pos),
          inv_inv, inv_mul_cancel₀ hm_pos.ne']
      have hψ_val1 : ∫ x in Ioi (0 : ℝ), x * ψp x = m := by
        rw [show (fun x : ℝ ↦ x * ψp x) = fun x ↦ m⁻¹ * (x * Real.exp (-m⁻¹ * x)) from
          funext fun _ ↦ by dsimp only [ψp]; ring, integral_const_mul,
          integral_mul_exp_neg_mul_Ioi (inv_pos.mpr hm_pos), inv_inv]
        field_simp [hm_pos.ne']
      have hψ_val2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * ψp x = 2 * m ^ 2 := by
        rw [show (fun x : ℝ ↦ x ^ 2 * ψp x) = fun x ↦ m⁻¹ * (x ^ 2 * Real.exp (-m⁻¹ * x)) from
          funext fun _ ↦ by dsimp only [ψp]; ring, integral_const_mul,
          integral_sq_mul_exp_neg_mul_Ioi (inv_pos.mpr hm_pos), inv_inv]
        field_simp [hm_pos.ne']
      suffices hφ_val2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * φp x ≤ 2 * m ^ 2 by
        rw [show (fun x : ℝ ↦ x ^ 2 * φp x) = fun x ↦ p⁻¹ * (x ^ 2 * g x) from
          funext fun _ ↦ by dsimp only [φp]; ring,
          integral_const_mul, inv_mul_le_iff₀ hp_pos] at hφ_val2
        linarith
      let S₂ : Set ℝ := {x : ℝ | 0 ≤ x ∧ (p * m⁻¹) * Real.exp (-m⁻¹ * x) ≤ g x}
      have hS₂_conv : Convex ℝ S₂ :=
        convex_setOf_exp_le_of_isLogConcaveDensity hg (mul_pos hp_pos (inv_pos.mpr hm_pos)) m⁻¹
      have hmem_S₂ : ∀ x, x ∈ S₂ ↔ 0 ≤ x ∧ ψp x ≤ φp x := fun x ↦ by
        simp only [S₂, mem_ofPred_eq, ψp, φp]
        exact and_congr_right fun _ ↦ by rw [mul_assoc]; exact (le_inv_mul_iff₀ hp_pos).symm
      have hS₂_ne : S₂.Nonempty := by
        by_contra hnone
        have hlt_all : ∀ x ∈ Ioi (0 : ℝ), φp x < ψp x := fun x hx ↦ by
          by_contra! hge; exact hnone ⟨x, (hmem_S₂ x).mpr ⟨(mem_Ioi.mp hx).le, hge⟩⟩
        have hdiff_zero : ∫ x in Ioi (0 : ℝ), (ψp x - φp x) = 0 := by
          rw [integral_sub_fn hψ_int0 hφ_int0, hψ_val0, hφ_val0, sub_self]
        have hae_eq : (fun x : ℝ ↦ ψp x - φp x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
          (setIntegral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Ioi
              fun x hx ↦ sub_nonneg.mpr (hlt_all x hx).le) (hψ_int0.sub hφ_int0)).mp hdiff_zero
        have hne_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < ψp x - φp x :=
          ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ sub_pos.mpr (hlt_all x hx)
        have hbot : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), False := by
          filter_upwards [hae_eq, hne_ae] with x h0 hpos; exact hpos.ne' h0
        have h0_lt : 0 < volume (Ioi (0 : ℝ)) := by simp
        exact h0_lt.ne' (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hbot)
      have hS₂_bddBelow : BddBelow S₂ := ⟨0, fun _ hx ↦ hx.1⟩
      let a : ℝ := sInf S₂
      by_cases hbdd : BddAbove S₂
      · let b : ℝ := sSup S₂
        have hpt : ∀ x ∈ Ioi (0 : ℝ), (x - a) * (x - b) * (φp x - ψp x) ≤ 0 := fun x hx ↦ by
          by_cases hxa : x < a
          · have hx_not : x ∉ S₂ := fun hm ↦ hxa.not_ge (csInf_le hS₂_bddBelow hm)
            have hle : φp x - ψp x ≤ 0 := by
              by_contra! hpos
              exact hx_not ((hmem_S₂ x).mpr ⟨(mem_Ioi.mp hx).le, sub_pos.mp hpos |>.le⟩)
            have hab : a ≤ b := csInf_le_csSup hS₂_ne hS₂_bddBelow hbdd
            exact mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa.le) (by linarith)) hle
          · push Not at hxa
            rcases hxa.eq_or_lt with rfl | hax
            · simp
            · rcases lt_trichotomy x b with hxb | rfl | hbx
              · obtain ⟨t₁, ht₁, htx₁⟩ := exists_lt_of_csInf_lt hS₂_ne hax
                obtain ⟨t₂, ht₂, htx₂⟩ := exists_lt_of_lt_csSup hS₂_ne hxb
                have hxS : x ∈ S₂ := hS₂_conv.ordConnected.out ht₁ ht₂ ⟨htx₁.le, htx₂.le⟩
                exact mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax.le)
                    (sub_nonpos.mpr hxb.le)) (sub_nonneg.mpr ((hmem_S₂ x).mp hxS).2)
              · simp
              · have hx_not : x ∉ S₂ := fun hm ↦ hbx.not_ge (le_csSup hbdd hm)
                have hle : φp x - ψp x ≤ 0 := by
                  by_contra! hpos
                  exact hx_not ((hmem_S₂ x).mpr ⟨(mem_Ioi.mp hx).le, sub_pos.mp hpos |>.le⟩)
                exact mul_nonpos_of_nonneg_of_nonpos
                  (mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hbx.le)) hle
        have hnonpos : ∫ x in Ioi (0 : ℝ), (x - a) * (x - b) * (φp x - ψp x) ≤ 0 :=
          setIntegral_nonpos measurableSet_Ioi hpt
        have hrew : (fun x : ℝ ↦ (x - a) * (x - b) * (φp x - ψp x)) =
            fun x ↦ ((x ^ 2 * φp x - x ^ 2 * ψp x) - (a + b) * (x * φp x - x * ψp x)) +
              (a * b) * (φp x - ψp x) := by ext x; ring
        rw [hrew, integral_add_fn
            (f := fun x ↦ (x ^ 2 * φp x - x ^ 2 * ψp x) - (a + b) * (x * φp x - x * ψp x))
            (g := fun x ↦ (a * b) * (φp x - ψp x))
            ((hφ_int2.sub hψ_int2).sub ((hφ_int1.sub hψ_int1).const_mul (a + b)))
            ((hφ_int0.sub hψ_int0).const_mul (a * b)),
          integral_sub_fn (f := fun x ↦ x ^ 2 * φp x - x ^ 2 * ψp x)
            (g := fun x ↦ (a + b) * (x * φp x - x * ψp x))
            (hφ_int2.sub hψ_int2) ((hφ_int1.sub hψ_int1).const_mul (a + b)),
          integral_sub_fn hφ_int2 hψ_int2, integral_const_mul_sub_fn (a + b) hφ_int1 hψ_int1,
          integral_const_mul_sub_fn (a * b) hφ_int0 hψ_int0,
          hφ_val1, hψ_val1, hφ_val0, hψ_val0, hψ_val2] at hnonpos
        linarith
      · have hpt : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (x - a) * (φp x - ψp x) := fun x hx ↦ by
          rcases lt_trichotomy x a with hxa | rfl | hax
          · have hx_not : x ∉ S₂ := fun hm ↦ hxa.not_ge (csInf_le hS₂_bddBelow hm)
            have hle : φp x - ψp x ≤ 0 := by
              by_contra! hpos
              exact hx_not ((hmem_S₂ x).mpr ⟨(mem_Ioi.mp hx).le, sub_pos.mp hpos |>.le⟩)
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa.le) hle
          · simp
          · obtain ⟨t₁, ht₁, htx₁⟩ := exists_lt_of_csInf_lt hS₂_ne hax
            have hex : ∃ t₂ ∈ S₂, x < t₂ := by
              by_contra! hall
              exact hbdd ⟨x, hall⟩
            obtain ⟨t₂, ht₂, htx₂⟩ := hex
            have hxS : x ∈ S₂ := hS₂_conv.ordConnected.out ht₁ ht₂ ⟨htx₁.le, htx₂.le⟩
            exact mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr ((hmem_S₂ x).mp hxS).2)
        have hrew : (fun x : ℝ ↦ (x - a) * (φp x - ψp x)) =
            fun x ↦ (x * φp x - x * ψp x) - a * (φp x - ψp x) := by ext x; ring
        have hint : IntegrableOn (fun x : ℝ ↦ (x - a) * (φp x - ψp x)) (Ioi (0 : ℝ)) volume := by
          rw [hrew]; exact (hφ_int1.sub hψ_int1).sub ((hφ_int0.sub hψ_int0).const_mul a)
        have hzero : ∫ x in Ioi (0 : ℝ), (x - a) * (φp x - ψp x) = 0 := by
          rw [hrew, integral_sub_fn (f := fun x ↦ x * φp x - x * ψp x)
              (g := fun x ↦ a * (φp x - ψp x))
              (hφ_int1.sub hψ_int1) ((hφ_int0.sub hψ_int0).const_mul a),
            integral_sub_fn hφ_int1 hψ_int1, integral_const_mul_sub_fn a hφ_int0 hψ_int0,
            hφ_val1, hψ_val1, hφ_val0, hψ_val0]
          ring
        have hae_prod : (fun x : ℝ ↦ (x - a) * (φp x - ψp x)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
          (setIntegral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Ioi hpt) hint).mp hzero
        have hae_ne : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ a :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        have hae_eq : φp =ᵐ[volume.restrict (Ioi (0 : ℝ))] ψp := by
          filter_upwards [hae_prod, hae_ne] with x hx hne
          exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne))
        have heq2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * φp x = ∫ x in Ioi (0 : ℝ), x ^ 2 * ψp x :=
          integral_congr_ae (hae_eq.mono fun x hx ↦ by
            have hfx : φp x = ψp x := hx
            dsimp only; rw [hfx])
        rw [heq2, hψ_val2]
    exact ⟨m, hm_pos.le, hm_le_p, hI₁_eq, hI₂_le⟩

private lemma variance_le_one_of_isLogConcaveDensity_zero_eq_one {g : ℝ → ℝ}
    (hg : IsLogConcaveDensity g) (hg0 : g 0 = 1) :
    ProbabilityTheory.variance id (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ≤ 1 := by
  let gneg : ℝ → ℝ := fun x ↦ g (-x)
  have hgneg_eq : gneg = g ∘ LinearIsometryEquiv.neg ℝ := rfl
  have hgneg : IsLogConcaveDensity gneg :=
    hgneg_eq ▸ hg.comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
  have hgneg0 : gneg 0 = 1 := by simp [gneg, hg0]
  obtain ⟨hp_nn, m₁, hm₁_nn, hm₁_le, hI₁_pos, hI₂_pos⟩ :=
    halfLine_moments_of_isLogConcaveDensity hg hg0
  obtain ⟨hm_nn, m₂, hm₂_nn, hm₂_le, hI₁_neg_raw, hI₂_neg_raw⟩ :=
    halfLine_moments_of_isLogConcaveDensity hgneg hgneg0
  set p₁ : ℝ := ∫ x in Ioi (0 : ℝ), g x
  set p₂ : ℝ := ∫ x in Ioi (0 : ℝ), gneg x
  have hneg_set : ∀ (f : ℝ → ℝ), ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f (-x) := by
    intro f
    rw [integral_Iic_eq_integral_Iio]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext; simp
    have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y : ℝ ↦ f (-y)) (Ioi (0 : ℝ))
    simpa [hpre] using he
  have hp_sum : p₂ + p₁ = 1 := by
    dsimp only [p₂, p₁]
    rw [← hneg_set g, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg.isProbabilityDensity.integrable.integrableOn
      hg.isProbabilityDensity.integrable.integrableOn, Iic_union_Ioi,
      setIntegral_univ, hg.isProbabilityDensity.integral_eq_one]
  have h1_int : Integrable (fun x : ℝ ↦ x * g x) volume := integrable_mul_of_isLogConcaveDensity hg
  have h2_int : Integrable (fun x : ℝ ↦ x ^ 2 * g x) volume :=
    integrable_sq_mul_of_isLogConcaveDensity hg
  have hI₁_neg : ∫ x in Iic (0 : ℝ), x * g x = -(p₂ * m₂) := by
    rw [hneg_set (fun x : ℝ ↦ x * g x)]
    have hrew : (fun x : ℝ ↦ (-x) * g (-x)) = fun x ↦ -(x * gneg x) := by ext x; simp [gneg]
    rw [hrew, integral_neg, hI₁_neg_raw]
  have hI₂_neg : ∫ x in Iic (0 : ℝ), x ^ 2 * g x ≤ 2 * p₂ * m₂ ^ 2 := by
    rw [hneg_set (fun x : ℝ ↦ x ^ 2 * g x)]
    simpa [gneg, neg_sq] using hI₂_neg_raw
  have h_tot1 : ∫ x : ℝ, x * g x = p₁ * m₁ - p₂ * m₂ := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1_int.integrableOn
        h1_int.integrableOn, hI₁_neg, hI₁_pos]
    ring
  have h_tot2 : ∫ x : ℝ, x ^ 2 * g x ≤ 2 * p₂ * m₂ ^ 2 + 2 * p₁ * m₁ ^ 2 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h2_int.integrableOn
        h2_int.integrableOn]
    linarith
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hν_lc : IsLogConcaveMeasure ν := hg.isLogConcaveMeasure_withDensity
  have hν_prob : IsProbabilityMeasure ν := hν_lc.1
  have hν_mem2 : MemLp id 2 ν := hν_lc.memLp_id_nat 2
  have hν_id : ∫ x : ℝ, x ∂ν = p₁ * m₁ - p₂ * m₂ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hg.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hg.isProbabilityDensity.nonneg _), smul_eq_mul, mul_comm]
      using h_tot1
  have hν_sq : ∫ x : ℝ, x ^ 2 ∂ν ≤ 2 * p₂ * m₂ ^ 2 + 2 * p₁ * m₁ ^ 2 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hg.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hg.isProbabilityDensity.nonneg _), smul_eq_mul, mul_comm]
      using h_tot2
  rw [variance_eq_sub hν_mem2]
  change (∫ x : ℝ, x ^ 2 ∂ν) - (∫ x : ℝ, x ∂ν) ^ 2 ≤ 1
  rw [hν_id]
  have hp₁_sub : 1 - p₁ = p₂ := by linarith
  have hp₂_sub : 1 - p₂ = p₁ := by linarith
  have hpoly : 2 * p₂ * m₂ ^ 2 + 2 * p₁ * m₁ ^ 2 - (p₁ * m₁ - p₂ * m₂) ^ 2 =
      p₂ * m₂ ^ 2 + p₁ * m₁ ^ 2 + p₁ * p₂ * (m₁ + m₂) ^ 2 := by
    calc 2 * p₂ * m₂ ^ 2 + 2 * p₁ * m₁ ^ 2 - (p₁ * m₁ - p₂ * m₂) ^ 2
        = p₂ * m₂ ^ 2 + p₁ * m₁ ^ 2 + p₁ * (1 - p₁) * m₁ ^ 2 +
            p₂ * (1 - p₂) * m₂ ^ 2 + 2 * p₁ * p₂ * m₁ * m₂ := by ring
      _ = p₂ * m₂ ^ 2 + p₁ * m₁ ^ 2 + p₁ * p₂ * (m₁ + m₂) ^ 2 := by
          rw [hp₁_sub, hp₂_sub]; ring
  have hm_sq₁ : m₁ ^ 2 ≤ p₁ ^ 2 := by nlinarith
  have hm_sq₂ : m₂ ^ 2 ≤ p₂ ^ 2 := by nlinarith
  have hm_sum_sq : (m₁ + m₂) ^ 2 ≤ 1 := by
    have : m₁ + m₂ ≤ 1 := by linarith
    have : 0 ≤ m₁ + m₂ := add_nonneg hm₁_nn hm₂_nn
    nlinarith
  have h_a : p₂ * m₂ ^ 2 ≤ p₂ ^ 3 := by
    calc p₂ * m₂ ^ 2 ≤ p₂ * p₂ ^ 2 := mul_le_mul_of_nonneg_left hm_sq₂ hm_nn
      _ = p₂ ^ 3 := by ring
  have h_b : p₁ * m₁ ^ 2 ≤ p₁ ^ 3 := by
    calc p₁ * m₁ ^ 2 ≤ p₁ * p₁ ^ 2 := mul_le_mul_of_nonneg_left hm_sq₁ hp_nn
      _ = p₁ ^ 3 := by ring
  have h_c : p₁ * p₂ * (m₁ + m₂) ^ 2 ≤ p₁ * p₂ := by
    calc p₁ * p₂ * (m₁ + m₂) ^ 2 ≤ p₁ * p₂ * 1 :=
          mul_le_mul_of_nonneg_left hm_sum_sq (mul_nonneg hp_nn hm_nn)
      _ = p₁ * p₂ := mul_one _
  have hcube : p₂ ^ 3 + p₁ ^ 3 + p₁ * p₂ = 1 - 2 * (p₁ * p₂) := by
    have hsum_cube : p₂ ^ 3 + p₁ ^ 3 = (p₂ + p₁) * (p₂ ^ 2 - p₂ * p₁ + p₁ ^ 2) := by ring
    have hsum_sq : p₂ ^ 2 - p₂ * p₁ + p₁ ^ 2 = (p₂ + p₁) ^ 2 - 3 * (p₁ * p₂) := by ring
    rw [hsum_cube, hsum_sq, hp_sum, one_mul, one_pow]; ring
  have hp₁₂_nn : 0 ≤ p₁ * p₂ := mul_nonneg hp_nn hm_nn
  linarith

/-- **Pointwise supremum-variance inequality for 1D log-concave densities**:
for any 1D log-concave probability density `φ : ℝ → ℝ` and any `m : ℝ`,
`φ m ^ 2 * Var[id; volume.withDensity (ENNReal.ofReal ∘ φ)] ≤ 1`. -/
theorem IsLogConcaveDensity.sq_mul_variance_le_one {φ : ℝ → ℝ}
    (hφ : IsLogConcaveDensity φ) (m : ℝ) :
    φ m ^ 2 * ProbabilityTheory.variance id
      (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) ≤ 1 := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
  rcases (hφ.isProbabilityDensity.nonneg m).eq_or_lt with h0 | hM_pos
  · simp [← h0]
  · set M : ℝ := φ m
    let g : ℝ → ℝ := fun u ↦ M⁻¹ * φ (m + M⁻¹ * u)
    have hg0 : g 0 = 1 := by simp [g, M, inv_mul_cancel₀ hM_pos.ne']
    have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u ↦
      mul_nonneg (inv_nonneg.mpr hM_pos.le) (hφ.isProbabilityDensity.nonneg _)
    have hg_int : Integrable g volume := by
      have hshift : Integrable (fun y : ℝ ↦ φ (m + y)) volume := by
        simpa [add_comm] using hφ.isProbabilityDensity.integrable.comp_add_right m
      exact (hshift.comp_mul_left' (inv_ne_zero hM_pos.ne')).const_mul M⁻¹
    have hg_tot : ∫ u : ℝ, g u = 1 := by
      dsimp only [g]
      have hsmul : ∫ u : ℝ, φ (m + M⁻¹ * u) = |M⁻¹|⁻¹ * ∫ y : ℝ, φ (m + y) := by
        simpa [smul_eq_mul] using
          Measure.integral_comp_smul (volume : Measure ℝ) (fun y : ℝ ↦ φ (m + y)) M⁻¹
      rw [integral_const_mul, hsmul, abs_inv, abs_of_pos hM_pos, inv_inv,
        integral_add_left_eq_self φ m, hφ.isProbabilityDensity.integral_eq_one, mul_one,
        inv_mul_cancel₀ hM_pos.ne']
    have hg_lc : TauCeti.LogConcave fun u : ℝ ↦ ENNReal.ofReal (g u) := by
      rw [TauCeti.logConcave_def]
      intro x y a b ha hb hab
      have haff : m + M⁻¹ * (a • x + b • y) =
          a • (m + M⁻¹ * x) + b • (m + M⁻¹ * y) := by
        simp only [smul_eq_mul]
        calc m + M⁻¹ * (a * x + b * y)
            = (a + b) * m + M⁻¹ * (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (m + M⁻¹ * x) + b * (m + M⁻¹ * y) := by ring
      have hg_eq : ∀ u, ENNReal.ofReal (g u) =
          ENNReal.ofReal M⁻¹ * ENNReal.ofReal (φ (m + M⁻¹ * u)) := fun u ↦
        ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)
      rw [hg_eq x, hg_eq y, hg_eq (a • x + b • y), haff,
        ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb]
      calc ENNReal.ofReal M⁻¹ ^ a * ENNReal.ofReal (φ (m + M⁻¹ * x)) ^ a *
            (ENNReal.ofReal M⁻¹ ^ b * ENNReal.ofReal (φ (m + M⁻¹ * y)) ^ b)
          = (ENNReal.ofReal M⁻¹ ^ a * ENNReal.ofReal M⁻¹ ^ b) *
            (ENNReal.ofReal (φ (m + M⁻¹ * x)) ^ a * ENNReal.ofReal (φ (m + M⁻¹ * y)) ^ b) := by
              ring
        _ ≤ ENNReal.ofReal M⁻¹ * ENNReal.ofReal (φ (a • (m + M⁻¹ * x) + b • (m + M⁻¹ * y))) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
            exact mul_le_mul_of_nonneg_left (hφ.logConcave.rpow_mul_rpow_le ha hb hab) (bot_le)
    have hg_dens : IsLogConcaveDensity g :=
      isLogConcaveDensity_iff.mpr ⟨⟨hg_nn, hg_int, hg_tot⟩, hg_lc⟩
    let ν : Measure ℝ := volume.withDensity fun u ↦ ENNReal.ofReal (g u)
    let A : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ M hM_pos.ne').toContinuousLinearEquiv
    have hdet : |(LinearMap.det (A : ℝ →ₗ[ℝ] ℝ))⁻¹| = M⁻¹ := by
      have hdetA : LinearMap.det (A : ℝ →ₗ[ℝ] ℝ) = M := by
        change LinearMap.det (M • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = M; simp
      rw [hdetA, abs_of_pos (inv_pos.mpr hM_pos)]
    have hA_symm (v : ℝ) : A.symm v = M⁻¹ * v := rfl
    have hmap : μ.map (fun x : ℝ ↦ -(M * m) + A x) = ν := by
      rw [Measure.map_affine_withDensity volume A (-(M * m))]
      congr 1; ext u
      rw [hdet, hA_symm, sub_neg_eq_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne',
        one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le), add_comm (M⁻¹ * u) m]
    have _ : IsProbabilityMeasure μ := hφ.isProbabilityDensity.isProbabilityMeasure_withDensity
    have hvar_eq : ProbabilityTheory.variance id ν =
        M ^ 2 * ProbabilityTheory.variance id μ := by
      have hmap' : ProbabilityTheory.variance id (μ.map (fun x : ℝ ↦ -(M * m) + M * x)) =
          ProbabilityTheory.variance id ν := by
        simpa [show ∀ x : ℝ, A x = M * x from fun _ ↦ rfl] using
          congrArg (ProbabilityTheory.variance id) hmap
      rw [← hmap', variance_map measurable_id.aemeasurable (by fun_prop),
        Function.id_comp, variance_const_add (by fun_prop), variance_const_mul]
      rfl
    rw [← hvar_eq]
    exact variance_le_one_of_isLogConcaveDensity_zero_eq_one hg_dens hg0

end SupremumVariance

end MeasureTheory

/-! ### 2. Bobkov–Chistyakov interval anti-concentration -/

section IntervalAntiConcentration

namespace MeasureTheory

/-- Every 1D log-concave probability measure has strictly positive variance. -/
theorem IsLogConcaveMeasure.variance_id_pos {μ : Measure ℝ} (hμ : IsLogConcaveMeasure μ) :
    0 < ProbabilityTheory.variance id μ := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  refine (variance_nonneg id μ).lt_of_ne' fun h0 ↦ ?_
  have hae : ∀ᵐ x ∂μ, id x = μ[id] := ae_eq_integral_of_variance_eq_zero hμ.memLp_id_two h0
  have hsing1 : μ {μ[id]} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton (μ[id]))).mp (ae_iff.mp hae)
  obtain ⟨_, f, _, _, hμf⟩ := hμ
  exact one_ne_zero (hsing1.symm.trans ((hμf ▸ withDensity_absolutelyContinuous volume f)
    Real.volume_singleton))

/-- Guarded supremum bound `φ m ≤ (√(Var[id; μ_φ]))⁻¹` for any 1D log-concave density `φ`. -/
theorem IsLogConcaveDensity.le_inv_sqrt_variance {φ : ℝ → ℝ}
    (hφ : IsLogConcaveDensity φ) (m : ℝ) :
    φ m ≤ (Real.sqrt (ProbabilityTheory.variance id
      (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))))⁻¹ := by
  have hvar_pos : 0 < ProbabilityTheory.variance id
      (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) :=
    hφ.isLogConcaveMeasure_withDensity.variance_id_pos
  have h1 : φ m ^ 2 ≤ (ProbabilityTheory.variance id
      (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hvar_pos]
    exact hφ.sq_mul_variance_le_one m
  calc φ m = Real.sqrt (φ m ^ 2) := (Real.sqrt_sq (hφ.isProbabilityDensity.nonneg m)).symm
    _ ≤ Real.sqrt ((ProbabilityTheory.variance id
          (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)))⁻¹) := Real.sqrt_le_sqrt h1
    _ = (Real.sqrt (ProbabilityTheory.variance id
          (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))))⁻¹ := Real.sqrt_inv _

end MeasureTheory

namespace ProbabilityTheory

/-- Exact variance of the conditional uniform distribution `volume[|Set.Icc a b]` for `a < b`:
`Var[id; volume[|Set.Icc a b]] = (b - a) ^ 2 / 12`. -/
theorem variance_id_cond_Icc {a b : ℝ} (hab : a < b) :
    variance id (volume[|Set.Icc a b]) = (b - a) ^ 2 / 12 := by
  let μ : Measure ℝ := volume[|Set.Icc a b]
  have hvol_pos : volume (Set.Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hprob : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hvol_pos
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hcond_int (f : ℝ → ℝ) : ∫ x, f x ∂μ = (b - a)⁻¹ * ∫ x in Set.Icc a b, f x := by
    dsimp only [μ, ProbabilityTheory.cond]
    rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
  have hdiff : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hmean : μ[id] = (a + b) / 2 := by
    rw [hcond_int id, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    simp only [id_eq, integral_id]; field_simp; ring
  rw [variance_eq_integral measurable_id.aemeasurable, hcond_int, hmean,
    integral_Icc_eq_integral_Ioc]
  simp only [id_eq]
  rw [← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y ^ 2) ((a + b) / 2), integral_pow,
    show b - (a + b) / 2 = (b - a) / 2 by ring, show a - (a + b) / 2 = -((b - a) / 2) by ring]
  field_simp; ring

end ProbabilityTheory

namespace MeasureTheory

/-- Variance of a random variable uniformly distributed on `[a, b]` (`a < b`) is
`(b - a) ^ 2 / 12`. -/
theorem pdf.IsUniform.variance_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hab : a < b) (hX : pdf.IsUniform X (Set.Icc a b) P) :
    ProbabilityTheory.variance X P = (b - a) ^ 2 / 12 := by
  rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_cond_Icc hab]

/-- Pushforward law of a random variable uniformly distributed on `[a, b]` (`a < b`) is a
log-concave probability measure. -/
theorem pdf.IsUniform.isLogConcaveMeasure_map_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX : pdf.IsUniform X (Set.Icc a b) P) :
    IsLogConcaveMeasure (P.map X) := by
  rw [hX.map_eq]
  change IsLogConcaveMeasure ((volume (Set.Icc a b))⁻¹ • volume.restrict (Set.Icc a b))
  exact isLogConcaveMeasure_uniform (convex_Icc a b)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private lemma isLogConcaveDensity_densityConv {f g : ℝ → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf : IsLogConcaveDensity f) (hg : IsLogConcaveDensity g)
    (hconv_int : ∀ z : ℝ, Integrable (fun y : ℝ ↦ f y * g (z - y)) volume) :
    IsLogConcaveDensity (InformationTheory.densityConv f g) := by
  refine isLogConcaveDensity_iff.mpr
    ⟨InformationTheory.isProbabilityDensity_densityConv hf.isProbabilityDensity
      hg.isProbabilityDensity, ?_⟩
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f p.2) * ENNReal.ofReal (g (p.1 - p.2))
  have hK_meas : Measurable K :=
    (hf_meas.ennreal_ofReal.comp measurable_snd).mul
      (hg_meas.ennreal_ofReal.comp (measurable_fst.sub measurable_snd))
  have hK_lc : TauCeti.LogConcave K :=
    (hf.logConcave.comp_affineMap (LinearMap.snd ℝ ℝ ℝ).toAffineMap).mul
      (hg.logConcave.comp_affineMap (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap)
  have hm_lc := hK_lc.lintegral_prod_right
    (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume ℝ h0 h1) hK_meas
  have hm_eq : (fun z : ℝ ↦ ∫⁻ y : ℝ, K (z, y)) =
      fun z ↦ ENNReal.ofReal (InformationTheory.densityConv f g z) := by
    ext z
    rw [InformationTheory.densityConv_apply,
      ofReal_integral_eq_lintegral_ofReal (hconv_int z)
        (ae_of_all _ fun y ↦ mul_nonneg (hf.isProbabilityDensity.nonneg y)
          (hg.isProbabilityDensity.nonneg (z - y)))]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hf.isProbabilityDensity.nonneg y)).symm
  exact hm_eq ▸ hm_lc

/-- **Bobkov–Chistyakov interval anti-concentration inequality**: for any 1D log-concave
probability measure `μ`, any `x : ℝ`, and any `t ≥ 0`,
`μ.real (Set.Icc x (x + t)) ≤ t / √(Var[id; μ] + t ^ 2 / 12)`. -/
theorem IsLogConcaveMeasure.measureReal_Icc_le {μ : Measure ℝ} (hμ : IsLogConcaveMeasure μ)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Set.Icc x (x + t)) ≤
      t / Real.sqrt (ProbabilityTheory.variance id μ + t ^ 2 / 12) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  rcases ht.eq_or_lt with rfl | ht_pos
  · obtain ⟨_, f, _, _, hμf⟩ := hμ
    have h0 : μ (Set.Icc x (x + 0)) = 0 := by
      rw [add_zero, Set.Icc_self]
      exact (hμf ▸ withDensity_absolutelyContinuous volume f) Real.volume_singleton
    rw [measureReal_def, h0]; simp
  · obtain ⟨φ, hφ, hμ_eq⟩ := (isLogConcaveMeasure_iff_exists_isLogConcaveDensity μ).mp hμ
    let φ₀ : ℝ → ℝ := (interior (Function.support φ)).indicator φ
    have hφ₀_meas : Measurable φ₀ := hφ.measurable_indicator_interior_support
    have hφ₀_lc : IsLogConcaveDensity φ₀ := hφ.indicator_interior_support
    have hμ_eq₀ : μ = volume.withDensity fun y ↦ ENNReal.ofReal (φ₀ y) :=
      hμ_eq.trans (withDensity_congr_ae
        (hφ.indicator_interior_support_ae_eq.symm.mono fun _ hy ↦ congrArg ENNReal.ofReal hy))
    let I : Set ℝ := Set.Icc (-t / 2) (t / 2)
    let u : ℝ → ℝ := I.indicator (fun _ ↦ t⁻¹)
    have hu_meas : Measurable u := measurable_const.indicator measurableSet_Icc
    have hu_nn : ∀ s : ℝ, 0 ≤ u s := fun s ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ht_pos.le) s
    have hu_int : Integrable u volume := (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    have hu_tot : ∫ s : ℝ, u s = 1 := by
      dsimp only [u]; rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith), show t / 2 - -t / 2 = t by ring]
      exact mul_inv_cancel₀ ht_pos.ne'
    have hu_lc : IsLogConcaveDensity u := by
      refine isLogConcaveDensity_iff.mpr ⟨⟨hu_nn, hu_int, hu_tot⟩, ?_⟩
      rw [show (fun s : ℝ ↦ ENNReal.ofReal (u s)) = I.indicator (fun _ ↦ ENNReal.ofReal t⁻¹) from
        funext fun s ↦ by by_cases hs : s ∈ I <;> simp [u, hs]]
      exact (convex_Icc (-t / 2) (t / 2)).logConcave_indicator _
    let ν : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (u s)
    have hν_eq : ν = volume[|I] := by
      have hvol_I : volume I = ENNReal.ofReal t := by rw [Real.volume_Icc]; congr 1; ring
      dsimp only [ν, ProbabilityTheory.cond]
      rw [show (fun s : ℝ ↦ ENNReal.ofReal (u s)) = I.indicator ((volume I)⁻¹ • 1) from
          funext fun s ↦ by by_cases hs : s ∈ I <;>
            simp [u, hs, hvol_I, ENNReal.ofReal_inv_of_pos ht_pos],
        withDensity_indicator measurableSet_Icc, withDensity_smul _ measurable_one, withDensity_one]
    have hν_lc : IsLogConcaveMeasure ν := hu_lc.isLogConcaveMeasure_withDensity
    let g : ℝ → ℝ := InformationTheory.densityConv φ₀ u
    have hconv_int : ∀ z : ℝ, Integrable (fun y : ℝ ↦ φ₀ y * u (z - y)) volume := fun z ↦ by
      refine (hφ₀_lc.isProbabilityDensity.integrable.const_mul t⁻¹).mono'
        ((hφ₀_meas.mul (hu_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hφ₀_lc.isProbabilityDensity.nonneg y) (hu_nn _)),
        mul_comm t⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (hφ₀_lc.isProbabilityDensity.nonneg y)
      dsimp only [u]; by_cases hy : z - y ∈ I <;> simp [hy, ht_pos.le]
    have hg_lc : IsLogConcaveDensity g :=
      isLogConcaveDensity_densityConv hφ₀_meas hu_meas hφ₀_lc hu_lc hconv_int
    have hg_val : g (x + t / 2) = t⁻¹ * μ.real (Set.Icc x (x + t)) := by
      have hker : (fun y : ℝ ↦ φ₀ y * u (x + t / 2 - y)) =
          (Set.Icc x (x + t)).indicator (fun y ↦ t⁻¹ * φ₀ y) := by
        ext y
        have hmem : x + t / 2 - y ∈ I ↔ y ∈ Set.Icc x (x + t) := by
          simp only [I, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hy : y ∈ Set.Icc x (x + t)
        · simp [u, hmem.mpr hy, hy, mul_comm]
        · simp [u, mt hmem.mp hy, hy]
      dsimp only [g]
      rw [InformationTheory.densityConv_apply, hker, integral_indicator measurableSet_Icc, hμ_eq₀,
        withDensity_real_apply_eq_integral hφ₀_meas.ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) measurableSet_Icc.nullMeasurableSet,
        show (fun y : ℝ ↦ (ENNReal.ofReal (φ₀ y)).toReal) = φ₀ from
          funext fun y ↦ ENNReal.toReal_ofReal (hφ₀_lc.isProbabilityDensity.nonneg y)]
      exact integral_smul t⁻¹ _
    have hvar_sum :
        ProbabilityTheory.variance id (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) =
          ProbabilityTheory.variance id μ + t ^ 2 / 12 := by
      rw [show (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) = μ ∗ ν from hμ_eq₀ ▸
          (InformationTheory.withDensity_densityConv_real hφ₀_lc.isProbabilityDensity
            hu_lc.isProbabilityDensity).symm,
        Measure.conv, variance_map measurable_id.aemeasurable measurable_add.aemeasurable,
        Function.id_comp]
      let _ : IsProbabilityMeasure ν := hν_lc.1
      change ProbabilityTheory.variance (fun p : ℝ × ℝ ↦ id p.1 + id p.2) (μ.prod ν) = _
      rw [variance_add_prod hμ.memLp_id_two hν_lc.memLp_id_two, hν_eq,
        variance_id_cond_Icc (by linarith : -t / 2 < t / 2)]
      ring_nf
    have hsup := hg_lc.sq_mul_variance_le_one (x + t / 2)
    rw [hg_val, hvar_sum, mul_pow, inv_pow] at hsup
    have hV_pos : 0 < ProbabilityTheory.variance id μ + t ^ 2 / 12 := by
      linarith [hμ.variance_id_pos, sq_nonneg t]
    have hsq_le : μ.real (Set.Icc x (x + t)) ^ 2 ≤
        t ^ 2 / (ProbabilityTheory.variance id μ + t ^ 2 / 12) := by
      refine (le_div_iff₀ hV_pos).mpr ((div_le_one (pow_pos ht_pos 2)).mp ?_)
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hsup
    calc μ.real (Set.Icc x (x + t))
        = Real.sqrt (μ.real (Set.Icc x (x + t)) ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt (t ^ 2 / (ProbabilityTheory.variance id μ + t ^ 2 / 12)) :=
          Real.sqrt_le_sqrt hsq_le
      _ = t / Real.sqrt (ProbabilityTheory.variance id μ + t ^ 2 / 12) := by
          rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht_pos.le]

/-- Simplified Bobkov–Chistyakov interval bound without the `+ t ^ 2 / 12` term:
`μ.real (Set.Icc x (x + t)) ≤ t / √(Var[id; μ])`. -/
theorem IsLogConcaveMeasure.measureReal_Icc_le_div_sqrt_variance {μ : Measure ℝ}
    (hμ : IsLogConcaveMeasure μ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Set.Icc x (x + t)) ≤ t / Real.sqrt (ProbabilityTheory.variance id μ) := by
  have h1 := hμ.measureReal_Icc_le x ht
  have hvar_pos : 0 < ProbabilityTheory.variance id μ := hμ.variance_id_pos
  have hsqrt_le : Real.sqrt (ProbabilityTheory.variance id μ) ≤
      Real.sqrt (ProbabilityTheory.variance id μ + t ^ 2 / 12) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  exact h1.trans (div_le_div_of_nonneg_left ht (Real.sqrt_pos.mpr hvar_pos) hsqrt_le)

/-- **Closed small-ball anti-concentration for 1D log-concave measures**:
`μ.real {z | |z - b| ≤ t} ≤ 2 * t / √(Var[id; μ])`. -/
theorem IsLogConcaveMeasure.measureReal_abs_sub_le_le {μ : Measure ℝ}
    (hμ : IsLogConcaveMeasure μ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {z : ℝ | |z - b| ≤ t} ≤ 2 * t / Real.sqrt (ProbabilityTheory.variance id μ) := by
  have hset : {z : ℝ | |z - b| ≤ t} = Set.Icc (b - t) ((b - t) + 2 * t) := by
    ext z; simp only [mem_ofPred_eq, abs_sub_le_iff, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset]
  exact hμ.measureReal_Icc_le_div_sqrt_variance (b - t) (by linarith)

/-- **Open small-ball anti-concentration for 1D log-concave measures**:
`μ.real {z | |z - b| < t} ≤ 2 * t / √(Var[id; μ])`. -/
theorem IsLogConcaveMeasure.measureReal_abs_sub_lt_le {μ : Measure ℝ}
    (hμ : IsLogConcaveMeasure μ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {z : ℝ | |z - b| < t} ≤ 2 * t / Real.sqrt (ProbabilityTheory.variance id μ) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmono : μ.real {z : ℝ | |z - b| < t} ≤ μ.real {z : ℝ | |z - b| ≤ t} :=
    measureReal_mono (fun _ hz ↦ (mem_ofPred_eq.mp hz).le) (measure_ne_top μ _)
  exact hmono.trans (hμ.measureReal_abs_sub_le_le b ht)

end MeasureTheory

end IntervalAntiConcentration

/-! ### 3. Independent finite-sum anti-concentration corollaries -/

namespace ProbabilityTheory

section IndependentSums

/-- The pushforward law of a nonempty finite sum of independent random variables with log-concave
laws is log-concave. -/
theorem iIndepFun.isLogConcaveMeasure_map_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} (hIndep : iIndepFun X P)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hlc : ∀ i ∈ s, MeasureTheory.IsLogConcaveMeasure (P.map (X i))) :
    MeasureTheory.IsLogConcaveMeasure (P.map fun ω ↦ ∑ i ∈ s, X i ω) := by
  let _ : Nonempty s := hs.to_subtype
  let Y : s → Ω → ℝ := fun i ω ↦ X i.val ω
  have hY_indep : iIndepFun Y P := hIndep.precomp Subtype.coe_injective
  have hY_law : ∀ i : s, HasLaw (Y i) (P.map (Y i)) P := fun i ↦ ⟨hX i.val i.property, rfl⟩
  have hsum_law := InformationTheory.hasLaw_sum_of_iIndepFun hY_indep hY_law
  have hsum_eq : (fun ω ↦ ∑ i ∈ s, X i ω) = fun ω ↦ ∑ i : s, Y i ω := by
    ext ω; exact (Finset.sum_attach s (fun i ↦ X i ω)).symm
  rw [hsum_eq, hsum_law.map_eq]
  exact MeasureTheory.IsLogConcaveMeasure.piMeasureConv fun i ↦ hlc i.val i.property

/-- Interval anti-concentration for a nonempty finite sum of independent random variables with
log-concave marginals. -/
theorem iIndepFun.measureReal_sum_mem_Icc_le_of_isLogConcaveMeasure
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} (hIndep : iIndepFun X P) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hlc : ∀ i ∈ s, MeasureTheory.IsLogConcaveMeasure (P.map (X i)))
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, X i ω ∈ Set.Icc x (x + t)} ≤
      t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, X i ω) P + t ^ 2 / 12) := by
  have hsum_ae : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    (Finset.aemeasurable_sum s fun i hi ↦ hX i hi).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)
  have hmap_lc := hIndep.isLogConcaveMeasure_map_sum hs hX hlc
  have hmeas : P.real {ω | ∑ i ∈ s, X i ω ∈ Set.Icc x (x + t)} =
      (P.map fun ω ↦ ∑ i ∈ s, X i ω).real (Set.Icc x (x + t)) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hsum_ae measurableSet_Icc]
    rfl
  rw [hmeas, ← variance_id_map hsum_ae]
  exact hmap_lc.measureReal_Icc_le x ht

/-- Closed small-ball anti-concentration for a nonempty finite sum of independent random variables
with log-concave marginals. -/
theorem iIndepFun.measureReal_sum_abs_sub_le_le_of_isLogConcaveMeasure
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} (hIndep : iIndepFun X P) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hlc : ∀ i ∈ s, MeasureTheory.IsLogConcaveMeasure (P.map (X i)))
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, X i ω - y| ≤ t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, X i ω) P) := by
  have hsum_ae : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    (Finset.aemeasurable_sum s fun i hi ↦ hX i hi).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)
  have hmap_lc := hIndep.isLogConcaveMeasure_map_sum hs hX hlc
  have hmeas : P.real {ω | |∑ i ∈ s, X i ω - y| ≤ t} =
      (P.map fun ω ↦ ∑ i ∈ s, X i ω).real {z : ℝ | |z - y| ≤ t} := by
    have hset : MeasurableSet {z : ℝ | |z - y| ≤ t} :=
      (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hsum_ae hset]
    rfl
  rw [hmeas, ← variance_id_map hsum_ae]
  exact hmap_lc.measureReal_abs_sub_le_le y ht

/-- Open small-ball anti-concentration for a nonempty finite sum of independent random variables
with log-concave marginals. -/
theorem iIndepFun.measureReal_sum_abs_sub_lt_le_of_isLogConcaveMeasure
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} (hIndep : iIndepFun X P) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hlc : ∀ i ∈ s, MeasureTheory.IsLogConcaveMeasure (P.map (X i)))
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, X i ω - y| < t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, X i ω) P) := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  exact (measureReal_mono (fun _ hz ↦ (mem_ofPred_eq.mp hz).le) (measure_ne_top P _)).trans
    (hIndep.measureReal_sum_abs_sub_le_le_of_isLogConcaveMeasure hs hX hlc y ht)

/-- Closed small-ball anti-concentration for a weighted sum `∑ i ∈ s, c i * X i ω` of independent
log-concave random variables, permitting zero coefficients `c i = 0` whenever at least one
coefficient in `s` is nonzero. -/
theorem iIndepFun.measureReal_sum_mul_abs_sub_le_le_of_isLogConcaveMeasure
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}
    {X : ι → Ω → ℝ} (hIndep : iIndepFun X P) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hlc : ∀ i ∈ s, MeasureTheory.IsLogConcaveMeasure (P.map (X i)))
    (c : ι → ℝ) (hc : ∃ i ∈ s, c i ≠ 0) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, c i * X i ω - y| ≤ t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, c i * X i ω) P) := by
  classical
  let s₀ : Finset ι := s.filter (fun i ↦ c i ≠ 0)
  have hs₀ : s₀.Nonempty := by obtain ⟨i, hi, hci⟩ := hc; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  have hsum_eq : ∀ ω : Ω, ∑ i ∈ s, c i * X i ω = ∑ i ∈ s₀, c i * X i ω := fun ω ↦ by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hci : c i = 0 <;> simp [hci]
  have hIndep_mul : iIndepFun (fun i ω ↦ c i * X i ω) P :=
    hIndep.comp (fun i x ↦ c i * x) (fun i ↦ measurable_const.mul measurable_id)
  have hX_mul : ∀ i ∈ s₀, AEMeasurable (fun ω ↦ c i * X i ω) P := fun i hi ↦
    (hX i (Finset.mem_filter.mp hi).1).const_mul (c i)
  have hlc_mul : ∀ i ∈ s₀,
      MeasureTheory.IsLogConcaveMeasure (P.map fun ω ↦ c i * X i ω) := fun i hi ↦ by
    have hi_s : i ∈ s := (Finset.mem_filter.mp hi).1
    let T : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfNeZero ℝ ℝ (c i) (Finset.mem_filter.mp hi).2
    have hT_cont : Continuous (T : ℝ → ℝ) := continuous_const.mul continuous_id
    have hmap : (P.map fun ω ↦ c i * X i ω) = (P.map (X i)).map T := by
      rw [AEMeasurable.map_map_of_aemeasurable hT_cont.measurable.aemeasurable (hX i hi_s)]; rfl
    rw [hmap]; exact (hlc i hi_s).map_linearEquiv T
  simpa only [hsum_eq] using
    hIndep_mul.measureReal_sum_abs_sub_le_le_of_isLogConcaveMeasure hs₀ hX_mul hlc_mul y ht

/-- Open small-ball anti-concentration for a weighted sum `∑ i ∈ s, c i * X i ω` of independent
log-concave random variables, permitting zero coefficients `c i = 0` whenever at least one
coefficient in `s` is nonzero. -/
theorem iIndepFun.measureReal_sum_mul_abs_sub_lt_le_of_isLogConcaveMeasure
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}
    {X : ι → Ω → ℝ} (hIndep : iIndepFun X P) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (hlc : ∀ i ∈ s, MeasureTheory.IsLogConcaveMeasure (P.map (X i)))
    (c : ι → ℝ) (hc : ∃ i ∈ s, c i ≠ 0) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, c i * X i ω - y| < t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, c i * X i ω) P) := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  exact (measureReal_mono (fun _ hz ↦ (mem_ofPred_eq.mp hz).le) (measure_ne_top P _)).trans
    (hIndep.measureReal_sum_mul_abs_sub_le_le_of_isLogConcaveMeasure hX hlc c hc y ht)

private lemma memLp_two_of_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (a b : ℝ) (hX : pdf.IsUniform X (Set.Icc a b) P) :
    MemLp X 2 P := by
  have hae : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b := by
    change P (X ⁻¹' (Set.Icc a b)ᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc.compl,
      hX.map_eq, ProbabilityTheory.cond_apply measurableSet_Icc]
    simp
  exact memLp_of_bounded hae hX.aemeasurable.aestronglyMeasurable 2

/-- Variance of a finite sum of independent random variables uniformly distributed on intervals
`[a i, b i]` (`a i < b i`). -/
theorem iIndepFun.variance_sum_of_isUniform_Icc {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P) :
    variance (fun ω ↦ ∑ i ∈ s, X i ω) P = ∑ i ∈ s, (b i - a i) ^ 2 / 12 := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hmem2 : ∀ i ∈ s, MemLp (X i) 2 P := fun i hi ↦
    memLp_two_of_isUniform_Icc (a i) (b i) (hX i hi)
  have hvar := IndepFun.variance_sum hmem2 (fun i _ j _ hij ↦ hIndep.indepFun hij)
  have hsum_eq : (∑ i ∈ s, X i) = fun ω ↦ ∑ i ∈ s, X i ω := by
    ext ω; exact Finset.sum_apply ω s X
  rw [← hsum_eq, hvar]
  refine Finset.sum_congr rfl fun i hi ↦ (hX i hi).variance_Icc (hab i hi)

/-- Variance of a weighted sum `∑ i ∈ s, c i * X i ω` of independent random variables uniformly
distributed on intervals `[a i, b i]` (`a i < b i`). -/
theorem iIndepFun.variance_sum_mul_of_isUniform_Icc {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P) (c : ι → ℝ) :
    variance (fun ω ↦ ∑ i ∈ s, c i * X i ω) P =
      (∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2) / 12 := by
  have _ : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ c i * X i ω
  have hmem2 : ∀ i ∈ s, MemLp (Y i) 2 P := fun i hi ↦
    (memLp_two_of_isUniform_Icc (a i) (b i) (hX i hi)).const_mul (c i)
  have hIndep_mul : iIndepFun Y P :=
    hIndep.comp (fun i x ↦ c i * x) (fun i ↦ measurable_const.mul measurable_id)
  have hvar := IndepFun.variance_sum hmem2 (fun i _ j _ hij ↦ hIndep_mul.indepFun hij)
  have hsum_eq : (∑ i ∈ s, Y i) = fun ω ↦ ∑ i ∈ s, c i * X i ω := by
    ext ω; exact Finset.sum_apply ω s Y
  rw [← hsum_eq, hvar, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only [Y]
  rw [variance_const_mul, (hX i hi).variance_Icc (hab i hi)]
  ring

/-- Interval anti-concentration for a nonempty finite sum of independent random variables
uniformly distributed on `[a i, b i]`. -/
theorem iIndepFun.measureReal_sum_mem_Icc_le_of_isUniform_Icc
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, X i ω ∈ Set.Icc x (x + t)} ≤
      t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, X i ω) P + t ^ 2 / 12) :=
  hIndep.measureReal_sum_mem_Icc_le_of_isLogConcaveMeasure hs
    (fun i hi ↦ (hX i hi).aemeasurable)
    (fun i hi ↦ (hX i hi).isLogConcaveMeasure_map_Icc (hab i hi)) x ht

/-- Closed small-ball anti-concentration for a nonempty finite sum of independent random variables
uniformly distributed on `[a i, b i]` (variance-denominator form). -/
theorem iIndepFun.measureReal_sum_abs_sub_le_le_of_isUniform_Icc
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, X i ω - y| ≤ t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, X i ω) P) :=
  hIndep.measureReal_sum_abs_sub_le_le_of_isLogConcaveMeasure hs
    (fun i hi ↦ (hX i hi).aemeasurable)
    (fun i hi ↦ (hX i hi).isLogConcaveMeasure_map_Icc (hab i hi)) y ht

/-- Open small-ball anti-concentration for a nonempty finite sum of independent random variables
uniformly distributed on `[a i, b i]` (variance-denominator form). -/
theorem iIndepFun.measureReal_sum_abs_sub_lt_le_of_isUniform_Icc
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, X i ω - y| < t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, X i ω) P) :=
  hIndep.measureReal_sum_abs_sub_lt_le_of_isLogConcaveMeasure hs
    (fun i hi ↦ (hX i hi).aemeasurable)
    (fun i hi ↦ (hX i hi).isLogConcaveMeasure_map_Icc (hab i hi)) y ht

/-- Closed small-ball anti-concentration for a nonempty finite sum of independent random variables
uniformly distributed on `[a i, b i]` (explicit interval-length variance form). -/
theorem iIndepFun.measureReal_sum_abs_sub_le_le_of_isUniform_Icc_sum
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, X i ω - y| ≤ t} ≤
      2 * t / Real.sqrt (∑ i ∈ s, (b i - a i) ^ 2 / 12) := by
  rw [← hIndep.variance_sum_of_isUniform_Icc hab hX]
  exact hIndep.measureReal_sum_abs_sub_le_le_of_isUniform_Icc hs hab hX y ht

/-- Open small-ball anti-concentration for a nonempty finite sum of independent random variables
uniformly distributed on `[a i, b i]` (explicit interval-length variance form). -/
theorem iIndepFun.measureReal_sum_abs_sub_lt_le_of_isUniform_Icc_sum
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, X i ω - y| < t} ≤
      2 * t / Real.sqrt (∑ i ∈ s, (b i - a i) ^ 2 / 12) := by
  rw [← hIndep.variance_sum_of_isUniform_Icc hab hX]
  exact hIndep.measureReal_sum_abs_sub_lt_le_of_isUniform_Icc hs hab hX y ht

/-- Closed small-ball anti-concentration for a weighted sum `∑ i ∈ s, c i * X i ω` of independent
uniform-interval random variables (variance-denominator form), allowing zero weights `c i = 0`
whenever `0 < ∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2`. -/
theorem iIndepFun.measureReal_sum_mul_abs_sub_le_le_of_isUniform_Icc
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (c : ι → ℝ) (hc : 0 < ∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, c i * X i ω - y| ≤ t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, c i * X i ω) P) := by
  have hne : ∃ i ∈ s, c i ≠ 0 := by
    by_contra! hzero
    have hsum0 : ∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
    linarith
  exact hIndep.measureReal_sum_mul_abs_sub_le_le_of_isLogConcaveMeasure
    (fun i hi ↦ (hX i hi).aemeasurable)
    (fun i hi ↦ (hX i hi).isLogConcaveMeasure_map_Icc (hab i hi)) c hne y ht

/-- Open small-ball anti-concentration for a weighted sum `∑ i ∈ s, c i * X i ω` of independent
uniform-interval random variables (variance-denominator form), allowing zero weights `c i = 0`
whenever `0 < ∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2`. -/
theorem iIndepFun.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (c : ι → ℝ) (hc : 0 < ∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, c i * X i ω - y| < t} ≤
      2 * t / Real.sqrt (variance (fun ω ↦ ∑ i ∈ s, c i * X i ω) P) := by
  have hprob : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hmono : P.real {ω | |∑ i ∈ s, c i * X i ω - y| < t} ≤
      P.real {ω | |∑ i ∈ s, c i * X i ω - y| ≤ t} :=
    measureReal_mono (fun _ hz ↦ (mem_ofPred_eq.mp hz).le) (measure_ne_top P _)
  exact hmono.trans
    (hIndep.measureReal_sum_mul_abs_sub_le_le_of_isUniform_Icc hab hX c hc y ht)

/-- Closed small-ball anti-concentration for a weighted sum `∑ i ∈ s, c i * X i ω` of independent
uniform-interval random variables (explicit interval-length variance form). -/
theorem iIndepFun.measureReal_sum_mul_abs_sub_le_le_of_isUniform_Icc_sum
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (c : ι → ℝ) (hc : 0 < ∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, c i * X i ω - y| ≤ t} ≤
      2 * t / Real.sqrt ((∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2) / 12) := by
  rw [← hIndep.variance_sum_mul_of_isUniform_Icc hab hX c]
  exact hIndep.measureReal_sum_mul_abs_sub_le_le_of_isUniform_Icc hab hX c hc y ht

/-- Open small-ball anti-concentration for a weighted sum `∑ i ∈ s, c i * X i ω` of independent
uniform-interval random variables (explicit interval-length variance form). -/
theorem iIndepFun.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc_sum
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι}
    {X : ι → Ω → ℝ} {a b : ι → ℝ} (hIndep : iIndepFun X P) (hab : ∀ i ∈ s, a i < b i)
    (hX : ∀ i ∈ s, pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    (c : ι → ℝ) (hc : 0 < ∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |∑ i ∈ s, c i * X i ω - y| < t} ≤
      2 * t / Real.sqrt ((∑ i ∈ s, c i ^ 2 * (b i - a i) ^ 2) / 12) := by
  rw [← hIndep.variance_sum_mul_of_isUniform_Icc hab hX c]
  exact hIndep.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc hab hX c hc y ht

end IndependentSums

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: `stdGaussian ℝ` is a log-concave probability measure with unit variance,
strictly positive central interval mass, and satisfies the Bobkov–Chistyakov interval bound. -/
theorem logConcave_stdGaussian_real_witness :
    MeasureTheory.IsLogConcaveMeasure (stdGaussian ℝ) ∧
    variance id (stdGaussian ℝ) = 1 ∧
    0 < (stdGaussian ℝ).real (Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
    ∀ (x : ℝ) {t : ℝ}, 0 ≤ t →
      (stdGaussian ℝ).real (Set.Icc x (x + t)) ≤ t / Real.sqrt (1 + t ^ 2 / 12) := by
  have hlc : MeasureTheory.IsLogConcaveMeasure (stdGaussian ℝ) :=
    MeasureTheory.isLogConcaveMeasure_stdGaussian ℝ
  have hvar : variance id (stdGaussian ℝ) = 1 := by
    simpa [ContinuousLinearMap.id_apply] using
      variance_dual_stdGaussian (ContinuousLinearMap.id ℝ ℝ)
  have hpos : 0 < (stdGaussian ℝ).real (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) ^ 2 / 2)
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
    have hlow : ENNReal.ofReal c * volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) ≤
        (stdGaussian ℝ) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ,
        withDensity_apply f measurableSet_Icc,
        ← setLIntegral_const (μ := volume) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (ENNReal.ofReal c)]
      refine setLIntegral_mono_ae (by fun_prop)
        (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
      have hnx : ‖x‖ ≤ 1 / 2 := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])) (by positivity)
    have hlt_pos : 0 < (stdGaussian ℝ) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity : 0 < c)).ne'
        (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')) hlow
    exact ENNReal.toReal_pos hlt_pos.ne' (measure_ne_top _ _)
  exact ⟨hlc, hvar, hpos, fun x {t} ht ↦ by simpa [hvar] using hlc.measureReal_Icc_le x ht⟩

/-- Exact equality witness for `IsLogConcaveDensity.sq_mul_variance_le_one`: the one-sided
exponential density `φ x = 1_{[0, ∞)}(x) e^{-x}` is log-concave with `φ 0 = 1` and
`Var[id; μ_φ] = 1`, attaining `φ 0 ^ 2 * Var[id; μ_φ] = 1`. -/
theorem oneSidedExpPDF_sq_mul_variance_eq_one_witness :
    let φ : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-x))
    MeasureTheory.IsLogConcaveDensity φ ∧ φ 0 = 1 ∧
      variance id (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) = 1 ∧
      φ 0 ^ 2 * variance id (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) = 1 := by
  intro φ
  have hφ_nn : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
  have hφ_int : Integrable φ volume := (integrable_indicator_iff measurableSet_Ici).mpr
    (((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).congr_fun (fun x _ ↦ by simp) measurableSet_Ici)
  have hφ_tot : ∫ x : ℝ, φ x = 1 := by
    rw [show φ = (Set.Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-x)) from rfl,
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    simpa using MeasureTheory.integral_exp_neg_mul_Ioi one_pos
  have hφ_lc : TauCeti.LogConcave fun x : ℝ ↦ ENNReal.ofReal (φ x) := by
    rw [show (fun x : ℝ ↦ ENNReal.ofReal (φ x)) = (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) *
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x)) from
      funext fun x ↦ by by_cases hx : x ∈ Set.Ici (0 : ℝ) <;> simp [φ, hx]]
    exact ((convex_Ici (0 : ℝ)).logConcave_indicator 1).mul
      (TauCeti.logConcave_ofReal_exp_iff.mpr (convexOn_id convex_univ).neg)
  have hφ_dens : MeasureTheory.IsLogConcaveDensity φ :=
    MeasureTheory.isLogConcaveDensity_iff.mpr ⟨⟨hφ_nn, hφ_int, hφ_tot⟩, hφ_lc⟩
  have hφ0 : φ 0 = 1 := by simp [φ]
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
  have hμ_lc : MeasureTheory.IsLogConcaveMeasure μ := hφ_dens.isLogConcaveMeasure_withDensity
  have _ : IsProbabilityMeasure μ := hμ_lc.1
  have hmean : ∫ x : ℝ, x ∂μ = 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_int.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun x : ℝ ↦ (ENNReal.ofReal (φ x)).toReal • x) =
        (Set.Ici (0 : ℝ)).indicator (fun x ↦ x * Real.exp (-x)) from funext fun x ↦ by
        by_cases hx : x ∈ Set.Ici (0 : ℝ) <;>
          simp [φ, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm],
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    simpa using MeasureTheory.integral_mul_exp_neg_mul_Ioi one_pos
  have hsq : ∫ x : ℝ, x ^ 2 ∂μ = 2 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_int.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun x : ℝ ↦ (ENNReal.ofReal (φ x)).toReal • x ^ 2) =
        (Set.Ici (0 : ℝ)).indicator (fun x ↦ x ^ 2 * Real.exp (-x)) from funext fun x ↦ by
        by_cases hx : x ∈ Set.Ici (0 : ℝ) <;>
          simp [φ, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm],
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    simpa using MeasureTheory.integral_sq_mul_exp_neg_mul_Ioi one_pos
  have hvar : variance id μ = 1 := by
    rw [variance_eq_sub hμ_lc.memLp_id_two]
    change (∫ x : ℝ, x ^ 2 ∂μ) - (∫ x : ℝ, x ∂μ) ^ 2 = 1
    rw [hmean, hsq]; norm_num
  exact ⟨hφ_dens, hφ0, hvar, by change φ 0 ^ 2 * variance id μ = 1; rw [hφ0, hvar]; norm_num⟩

/-- Concrete `Fin 2` weighted uniform-interval witness verifying positive small-ball probabilities,
exact variance formulas, and `iIndepFun.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc` for
both partially zero (`![1, 0]`) and full (`![1, 1]`) weight vectors. -/
theorem uniform_Icc_fin2_weighted_sum_witness :
    let μ₀ : Measure ℝ := volume[|Set.Icc (-1 / 2 : ℝ) (1 / 2)]
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ ↦ μ₀)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let c₀ : Fin 2 → ℝ := ![1, 0]
    let c₁ : Fin 2 → ℝ := ![1, 1]
    variance (fun ω ↦ ∑ i : Fin 2, c₀ i * X i ω) P = 1 / 12 ∧
    variance (fun ω ↦ ∑ i : Fin 2, c₁ i * X i ω) P = 1 / 6 ∧
    0 < P.real {ω | |∑ i : Fin 2, c₀ i * X i ω| < 1 / 4} ∧
    P.real {ω | |∑ i : Fin 2, c₀ i * X i ω| < 1 / 4} ≤ 2 * (1 / 4) / Real.sqrt (1 / 12) ∧
    0 < P.real {ω | |∑ i : Fin 2, c₁ i * X i ω| < 1 / 4} ∧
    P.real {ω | |∑ i : Fin 2, c₁ i * X i ω| < 1 / 4} ≤ 2 * (1 / 4) / Real.sqrt (1 / 6) := by
  intro μ₀ P X c₀ c₁
  have hvol_top : volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have _ : IsProbabilityMeasure μ₀ := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hvol_top
  have hIndep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      pdf.IsUniform (X i) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) P := fun i _ ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ ↦ μ₀) i).map_eq⟩
  have hab : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (-1 / 2 : ℝ) < 1 / 2 := fun _ _ ↦ by norm_num
  have hv₀ : variance (fun ω ↦ ∑ i : Fin 2, c₀ i * X i ω) P = 1 / 12 := by
    rw [hIndep.variance_sum_mul_of_isUniform_Icc hab hX c₀]; norm_num [c₀, Fin.sum_univ_two]
  have hv₁ : variance (fun ω ↦ ∑ i : Fin 2, c₁ i * X i ω) P = 1 / 6 := by
    rw [hIndep.variance_sum_mul_of_isUniform_Icc hab hX c₁]; norm_num [c₁, Fin.sum_univ_two]
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (-1 / 8 : ℝ) (1 / 8)
  have hS_pos : 0 < P.real S := by
    have hμ₀_pos : 0 < μ₀ (Set.Ioo (-1 / 8 : ℝ) (1 / 8)) := by
      have hinter : Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Ioo (-1 / 8 : ℝ) (1 / 8) =
          Set.Ioo (-1 / 8 : ℝ) (1 / 8) := Set.inter_eq_right.mpr
        fun z (hz : z ∈ Set.Ioo (-1 / 8 : ℝ) (1 / 8)) ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [show μ₀ = volume[|Set.Icc (-1 / 2 : ℝ) (1 / 2)] from rfl, cond_apply measurableSet_Icc,
        hinter]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hvol_top)
        (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    have hPS : 0 < P S := by
      dsimp only [P, S]; rw [Measure.pi_pi, Fin.prod_univ_two]
      exact ENNReal.mul_pos hμ₀_pos.ne' hμ₀_pos.ne'
    exact ENNReal.toReal_pos hPS.ne' (measure_ne_top _ _)
  have hsub₀ : S ⊆ {ω | |∑ i : Fin 2, c₀ i * X i ω| < 1 / 4} := fun ω hω ↦ by
    have h0 := hω 0 (Set.mem_univ 0)
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, c₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero, X, abs_lt]
    constructor <;> linarith [h0.1, h0.2]
  have hsub₁ : S ⊆ {ω | |∑ i : Fin 2, c₁ i * X i ω| < 1 / 4} := fun ω hω ↦ by
    have h0 := hω 0 (Set.mem_univ 0); have h1 := hω 1 (Set.mem_univ 1)
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, c₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, X, abs_lt]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hle₀ := hIndep.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc hab hX c₀
    (by norm_num [c₀, Fin.sum_univ_two]) 0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hle₁ := hIndep.measureReal_sum_mul_abs_sub_lt_le_of_isUniform_Icc hab hX c₁
    (by norm_num [c₁, Fin.sum_univ_two]) 0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  simp only [sub_zero] at hle₀ hle₁; rw [hv₀] at hle₀; rw [hv₁] at hle₁
  exact ⟨hv₀, hv₁, hS_pos.trans_le (measureReal_mono hsub₀ (measure_ne_top _ _)), hle₀,
    hS_pos.trans_le (measureReal_mono hsub₁ (measure_ne_top _ _)), hle₁⟩

/-- Sharpness witness for the nonzero-weight hypothesis: taking `c = 0` on `Fin 2` yields
`P.real {|∑ i, 0 * X i| < 1 / 2} = 1` and `Var = 0`, showing no unguarded bound `C / √(Var)`
can hold under Lean's totalized `/ 0 = 0`. -/
theorem uniform_Icc_zero_coeff_sharpness_witness :
    let μ₀ : Measure ℝ := volume[|Set.Icc (-1 / 2 : ℝ) (1 / 2)]
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ ↦ μ₀)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let c : Fin 2 → ℝ := 0
    P.real {ω | |∑ i : Fin 2, c i * X i ω| < 1 / 2} = 1 ∧
    variance (fun ω ↦ ∑ i : Fin 2, c i * X i ω) P = 0 ∧
    ¬ ∃ C > (0 : ℝ), P.real {ω | |∑ i : Fin 2, c i * X i ω| < 1 / 2} ≤
      C / Real.sqrt (variance (fun ω ↦ ∑ i : Fin 2, c i * X i ω) P) := by
  intro μ₀ P X c
  have _ : IsProbabilityMeasure μ₀ := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hprob : P.real {ω | |∑ i : Fin 2, c i * X i ω| < 1 / 2} = 1 := by
    rw [show {ω : Fin 2 → ℝ | |∑ i : Fin 2, c i * X i ω| < 1 / 2} = Set.univ from
      Set.ext fun _ ↦ by simp [c]]
    exact probReal_univ
  have hvar : variance (fun ω ↦ ∑ i : Fin 2, c i * X i ω) P = 0 := by
    rw [show (fun ω : Fin 2 → ℝ ↦ ∑ i : Fin 2, c i * X i ω) = 0 from funext fun _ ↦ by simp [c],
      variance_zero]
  refine ⟨hprob, hvar, ?_⟩
  rintro ⟨C, _, hle⟩
  rw [hprob, hvar, Real.sqrt_zero, div_zero] at hle; norm_num at hle

/-- Bimodal non-log-concave counterexample showing that log-concavity is essential in both
`sq_mul_variance_le_one` and `measureReal_Icc_le`. -/
theorem bimodal_non_logConcave_counterexample_witness :
    let I₁ : Set ℝ := Set.Icc (-10) (-19 / 2)
    let I₂ : Set ℝ := Set.Icc (19 / 2) 10
    let φ : ℝ → ℝ := fun x ↦ I₁.indicator (fun _ ↦ 1) x + I₂.indicator (fun _ ↦ 1) x
    let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
    InformationTheory.IsProbabilityDensity φ ∧ ¬ MeasureTheory.IsLogConcaveDensity φ ∧
    φ 10 = 1 ∧ 1 < φ 10 ^ 2 * variance id μ ∧
    (1 / 2 : ℝ) / Real.sqrt (variance id μ + (1 / 2 : ℝ) ^ 2 / 12) <
      μ.real (Set.Icc (19 / 2) (19 / 2 + 1 / 2)) := by
  intro I₁ I₂ φ μ
  have hφ_nn : ∀ x : ℝ, 0 ≤ φ x := fun x ↦
    add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hI_int (a b : ℝ) : Integrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hφ_int : Integrable φ volume := (hI_int _ _).add (hI_int _ _)
  have hφ_tot : ∫ x : ℝ, φ x = 1 := by
    have ht1 : ∫ x : ℝ, I₁.indicator (fun _ : ℝ ↦ (1 : ℝ)) x = 1 / 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    have ht2 : ∫ x : ℝ, I₂.indicator (fun _ : ℝ ↦ (1 : ℝ)) x = 1 / 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    rw [show φ = fun x ↦ I₁.indicator (fun _ ↦ 1) x + I₂.indicator (fun _ ↦ 1) x from rfl,
      integral_add (hI_int _ _) (hI_int _ _), ht1, ht2]; norm_num
  have hφ_dens : InformationTheory.IsProbabilityDensity φ := ⟨hφ_nn, hφ_int, hφ_tot⟩
  have hm10 : φ (-10) = 1 := by
    simp [φ, I₁, I₂, show (-10 : ℝ) ≤ -19 / 2 by norm_num, show ¬ (19 / 2 : ℝ) ≤ -10 by norm_num]
  have hp10 : φ 10 = 1 := by
    simp [φ, I₁, I₂, show ¬ (10 : ℝ) ≤ -19 / 2 by norm_num, show (19 / 2 : ℝ) ≤ 10 by norm_num]
  have hφ_not_lc : ¬ MeasureTheory.IsLogConcaveDensity φ := fun hlc ↦ by
    have hmid := hlc.logConcave.rpow_mul_rpow_le (x := (-10 : ℝ)) (y := 10)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • (-10 : ℝ) + (1 / 2 : ℝ) • (10 : ℝ) = 0 by norm_num, hm10, hp10,
      show φ 0 = 0 by simp [φ, I₁, I₂]; norm_num,
      ENNReal.ofReal_one, ENNReal.ofReal_zero, ENNReal.one_rpow, mul_one] at hmid
    exact absurd hmid (by simp)
  have hφ_meas : Measurable φ :=
    (measurable_const.indicator measurableSet_Icc).add
      (measurable_const.indicator measurableSet_Icc)
  have _ : IsProbabilityMeasure μ := hφ_dens.isProbabilityMeasure_withDensity
  have hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (-10 : ℝ) 10 := by
    change μ (Set.Icc (-10 : ℝ) 10)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl]
    refine (lintegral_eq_zero_iff' (by fun_prop)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    simp [φ, show x ∉ I₁ from fun h ↦ hx ⟨h.1, by linarith [h.2]⟩,
      show x ∉ I₂ from fun h ↦ hx ⟨by linarith [h.1], h.2⟩]
  have hmem2 : MemLp (id : ℝ → ℝ) 2 μ := memLp_of_bounded hsupp continuous_id.aestronglyMeasurable 2
  have hφ_even : ∀ x : ℝ, φ (-x) = φ x := fun x ↦ by
    have h1 : -x ∈ I₁ ↔ x ∈ I₂ := by
      simp only [I₁, I₂, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have h2 : -x ∈ I₂ ↔ x ∈ I₁ := by
      simp only [I₁, I₂, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    dsimp only [φ]; by_cases hx2 : x ∈ I₂ <;> by_cases hx1 : x ∈ I₁ <;>
      simp [h1, h2, hx1, hx2, add_comm]
  have hint_wd (g : ℝ → ℝ) : ∫ x : ℝ, g x ∂μ = ∫ x : ℝ, g x * φ x := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hφ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hφ_nn x), smul_eq_mul, mul_comm])
  have hmean0 : ∫ x : ℝ, x ∂μ = 0 := by
    rw [hint_wd (fun x ↦ x)]
    have hodd : ∫ x : ℝ, x * φ x = -∫ x : ℝ, x * φ x := by
      conv_lhs => rw [← integral_neg_eq_self (fun x : ℝ ↦ x * φ x)]
      simp_rw [hφ_even, neg_mul, integral_neg]
    linarith
  have hsq_bnd : ∀ x : ℝ, (361 / 4 : ℝ) * φ x ≤ x ^ 2 * φ x ∧ x ^ 2 * φ x ≤ 100 * φ x := fun x ↦ by
    by_cases hx1 : x ∈ I₁
    · exact ⟨mul_le_mul_of_nonneg_right (by nlinarith [hx1.1, hx1.2]) (hφ_nn x),
        mul_le_mul_of_nonneg_right (by nlinarith [hx1.1, hx1.2]) (hφ_nn x)⟩
    · by_cases hx2 : x ∈ I₂
      · exact ⟨mul_le_mul_of_nonneg_right (by nlinarith [hx2.1, hx2.2]) (hφ_nn x),
          mul_le_mul_of_nonneg_right (by nlinarith [hx2.1, hx2.2]) (hφ_nn x)⟩
      · simp [φ, hx1, hx2]
  have hx2φ_int : Integrable (fun x : ℝ ↦ x ^ 2 * φ x) volume :=
    (hφ_int.const_mul (100 : ℝ)).mono' (((continuous_id.pow 2).aestronglyMeasurable).mul
      hφ_meas.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (hφ_nn x))]; exact (hsq_bnd x).2)
  have hvar_gt : 90 < variance id μ := by
    rw [variance_eq_sub hmem2]
    change (∫ x : ℝ, x ^ 2 ∂μ) - (∫ x : ℝ, x ∂μ) ^ 2 > 90
    rw [hmean0, zero_pow two_ne_zero, sub_zero, hint_wd (fun x ↦ x ^ 2)]
    have hint_lb : (361 / 4 : ℝ) ≤ ∫ x : ℝ, x ^ 2 * φ x := by
      calc (361 / 4 : ℝ) = ∫ x : ℝ, (361 / 4 : ℝ) * φ x := by
            rw [integral_const_mul, hφ_tot, mul_one]
        _ ≤ ∫ x : ℝ, x ^ 2 * φ x :=
            integral_mono (hφ_int.const_mul _) hx2φ_int fun x ↦ (hsq_bnd x).1
    linarith
  have hmass : μ.real (Set.Icc (19 / 2) (19 / 2 + 1 / 2)) = 1 / 2 := by
    rw [show Set.Icc (19 / 2 : ℝ) (19 / 2 + 1 / 2) = I₂ by norm_num [I₂], measureReal_def,
      withDensity_apply (fun x ↦ ENNReal.ofReal (φ x)) measurableSet_Icc]
    have hdisj : Disjoint I₁ I₂ := Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
    have hlint : ∫⁻ x in I₂, ENNReal.ofReal (φ x) = volume I₂ := by
      refine (setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_).trans (setLIntegral_one I₂)
      change x ∈ I₂ at hx; simp [φ, hx, Set.disjoint_right.mp hdisj hx]
    rw [hlint, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  refine ⟨hφ_dens, hφ_not_lc, hp10, by nlinarith, ?_⟩
  rw [hmass]
  exact div_lt_self (by norm_num)
    ((Real.sqrt_one.symm).trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith)))

end Witnesses

end ProbabilityTheory

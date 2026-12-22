/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.CorrelatedRayleigh.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Marginals, Moments, Correlations, and Sum MGF of Correlated Exponential and Rayleigh Laws

This module develops the coordinate marginal laws, zero-correlation product factorizations, first
and second moments, variances, pairwise covariances, Pearson correlations, the closed-form sum MGF,
`K = 1` reductions, and non-vacuity and sharpness witnesses for `ProbabilityTheory.corrExpMeasure`
and `ProbabilityTheory.corrRayleighMeasure`.

## Main declarations

* `ProbabilityTheory.map_coord_corrExpMeasure`, `ProbabilityTheory.map_coord_corrRayleighMeasure`,
  `ProbabilityTheory.corrExpMeasure_zero_lam`, `ProbabilityTheory.corrRayleighMeasure_zero_lam`.
* `ProbabilityTheory.memLp_coord_corrExpMeasure`,
  `ProbabilityTheory.integrable_coord_corrExpMeasure`,
  `ProbabilityTheory.integral_coord_corrExpMeasure`,
  `ProbabilityTheory.integral_coord_sq_corrExpMeasure`,
  `ProbabilityTheory.variance_coord_corrExpMeasure`,
  `ProbabilityTheory.integrable_coord_mul_coord_corrExpMeasure`,
  `ProbabilityTheory.integral_coord_mul_coord_corrExpMeasure`,
  `ProbabilityTheory.covariance_coord_corrExpMeasure`,
  `ProbabilityTheory.corr_coord_corrExpMeasure_ne`,
  `ProbabilityTheory.corr_coord_corrExpMeasure_ne_lt_one`,
  `ProbabilityTheory.corr_coord_corrExpMeasure_self`,
  `ProbabilityTheory.corr_coord_corrExpMeasure_self_ne_pow_four`,
  `ProbabilityTheory.corr_sq_coord_corrRayleighMeasure_ne`,
  `ProbabilityTheory.corr_sq_coord_corrRayleighMeasure_self`.
* `ProbabilityTheory.integrable_exp_mul_sum_corrExpMeasure`,
  `ProbabilityTheory.mgf_sum_corrExpMeasure`, `ProbabilityTheory.corrExpPDFReal_fin_one`,
  `ProbabilityTheory.corrRayleighPDFReal_fin_one`, `ProbabilityTheory.corrExpMeasure_fin_one`,
  `ProbabilityTheory.corrRayleighMeasure_fin_one`.
* `ProbabilityTheory.exists_corrExpMeasure_nonindep`,
  `ProbabilityTheory.exists_corrRayleighMeasure_nonindep`,
  `ProbabilityTheory.corrExpMeasure_eq_zero_of_not_param`,
  `ProbabilityTheory.not_isProbabilityMeasure_corrExpMeasure_of_not_param`,
  `ProbabilityTheory.corrRayleighMeasure_eq_zero_of_not_param`,
  `ProbabilityTheory.not_isProbabilityMeasure_corrRayleighMeasure_of_not_param`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
  Rayleigh Fading Channels*, arXiv:2209.14767 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Nat Topology

namespace ProbabilityTheory

private lemma one_sub_sq_pos {l : ℝ} (hl : |l| < 1) : 0 < 1 - l ^ 2 := by
  rw [← sq_abs l]; nlinarith [abs_nonneg l]

private lemma condC_nonneg {l : ℝ} (hl : |l| < 1) : 0 ≤ l ^ 2 / (1 - l ^ 2) :=
  div_nonneg (sq_nonneg _) (one_sub_sq_pos hl).le

private lemma condW_pos {μ l : ℝ} (hμ : 0 < μ) (hl : |l| < 1) : 0 < μ * (1 - l ^ 2) :=
  mul_pos hμ (one_sub_sq_pos hl)

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(r * x))) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun x : ℝ ↦ x ^ n)).mp (TauCeti.Probability.integrable_pow_expMeasure hr n)).const_mul r⁻¹)
    (fun x _ ↦ by simp only [smul_eq_mul]; field_simp [hr.ne']) measurableSet_Ioi

private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x)) = (n ! : ℝ) / r ^ (n + 1) := by
  have h := TauCeti.Probability.integral_pow_expMeasure hr n
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at h
  simp only [smul_eq_mul] at h
  have h1 : r * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x)) = (n ! : ℝ) / r ^ n := by
    rw [← integral_const_mul, ← h]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [eq_div_iff (pow_ne_zero (n + 1) hr.ne')]
  calc (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x))) * r ^ (n + 1)
      = (r * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x))) * r ^ n := by
          rw [pow_succ]; ring
    _ = (n ! : ℝ) := by rw [h1, div_mul_cancel₀ _ (pow_ne_zero n hr.ne')]

private lemma lintegral_Ioi_ofReal_const_mul_pow_exp_neg (n : ℕ) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (a * (t ^ n * Real.exp (-(r * t)))) =
      ENNReal.ofReal (a * ((n ! : ℝ) / r ^ (n + 1))) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ a * (t ^ n * Real.exp (-(r * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_pow_mul_exp_neg_mul_Ioi n hr).const_mul a) hnn,
    integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi n hr]

private lemma lintegral_exp_neg_Ioi_zero :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  have h := lintegral_Ioi_ofReal_const_mul_pow_exp_neg 0 zero_le_one one_pos
  simpa only [pow_zero, one_mul, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add,
    one_pow, div_one, ENNReal.ofReal_one] using h

private lemma integrable_and_integral_eq_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hm : Measurable f) (hnn : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r)
    (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal r) :
    Integrable f μ ∧ ∫ x, f x ∂μ = r := by
  have hint : Integrable f μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm, show (fun x ↦ ENNReal.ofReal ‖f x‖) =
      fun x ↦ ENNReal.ofReal (f x) from funext fun x ↦ by rw [Real.norm_of_nonneg (hnn x)], hlint]
    exact ENNReal.ofReal_lt_top⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  rw [hlint] at hof; exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) hr).mp hof⟩

private lemma eq_of_lintegral_prod_eq {K : ℕ} {μ ν : Measure (Fin K → ℝ)} [IsFiniteMeasure μ]
    (hprod : ∀ g : Fin K → ℝ → ℝ≥0∞, (∀ k, Measurable (g k)) →
      ∫⁻ x, (∏ k : Fin K, g k (x k)) ∂μ = ∫⁻ x, (∏ k : Fin K, g k (x k)) ∂ν) : μ = ν := by
  let C : Set (Set (Fin K → ℝ)) :=
    Set.univ.pi '' Set.univ.pi fun _ : Fin K ↦ {s : Set ℝ | MeasurableSet s}
  have h_rect : ∀ s : Fin K → Set ℝ, (∀ k, MeasurableSet (s k)) →
      μ (Set.univ.pi s) = ν (Set.univ.pi s) := fun s hs_meas ↦ by
    have hind : ∀ y : Fin K → ℝ,
        (Set.univ.pi s).indicator (1 : (Fin K → ℝ) → ℝ≥0∞) y =
          ∏ k : Fin K, (s k).indicator 1 (y k) := fun y ↦ by
      by_cases hy : y ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hy, Pi.one_apply, Finset.prod_eq_one
          fun k _ ↦ Set.indicator_of_mem (hy k (Set.mem_univ k)) 1]
      · simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
        obtain ⟨k₀, hk₀⟩ := hy
        rw [Set.indicator_of_notMem (fun h ↦ hk₀ (Set.mem_pi.mp h k₀ (Set.mem_univ k₀))),
          Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)]
    rw [← lintegral_indicator_one (MeasurableSet.univ_pi hs_meas),
      ← lintegral_indicator_one (MeasurableSet.univ_pi hs_meas)]
    simp_rw [hind]; exact hprod _ fun k ↦ measurable_one.indicator (hs_meas k)
  refine ext_of_generate_finite C generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro S ⟨s, hs, rfl⟩; exact h_rect s fun k ↦ hs k (Set.mem_univ k)
  · rw [show Set.univ = Set.univ.pi (fun _ : Fin K ↦ (Set.univ : Set ℝ)) by ext x; simp]
    exact h_rect (fun _ ↦ Set.univ) fun _ ↦ MeasurableSet.univ

/-! ### 1. Marginals and Zero-Correlation Product Laws -/

section MarginalsAndIndependence

private lemma measurable_exponentialPDF' (r : ℝ) : Measurable (exponentialPDF r) := by
  rw [funext (exponentialPDF_eq r)]
  exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal

private lemma lintegral_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin K → ℝ, g (x k) ∂corrExpMeasure μ lam = ∫⁻ u : ℝ, g u ∂expMeasure (μ k)⁻¹ := by
  let G : Fin K → ℝ → ℝ≥0∞ := fun j u ↦ if j = k then g u else 1
  have hG_meas : ∀ j : Fin K, Measurable (G j) := fun j ↦ by
    by_cases hjk : j = k <;> simp [G, hjk, hg]
  have hprod_eq : ∀ x : Fin K → ℝ, ∏ j : Fin K, G j (x j) = g (x k) := fun x ↦ by
    rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj ↦ by simp [G, hj]]; simp [G]
  simp_rw [← hprod_eq]
  rw [lintegral_corrExpMeasure_prod_eq hμ hlam hG_meas]
  have hprod_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∏ j : Fin K, ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (lam j ^ 2 / (1 - lam j ^ 2))
          (μ j * (1 - lam j ^ 2)) t u) * G j u =
        ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          (μ k * (1 - lam k ^ 2)) t u) * g u := fun t ht ↦
    (Finset.prod_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj ↦ by
      simp_rw [G, ite_eq_right hj, mul_one]
      exact lintegral_besselExpCondPDFReal_eq_one (condW_pos (hμ j) (hlam j))
        (condC_nonneg (hlam j)) (le_of_lt ht)).trans (by simp [G])
  have hcongr_tu : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          (μ k * (1 - lam k ^ 2)) t u) * g u =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-t) * besselExpCondPDFReal
        (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t u) * g u := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm_u : Measurable fun u : ℝ ↦ ENNReal.ofReal (besselExpCondPDFReal
        (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t u) * g u :=
      (measurable_besselExpCondPDFReal _ _ t).ennreal_ofReal.mul hg
    rw [← lintegral_const_mul _ hm_u]
    exact lintegral_congr fun u ↦ by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  have hmeas_tu : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1) *
      besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) p.1 p.2) *
      g p.2 :=
    (Measurable.mul (by fun_prop) (measurable_uncurry_besselExpCondPDFReal _ _)).ennreal_ofReal.mul
      (hg.comp measurable_snd)
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hprod_t t ht], hcongr_tu,
    lintegral_lintegral_swap hmeas_tu.aemeasurable]
  have hinner : ∀ u : ℝ, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) *
      besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t u) * g u =
      exponentialPDF (μ k)⁻¹ u * g u := fun u ↦ by
    have hmt : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t) * besselExpCondPDFReal
        (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t u) :=
      (Measurable.mul (by fun_prop) ((measurable_uncurry_besselExpCondPDFReal _ _).comp
        (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [lintegral_mul_const _ hmt]; congr 1
    by_cases hu : 0 ≤ u
    · exact lintegral_exp_neg_mul_besselExpCondPDFReal (hμ k) (hlam k) hu
    · simp [besselExpCondPDFReal_of_neg _ _ _ (not_le.mp hu), exponentialPDF_eq, ite_eq_right hu]
  simp_rw [hinner]
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF' (μ k)⁻¹) hg]; rfl

/-- Each coordinate marginal of `corrExpMeasure μ lam` is `expMeasure (μ k)⁻¹`. -/
theorem map_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    (corrExpMeasure μ lam).map (fun x ↦ x k) = expMeasure (μ k)⁻¹ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply k) hs,
    ← lintegral_indicator_one (hs.preimage (measurable_pi_apply k)), ← lintegral_indicator_one hs]
  exact lintegral_coord_corrExpMeasure hμ hlam k (measurable_one.indicator hs)

/-- Each coordinate marginal of `corrRayleighMeasure σ lam` is `rayleighMeasure (σ k)`. -/
theorem map_coord_corrRayleighMeasure {K : ℕ} {σ lam : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    (corrRayleighMeasure σ lam).map (fun x ↦ x k) = rayleighMeasure (σ k) := by
  have hsq_meas : Measurable fun x : Fin K → ℝ ↦ fun j ↦ (1 : ℝ) * x j ^ 2 :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul ((measurable_pi_apply j).pow_const 2)
  have hsq_map : (corrRayleighMeasure σ lam).map (fun x ↦ x k ^ 2) =
      expMeasure (2 * σ k ^ 2)⁻¹ := by
    rw [show (fun x : Fin K → ℝ ↦ x k ^ 2) =
        (fun y : Fin K → ℝ ↦ y k) ∘ (fun x j ↦ (1 : ℝ) * x j ^ 2) by ext x; simp,
      ← Measure.map_map (measurable_pi_apply k) hsq_meas,
      corrRayleighMeasure_map_sq_mul (fun _ ↦ one_pos) hσ hlam,
      map_coord_corrExpMeasure
        (fun j ↦ mul_pos (mul_pos two_pos one_pos) (sq_pos_of_pos (hσ j))) hlam k]
    simp
  have hsqrt_l : ((corrRayleighMeasure σ lam).map (fun x ↦ x k ^ 2)).map Real.sqrt =
      (corrRayleighMeasure σ lam).map (fun x ↦ x k) := by
    rw [Measure.map_map Real.continuous_sqrt.measurable ((measurable_pi_apply k).pow_const 2)]
    exact Measure.map_congr <| by
      filter_upwards [ae_pos_corrRayleighMeasure σ lam] with x hx; exact Real.sqrt_sq (hx k).le
  have hsqrt_r : ((rayleighMeasure (σ k)).map (fun y ↦ y ^ 2)).map Real.sqrt =
      rayleighMeasure (σ k) := by
    rw [Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)]
    exact (Measure.map_congr <| by
      filter_upwards [ae_pos_rayleighMeasure (hσ k)] with y hy
      exact Real.sqrt_sq hy.le).trans Measure.map_id
  rw [← hsqrt_l, hsq_map, ← rayleighMeasure_map_sq (hσ k), hsqrt_r]

/-- At zero correlation (`lam = 0`), `corrExpMeasure μ 0` factors as the product of the
coordinate exponential marginals `expMeasure (μ k)⁻¹`. -/
theorem corrExpMeasure_zero_lam {K : ℕ} (μ : Fin K → ℝ) :
    corrExpMeasure μ 0 = Measure.pi (fun k ↦ expMeasure (μ k)⁻¹) := by
  by_cases hμ : ∀ k, 0 < μ k
  · let _ := isProbabilityMeasure_corrExpMeasure hμ (lam := 0) (fun _ ↦ by norm_num)
    let _ := fun k ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hμ k))
    refine eq_of_lintegral_prod_eq fun g hg ↦ ?_
    rw [lintegral_corrExpMeasure_prod_eq hμ (lam := 0) (fun _ ↦ by norm_num) hg]
    have hfac : ∀ t : ℝ, ∏ k : Fin K, ∫⁻ u : ℝ,
        ENNReal.ofReal (besselExpCondPDFReal ((0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2))
          (μ k * (1 - (0 : ℝ) ^ 2)) t u) * g k u =
        ∏ k : Fin K, ∫⁻ u : ℝ, g k u ∂expMeasure (μ k)⁻¹ := fun t ↦
      Finset.prod_congr rfl fun k _ ↦ by
        simp only [zero_pow two_ne_zero, sub_zero, zero_div, mul_one,
          ofReal_besselExpCondPDFReal_zero_left]
        rw [TauCeti.Probability.expMeasure_eq_withDensity,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF' (μ k)⁻¹) (hg k)]; rfl
    simp_rw [Pi.zero_apply, hfac]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_neg_Ioi_zero, one_mul]
    exact (TauCeti.lintegral_fintype_prod_eq_prod _ hg).symm
  · push Not at hμ; obtain ⟨k₀, hk₀⟩ := hμ
    have hlhs : corrExpMeasure μ 0 = 0 := by
      rw [corrExpMeasure_def, show corrExpPDF μ 0 = 0 by
        ext x; rw [corrExpPDF_def, corrExpPDFReal_def,
          ite_eq_right fun h ↦ (not_lt.mpr hk₀) (h k₀).1, ENNReal.ofReal_zero, Pi.zero_apply],
        withDensity_zero]
    let _ : ∀ k, SigmaFinite (expMeasure (μ k)⁻¹) := fun k ↦ by
      by_cases hk : 0 < μ k
      · let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hk); infer_instance
      · rw [expMeasure_of_nonpos (inv_nonpos.mpr (not_lt.mp hk))]; infer_instance
    have hrhs : Measure.pi (fun k ↦ expMeasure (μ k)⁻¹) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀)
        (by simp [expMeasure_of_nonpos (inv_nonpos.mpr hk₀)])
    rw [hlhs, hrhs]

/-- At zero correlation (`lam = 0`), `corrRayleighMeasure σ 0` factors as the product of the
coordinate Rayleigh marginals `rayleighMeasure (σ k)`. -/
theorem corrRayleighMeasure_zero_lam {K : ℕ} (σ : Fin K → ℝ) :
    corrRayleighMeasure σ 0 = Measure.pi (fun k ↦ rayleighMeasure (σ k)) := by
  by_cases hσ : ∀ k, 0 < σ k
  · let _ := isProbabilityMeasure_corrRayleighMeasure hσ (lam := 0) (fun _ ↦ by norm_num)
    let _ := fun k ↦ isProbabilityMeasure_rayleighMeasure (hσ k)
    refine eq_of_lintegral_prod_eq fun g hg ↦ ?_
    have hpdf_eq : ∀ x : Fin K → ℝ,
        corrRayleighPDF σ 0 x = ∏ k : Fin K, rayleighPDF (σ k) (x k) := fun x ↦ by
      by_cases hx : ∀ k, 0 < x k
      · have hreal : corrRayleighPDFReal σ 0 x = ∏ k : Fin K, rayleighPDFReal (σ k) (x k) := by
          rw [corrRayleighPDFReal_eq_beaulieu hσ (fun _ ↦ by norm_num) fun k ↦ (hx k).le]
          simp only [Pi.zero_apply, zero_pow two_ne_zero, sub_zero, zero_div,
            Finset.sum_const_zero, add_zero, mul_one, mul_zero, zero_mul, Complex.ofReal_zero,
            Complex.hypergeometric0F1_zero_right, Complex.one_re, neg_one_mul]
          rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ ↦ by
            rw [rayleighPDFReal_of_pos (hσ k) (hx k), neg_div]
        rw [corrRayleighPDF_def, hreal,
          ENNReal.ofReal_prod_of_nonneg fun k _ ↦ rayleighPDFReal_nonneg (σ k) (x k)]
        simp_rw [rayleighPDF_eq_ofReal]
      · push Not at hx; obtain ⟨k₀, hk₀⟩ := hx
        have hz : corrRayleighPDF σ 0 x = 0 := by
          rw [corrRayleighPDF_def, corrRayleighPDFReal_def]; split_ifs with h
          · rw [Finset.prod_eq_zero (Finset.mem_univ k₀)
              (by simp [le_antisymm hk₀ (h k₀).2.2]), zero_mul, ENNReal.ofReal_zero]
          · rw [ENNReal.ofReal_zero]
        rw [hz, (Finset.prod_eq_zero (f := fun k ↦ rayleighPDF (σ k) (x k))
          (Finset.mem_univ k₀) (rayleighPDF_of_nonpos hk₀)).symm]
    have hgprod : Measurable fun x : Fin K → ℝ ↦ ∏ k : Fin K, g k (x k) :=
      Finset.measurable_prod _ fun k _ ↦ (hg k).comp (measurable_pi_apply k)
    let F : Fin K → ℝ → ℝ≥0∞ := fun k u ↦ rayleighPDF (σ k) u * g k u
    have hF : ∀ k, Measurable (F k) := fun k ↦ (measurable_rayleighPDF (σ k)).mul (hg k)
    rw [corrRayleighMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (measurable_corrRayleighPDF σ 0) hgprod]
    simp_rw [Pi.mul_apply, hpdf_eq, ← Finset.prod_mul_distrib]
    rw [volume_pi, TauCeti.lintegral_fintype_prod_eq_prod _ hF]
    refine Eq.trans ?_ (TauCeti.lintegral_fintype_prod_eq_prod _ hg).symm
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [rayleighMeasure_def,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_rayleighPDF (σ k)) (hg k)]; rfl
  · push Not at hσ; obtain ⟨k₀, hk₀⟩ := hσ
    have hlhs : corrRayleighMeasure σ 0 = 0 := by
      rw [corrRayleighMeasure_def, show corrRayleighPDF σ 0 = 0 by
        ext x; rw [corrRayleighPDF_def, corrRayleighPDFReal_def,
          ite_eq_right fun h ↦ (not_lt.mpr hk₀) (h k₀).1, ENNReal.ofReal_zero, Pi.zero_apply],
        withDensity_zero]
    have hrhs : Measure.pi (fun k ↦ rayleighMeasure (σ k)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [rayleighMeasure_of_scale_nonpos hk₀])
    rw [hlhs, hrhs]

end MarginalsAndIndependence

/-! ### 2. Moments, Variance, Covariance, and Pearson Correlations -/

section MomentsAndCorrelations

/-- Square-integrability (`MemLp _ 2`) of each coordinate under `corrExpMeasure μ lam`. -/
theorem memLp_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    MemLp (fun x : Fin K → ℝ ↦ x k) 2 (corrExpMeasure μ lam) := by
  have hmem : MemLp id 2 ((corrExpMeasure μ lam).map (fun x ↦ x k)) := by
    rw [map_coord_corrExpMeasure hμ hlam k]
    exact TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr (hμ k))
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply k).aemeasurable).mp hmem

/-- Integrability of each coordinate under `corrExpMeasure μ lam`. -/
theorem integrable_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    Integrable (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) := by
  let _ := isProbabilityMeasure_corrExpMeasure hμ hlam
  exact (memLp_coord_corrExpMeasure hμ hlam k).integrable one_le_two

/-- Mean of coordinate `k` under `corrExpMeasure μ lam`: `∫ x, x k ∂corrExpMeasure μ lam = μ k`. -/
theorem integral_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    ∫ x : Fin K → ℝ, x k ∂corrExpMeasure μ lam = μ k := by
  have h := integral_map (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id
    (μ := corrExpMeasure μ lam)
  simp only [id_eq] at h
  rw [map_coord_corrExpMeasure hμ hlam k,
    TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr (hμ k)), inv_inv] at h
  exact h.symm

/-- Second moment of coordinate `k` under `corrExpMeasure μ lam`:
`∫ x, x k ^ 2 ∂corrExpMeasure μ lam = 2 * μ k ^ 2`. -/
theorem integral_coord_sq_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    ∫ x : Fin K → ℝ, x k ^ 2 ∂corrExpMeasure μ lam = 2 * μ k ^ 2 := by
  have h := integral_map (measurable_pi_apply k).aemeasurable
    (aestronglyMeasurable_id.pow 2) (μ := corrExpMeasure μ lam)
  simp only [Pi.pow_apply, id_eq] at h
  rw [map_coord_corrExpMeasure hμ hlam k,
    TauCeti.Probability.integral_sq_expMeasure (inv_pos.mpr (hμ k)), inv_pow, div_inv_eq_mul] at h
  exact h.symm

/-- Variance of coordinate `k` under `corrExpMeasure μ lam`:
`variance (fun x ↦ x k) (corrExpMeasure μ lam) = μ k ^ 2`. -/
theorem variance_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    variance (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) = μ k ^ 2 := by
  let _ := isProbabilityMeasure_corrExpMeasure hμ hlam
  rw [show (fun x : Fin K → ℝ ↦ x k) = id ∘ (fun x ↦ x k) from rfl,
    ← variance_map aemeasurable_id (measurable_pi_apply k).aemeasurable,
    map_coord_corrExpMeasure hμ hlam k,
    TauCeti.Probability.variance_id_expMeasure (inv_pos.mpr (hμ k)), inv_pow, inv_inv]

/-- Integrability of pairwise products `x k * x l` under `corrExpMeasure μ lam`. -/
theorem integrable_coord_mul_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k l : Fin K) :
    Integrable (fun x : Fin K → ℝ ↦ x k * x l) (corrExpMeasure μ lam) :=
  (memLp_coord_corrExpMeasure hμ hlam k).integrable_mul (memLp_coord_corrExpMeasure hμ hlam l)

/-- Pairwise mixed moment of distinct coordinates `k ≠ l` under `corrExpMeasure μ lam`:
`∫ x, x k * x l ∂corrExpMeasure μ lam = μ k * μ l * (1 + lam k ^ 2 * lam l ^ 2)`. -/
theorem integral_coord_mul_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {k l : Fin K} (hkl : k ≠ l) :
    ∫ x : Fin K → ℝ, x k * x l ∂corrExpMeasure μ lam =
      μ k * μ l * (1 + lam k ^ 2 * lam l ^ 2) := by
  let c : Fin K → ℝ := fun j ↦ lam j ^ 2 / (1 - lam j ^ 2)
  let w : Fin K → ℝ := fun j ↦ μ j * (1 - lam j ^ 2)
  let g : Fin K → ℝ → ℝ≥0∞ := fun j u ↦
    if j = k then ENNReal.ofReal (max u 0) else if j = l then ENNReal.ofReal (max u 0) else 1
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ by dsimp only [g]; split_ifs <;> fun_prop
  have hprod_ae : (fun x : Fin K → ℝ ↦ ENNReal.ofReal (x k * x l)) =ᵐ[corrExpMeasure μ lam]
      fun x ↦ ∏ j : Fin K, g j (x j) := by
    filter_upwards [ae_nonneg_corrExpMeasure μ lam] with x hx
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      Finset.prod_eq_single_of_mem l (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)
        fun j hj hjl ↦ by simp [g, (Finset.mem_erase.mp hj).1, hjl]]
    simp only [g, ite_true, ite_eq_right hkl.symm]
    rw [max_eq_left (hx k).le, max_eq_left (hx l).le, ENNReal.ofReal_mul (hx k).le]
  have hinner : ∀ j (t : ℝ), 0 ≤ t →
      ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (c j) (w j) t u) * ENNReal.ofReal (max u 0) =
        ENNReal.ofReal (w j * (1 + c j * t)) := fun j t ht ↦ by
    have hw := condW_pos (hμ j) (hlam j); have hc := condC_nonneg (hlam j)
    rw [show (fun u : ℝ ↦ ENNReal.ofReal (besselExpCondPDFReal (c j) (w j) t u) *
          ENNReal.ofReal (max u 0)) =
        fun u : ℝ ↦ ENNReal.ofReal (u * besselExpCondPDFReal (c j) (w j) t u) by
      ext u; by_cases hu : 0 ≤ u
      · rw [max_eq_left hu, ← ENNReal.ofReal_mul (besselExpCondPDFReal_nonneg hw hc ht u), mul_comm]
      · rw [besselExpCondPDFReal_of_neg _ _ t (not_le.mp hu), ENNReal.ofReal_zero, zero_mul,
          mul_zero, ENNReal.ofReal_zero]]
    exact lintegral_mul_besselExpCondPDFReal hw hc ht
  have hw_k := condW_pos (hμ k) (hlam k); have hw_l := condW_pos (hμ l) (hlam l)
  have hc_k := condC_nonneg (hlam k); have hc_l := condC_nonneg (hlam l)
  have hlint_prod : ∫⁻ x : Fin K → ℝ, ENNReal.ofReal (x k * x l) ∂corrExpMeasure μ lam =
      ENNReal.ofReal (μ k * μ l * (1 + lam k ^ 2 * lam l ^ 2)) := by
    rw [lintegral_congr_ae hprod_ae, lintegral_corrExpMeasure_prod_eq hμ hlam hg_meas]
    have hprod_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t)) * ∏ j : Fin K,
          ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (c j) (w j) t u) * g j u =
        ENNReal.ofReal (w k * w l * (t ^ 0 * Real.exp (-t))) +
          ENNReal.ofReal (w k * w l * (c k + c l) * (t ^ 1 * Real.exp (-t))) +
          ENNReal.ofReal (w k * w l * (c k * c l) * (t ^ 2 * Real.exp (-t))) := fun t ht ↦ by
      have hht : 0 ≤ t := le_of_lt ht
      have hprod_j : ∏ j : Fin K,
          ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (c j) (w j) t u) * g j u =
          ENNReal.ofReal ((w k * (1 + c k * t)) * (w l * (1 + c l * t))) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          Finset.prod_eq_single_of_mem l (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)
            fun j hj hjl ↦ by
              simp only [g, ite_eq_right (Finset.mem_erase.mp hj).1, ite_eq_right hjl, mul_one]
              exact lintegral_besselExpCondPDFReal_eq_one
                (condW_pos (hμ j) (hlam j)) (condC_nonneg (hlam j)) hht]
        simp only [g, ite_true, ite_eq_right hkl.symm]
        rw [hinner k t hht, hinner l t hht, ← ENNReal.ofReal_mul (by positivity)]
      rw [hprod_j, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hpow0 := lintegral_Ioi_ofReal_const_mul_pow_exp_neg 0
      (mul_pos (condW_pos (hμ k) (hlam k)) (condW_pos (hμ l) (hlam l))).le one_pos
    have hpow1 := lintegral_Ioi_ofReal_const_mul_pow_exp_neg 1 (mul_nonneg
      (mul_pos (condW_pos (hμ k) (hlam k)) (condW_pos (hμ l) (hlam l))).le
      (add_nonneg (condC_nonneg (hlam k)) (condC_nonneg (hlam l)))) one_pos
    have hpow2 := lintegral_Ioi_ofReal_const_mul_pow_exp_neg 2 (mul_nonneg
      (mul_pos (condW_pos (hμ k) (hlam k)) (condW_pos (hμ l) (hlam l))).le
      (mul_nonneg (condC_nonneg (hlam k)) (condC_nonneg (hlam l)))) one_pos
    simp only [zero_add, one_mul, one_pow, div_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, mul_one, show (2 ! : ℝ) = 2 by norm_num] at hpow0 hpow1 hpow2
    have hpow1' : ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (w k * w l * (c k + c l) * (t ^ 1 * Real.exp (-t))) =
        ENNReal.ofReal (w k * w l * (c k + c l)) := by simpa [pow_one] using hpow1
    rw [setLIntegral_congr_fun measurableSet_Ioi hprod_t,
      lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), hpow0, hpow1', hpow2,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [c, w]
    field_simp [(one_sub_sq_pos (hlam k)).ne', (one_sub_sq_pos (hlam l)).ne']; ring
  have hnn_x : 0 ≤ᵐ[corrExpMeasure μ lam] fun x : Fin K → ℝ ↦ x k * x l := by
    filter_upwards [ae_nonneg_corrExpMeasure μ lam] with x hx; exact mul_nonneg (hx k).le (hx l).le
  have hof := ofReal_integral_eq_lintegral_ofReal
    (integrable_coord_mul_coord_corrExpMeasure hμ hlam k l) hnn_x
  rw [hlint_prod] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_x)
    (mul_nonneg (mul_pos (hμ k) (hμ l)).le (by positivity))).mp hof

/-- Pairwise covariance of distinct coordinates `k ≠ l` under `corrExpMeasure μ lam`. -/
theorem covariance_coord_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {k l : Fin K} (hkl : k ≠ l) :
    covariance (fun x : Fin K → ℝ ↦ x k) (fun x : Fin K → ℝ ↦ x l) (corrExpMeasure μ lam) =
      lam k ^ 2 * lam l ^ 2 * μ k * μ l := by
  let _ := isProbabilityMeasure_corrExpMeasure hμ hlam
  rw [covariance_eq_sub (memLp_coord_corrExpMeasure hμ hlam k)
    (memLp_coord_corrExpMeasure hμ hlam l)]
  simp only [Pi.mul_apply, integral_coord_mul_coord_corrExpMeasure hμ hlam hkl,
    integral_coord_corrExpMeasure hμ hlam]; ring

/-- Pairwise Pearson correlation of distinct coordinates `k ≠ l` under `corrExpMeasure μ lam`. -/
theorem corr_coord_corrExpMeasure_ne {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {k l : Fin K} (hkl : k ≠ l) :
    covariance (fun x : Fin K → ℝ ↦ x k) (fun x : Fin K → ℝ ↦ x l) (corrExpMeasure μ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) *
          variance (fun x : Fin K → ℝ ↦ x l) (corrExpMeasure μ lam)) =
      lam k ^ 2 * lam l ^ 2 := by
  rw [covariance_coord_corrExpMeasure hμ hlam hkl, variance_coord_corrExpMeasure hμ hlam k,
    variance_coord_corrExpMeasure hμ hlam l, show μ k ^ 2 * μ l ^ 2 = (μ k * μ l) ^ 2 by ring,
    Real.sqrt_sq (mul_pos (hμ k) (hμ l)).le]
  field_simp [(hμ k).ne', (hμ l).ne']

/-- Strict sub-unity bound on the pairwise Pearson correlation of distinct coordinates `k ≠ l`
under `corrExpMeasure μ lam`. -/
theorem corr_coord_corrExpMeasure_ne_lt_one {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {k l : Fin K} (hkl : k ≠ l) :
    covariance (fun x : Fin K → ℝ ↦ x k) (fun x : Fin K → ℝ ↦ x l) (corrExpMeasure μ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) *
          variance (fun x : Fin K → ℝ ↦ x l) (corrExpMeasure μ lam)) < 1 := by
  rw [corr_coord_corrExpMeasure_ne hμ hlam hkl]
  have hk : lam k ^ 2 < 1 := by rw [← sq_abs (lam k)]; nlinarith [abs_nonneg (lam k), hlam k]
  have hl : lam l ^ 2 < 1 := by rw [← sq_abs (lam l)]; nlinarith [abs_nonneg (lam l), hlam l]
  nlinarith [sq_nonneg (lam k), sq_nonneg (lam l)]

/-- Diagonal Pearson self-correlation of coordinate `k` under `corrExpMeasure μ lam` equals `1`. -/
theorem corr_coord_corrExpMeasure_self {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    covariance (fun x : Fin K → ℝ ↦ x k) (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) *
          variance (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam)) = 1 := by
  rw [covariance_self (measurable_pi_apply k).aemeasurable,
    variance_coord_corrExpMeasure hμ hlam k, ← sq, Real.sqrt_sq (sq_pos_of_pos (hμ k)).le]
  exact div_self (sq_pos_of_pos (hμ k)).ne'

/-- Diagonal self-correlation `1` strictly differs from `(lam k) ^ 4` whenever `|lam k| < 1`. -/
theorem corr_coord_corrExpMeasure_self_ne_pow_four {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    covariance (fun x : Fin K → ℝ ↦ x k) (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam) *
          variance (fun x : Fin K → ℝ ↦ x k) (corrExpMeasure μ lam)) ≠ lam k ^ 4 := by
  rw [corr_coord_corrExpMeasure_self hμ hlam k]
  have hk : lam k ^ 2 < 1 := by rw [← sq_abs (lam k)]; nlinarith [abs_nonneg (lam k), hlam k]
  have hk4 : lam k ^ 4 < 1 := by
    rw [show lam k ^ 4 = (lam k ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg (lam k)]
  exact hk4.ne'

private lemma corr_sq_coord_corrRayleighMeasure_eq {K : ℕ} {σ lam : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (k l : Fin K) :
    covariance (fun x : Fin K → ℝ ↦ x k ^ 2) (fun x : Fin K → ℝ ↦ x l ^ 2)
        (corrRayleighMeasure σ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k ^ 2) (corrRayleighMeasure σ lam) *
          variance (fun x : Fin K → ℝ ↦ x l ^ 2) (corrRayleighMeasure σ lam)) =
      covariance (fun y : Fin K → ℝ ↦ y k) (fun y : Fin K → ℝ ↦ y l)
          (corrExpMeasure (fun j ↦ 2 * (1 : ℝ) * σ j ^ 2) lam) /
        √(variance (fun y : Fin K → ℝ ↦ y k)
            (corrExpMeasure (fun j ↦ 2 * (1 : ℝ) * σ j ^ 2) lam) *
          variance (fun y : Fin K → ℝ ↦ y l)
            (corrExpMeasure (fun j ↦ 2 * (1 : ℝ) * σ j ^ 2) lam)) := by
  let Z : (Fin K → ℝ) → (Fin K → ℝ) := fun x j ↦ (1 : ℝ) * x j ^ 2
  have hZ : Measurable Z :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul ((measurable_pi_apply j).pow_const 2)
  have hZ_eq : ∀ j, (fun x : Fin K → ℝ ↦ x j ^ 2) = (fun y : Fin K → ℝ ↦ y j) ∘ Z := fun j ↦ by
    ext x; simp [Z]
  rw [hZ_eq k, hZ_eq l,
    ← covariance_map (measurable_pi_apply k).aestronglyMeasurable
      (measurable_pi_apply l).aestronglyMeasurable hZ.aemeasurable,
    ← variance_map (measurable_pi_apply k).aemeasurable hZ.aemeasurable,
    ← variance_map (measurable_pi_apply l).aemeasurable hZ.aemeasurable,
    corrRayleighMeasure_map_sq_mul (fun _ ↦ one_pos) hσ hlam]

/-- Pairwise Pearson correlation of squared Rayleigh coordinates `x k ^ 2` and `x l ^ 2` (`k ≠ l`)
equals `lam k ^ 2 * lam l ^ 2`. -/
theorem corr_sq_coord_corrRayleighMeasure_ne {K : ℕ} {σ lam : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) {k l : Fin K} (hkl : k ≠ l) :
    covariance (fun x : Fin K → ℝ ↦ x k ^ 2) (fun x : Fin K → ℝ ↦ x l ^ 2)
        (corrRayleighMeasure σ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k ^ 2) (corrRayleighMeasure σ lam) *
          variance (fun x : Fin K → ℝ ↦ x l ^ 2) (corrRayleighMeasure σ lam)) =
      lam k ^ 2 * lam l ^ 2 :=
  (corr_sq_coord_corrRayleighMeasure_eq hσ hlam k l).trans
    (corr_coord_corrExpMeasure_ne
      (fun j ↦ mul_pos (mul_pos two_pos one_pos) (sq_pos_of_pos (hσ j))) hlam hkl)

/-- Diagonal Pearson self-correlation of `x k ^ 2` under `corrRayleighMeasure σ lam` equals `1`. -/
theorem corr_sq_coord_corrRayleighMeasure_self {K : ℕ} {σ lam : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (k : Fin K) :
    covariance (fun x : Fin K → ℝ ↦ x k ^ 2) (fun x : Fin K → ℝ ↦ x k ^ 2)
        (corrRayleighMeasure σ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k ^ 2) (corrRayleighMeasure σ lam) *
          variance (fun x : Fin K → ℝ ↦ x k ^ 2) (corrRayleighMeasure σ lam)) = 1 :=
  (corr_sq_coord_corrRayleighMeasure_eq hσ hlam k k).trans
    (corr_coord_corrExpMeasure_self
      (fun j ↦ mul_pos (mul_pos two_pos one_pos) (sq_pos_of_pos (hσ j))) hlam k)

end MomentsAndCorrelations

/-! ### 3. Sum MGF, `K = 1` Laws, and Non-Vacuity / Sharpness Witnesses -/

section SumMGFAndWitnesses

private lemma lintegral_exp_mul_sum_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {s : ℝ}
    (hs1 : ∀ k, s * (μ k * (1 - lam k ^ 2)) < 1)
    (hs2 : ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2)) < 1) :
    ∫⁻ x : Fin K → ℝ, ENNReal.ofReal (Real.exp (s * ∑ k : Fin K, x k)) ∂corrExpMeasure μ lam =
      ENNReal.ofReal (((∏ k : Fin K, (1 - s * μ k * (1 - lam k ^ 2))) *
        (1 - ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2))))⁻¹) := by
  let c : Fin K → ℝ := fun k ↦ lam k ^ 2 / (1 - lam k ^ 2)
  let w : Fin K → ℝ := fun k ↦ μ k * (1 - lam k ^ 2)
  let g : Fin K → ℝ → ℝ≥0∞ := fun _ u ↦ ENNReal.ofReal (Real.exp (s * u))
  have hw : ∀ k, 0 < w k := fun k ↦ condW_pos (hμ k) (hlam k)
  have hc : ∀ k, 0 ≤ c k := fun k ↦ condC_nonneg (hlam k)
  have h1sw : ∀ k, 0 < 1 - s * w k := fun k ↦ sub_pos.mpr (hs1 k)
  have hs_lt : ∀ k, s < (w k)⁻¹ := fun k ↦
    calc s = (s * w k) * (w k)⁻¹ := by field_simp [(hw k).ne']
      _ < 1 * (w k)⁻¹ := mul_lt_mul_of_pos_right (hs1 k) (inv_pos.mpr (hw k))
      _ = (w k)⁻¹ := one_mul _
  let D : ℝ := ∏ k : Fin K, (1 - s * w k)
  let A : ℝ := ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * w k)
  have hD : 0 < D := Finset.prod_pos fun k _ ↦ h1sw k
  have hr : 0 < 1 - A := by simpa [A, w, mul_assoc] using sub_pos.mpr hs2
  rw [show (fun x : Fin K → ℝ ↦ ENNReal.ofReal (Real.exp (s * ∑ k : Fin K, x k))) =
      fun x ↦ ∏ k : Fin K, g k (x k) by
    ext x; rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun k _ ↦
      (Real.exp_pos _).le],
    lintegral_corrExpMeasure_prod_eq hμ hlam fun _ ↦ by fun_prop]
  have hfac_t : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∏ k : Fin K, ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (c k) (w k) t u) * g k u =
      ENNReal.ofReal (D⁻¹ * (t ^ 0 * Real.exp (-((1 - A) * t)))) := fun t ht ↦ by
    have hinner : ∀ k : Fin K,
        ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (c k) (w k) t u) * g k u =
          ENNReal.ofReal ((1 - s * w k)⁻¹ *
            Real.exp (((s * μ k * lam k ^ 2) / (1 - s * w k)) * t)) := fun k ↦ by
      rw [show (fun u : ℝ ↦ ENNReal.ofReal (besselExpCondPDFReal (c k) (w k) t u) * g k u) =
          fun u : ℝ ↦ ENNReal.ofReal (Real.exp (s * u) * besselExpCondPDFReal (c k) (w k) t u) by
        ext u; dsimp only [g]
        rw [← ENNReal.ofReal_mul (besselExpCondPDFReal_nonneg (hw k) (hc k) (le_of_lt ht) u),
          mul_comm],
        lintegral_exp_mul_besselExpCondPDFReal (hw k) (hc k) (le_of_lt ht) (hs_lt k)]
      have hwc : w k * c k = μ k * lam k ^ 2 := by
        dsimp only [w, c]; field_simp [(one_sub_sq_pos (hlam k)).ne']
      rw [show s * w k * c k * t / (1 - s * w k) =
        ((s * μ k * lam k ^ 2) / (1 - s * w k)) * t by rw [mul_assoc s (w k) (c k), hwc]; ring]
    rw [Finset.prod_congr rfl (fun k _ ↦ hinner k),
      ← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦
        mul_nonneg (inv_nonneg.mpr (h1sw k).le) (Real.exp_pos _).le),
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← Real.exp_sum, ← Finset.sum_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; rw [pow_zero, one_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hfac_t,
    lintegral_Ioi_ofReal_const_mul_pow_exp_neg 0 (inv_nonneg.mpr hD.le) hr]
  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_div, mul_comm D⁻¹, ← mul_inv]
  rw [mul_comm (1 - A) D]; dsimp only [D, A, w]; simp_rw [mul_assoc]

/-- Integrability of `x ↦ exp (s * ∑ k, x k)` under `corrExpMeasure μ lam` on the MGF domain. -/
theorem integrable_exp_mul_sum_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {s : ℝ}
    (hs1 : ∀ k, s * (μ k * (1 - lam k ^ 2)) < 1)
    (hs2 : ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2)) < 1) :
    Integrable (fun x : Fin K → ℝ ↦ Real.exp (s * ∑ k : Fin K, x k)) (corrExpMeasure μ lam) :=
  (integrable_and_integral_eq_of_lintegral (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    (inv_nonneg.mpr (mul_nonneg (Finset.prod_pos fun k _ ↦
      sub_pos.mpr (by simpa [mul_assoc] using hs1 k)).le (sub_nonneg.mpr hs2.le)))
    (lintegral_exp_mul_sum_corrExpMeasure hμ hlam hs1 hs2)).1

/-- Closed-form moment-generating function of the coordinate sum `∑ k, x k` under
`corrExpMeasure μ lam`. -/
theorem mgf_sum_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) {s : ℝ}
    (hs1 : ∀ k, s * (μ k * (1 - lam k ^ 2)) < 1)
    (hs2 : ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2)) < 1) :
    mgf (fun x : Fin K → ℝ ↦ ∑ k : Fin K, x k) (corrExpMeasure μ lam) s =
      ((∏ k : Fin K, (1 - s * μ k * (1 - lam k ^ 2))) *
        (1 - ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2))))⁻¹ := by
  rw [mgf]
  exact (integrable_and_integral_eq_of_lintegral (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    (inv_nonneg.mpr (mul_nonneg (Finset.prod_pos fun k _ ↦
      sub_pos.mpr (by simpa [mul_assoc] using hs1 k)).le (sub_nonneg.mpr hs2.le)))
    (lintegral_exp_mul_sum_corrExpMeasure hμ hlam hs1 hs2)).2

/-- For `K = 1`, `corrExpPDFReal μ lam x` reduces to `exponentialPDFReal (μ 0)⁻¹ (x 0)`
independently of `lam 0`. -/
theorem corrExpPDFReal_fin_one {μ lam x : Fin 1 → ℝ} (hμ : 0 < μ 0) (hlam : |lam 0| < 1) :
    corrExpPDFReal μ lam x = exponentialPDFReal (μ 0)⁻¹ (x 0) := by
  have hof_eq : corrExpPDF μ lam x = exponentialPDF (μ 0)⁻¹ (x 0) := by
    rw [corrExpPDF_eq_lintegral (Fin.forall_fin_one.mpr hμ) (Fin.forall_fin_one.mpr hlam) x,
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [Fin.prod_univ_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le]]
    by_cases hx : 0 ≤ x 0
    · exact lintegral_exp_neg_mul_besselExpCondPDFReal hμ hlam hx
    · simp [besselExpCondPDFReal_of_neg _ _ _ (not_le.mp hx), exponentialPDF_of_neg (not_le.mp hx)]
  rw [corrExpPDF_def, exponentialPDF] at hof_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (corrExpPDFReal_nonneg μ lam x)
    (exponentialPDFReal_nonneg (inv_pos.mpr hμ) (x 0))).mp hof_eq

/-- For `K = 1`, `corrRayleighPDFReal σ lam x` reduces to `rayleighPDFReal (σ 0) (x 0)`
independently of `lam 0`. -/
theorem corrRayleighPDFReal_fin_one {σ lam x : Fin 1 → ℝ} (hσ : 0 < σ 0) (hlam : |lam 0| < 1) :
    corrRayleighPDFReal σ lam x = rayleighPDFReal (σ 0) (x 0) := by
  by_cases hx : 0 < x 0
  · rw [corrRayleighPDFReal_def, ite_eq_left (Fin.forall_fin_one.mpr ⟨hσ, hlam, hx.le⟩),
      Fin.prod_univ_one, corrExpPDFReal_fin_one (mul_pos two_pos (sq_pos_of_pos hσ)) hlam,
      rayleighPDFReal_of_pos hσ hx]
    have hof : ENNReal.ofReal (exponentialPDFReal (2 * σ 0 ^ 2)⁻¹ (x 0 ^ 2)) =
        ENNReal.ofReal ((2 * σ 0 ^ 2)⁻¹ * Real.exp (-((2 * σ 0 ^ 2)⁻¹ * x 0 ^ 2))) := by
      rw [← exponentialPDF, exponentialPDF_eq, ite_eq_left (sq_nonneg (x 0))]
    rw [(ENNReal.ofReal_eq_ofReal_iff
      (exponentialPDFReal_nonneg (inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos hσ))) (x 0 ^ 2))
      (by positivity)).mp hof,
      show -x 0 ^ 2 / (2 * σ 0 ^ 2) = -((2 * σ 0 ^ 2)⁻¹ * x 0 ^ 2) by ring]
    field_simp [hσ.ne']
  · rw [not_lt] at hx; rcases eq_or_lt_of_le hx with hx0 | hxneg
    · rw [corrRayleighPDFReal_def]; split_ifs
      · rw [Fin.prod_univ_one, hx0, mul_zero, zero_mul, rayleighPDFReal_of_nonpos le_rfl]
      · rw [rayleighPDFReal_of_nonpos hx]
    · rw [corrRayleighPDFReal_def, ite_eq_right fun h ↦ not_le.mpr hxneg (h 0).2.2,
        rayleighPDFReal_of_nonpos hx]

/-- For `K = 1`, `corrExpMeasure μ lam` is the pushforward of `expMeasure (μ 0)⁻¹` along the
diagonal embedding `u ↦ (fun _ ↦ u)`. -/
theorem corrExpMeasure_fin_one {μ lam : Fin 1 → ℝ} (hμ : 0 < μ 0) (hlam : |lam 0| < 1) :
    corrExpMeasure μ lam = (expMeasure (μ 0)⁻¹).map (fun u (_ : Fin 1) ↦ u) := by
  have hg : Measurable fun (u : ℝ) (_ : Fin 1) ↦ u := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hcomp : (fun (u : ℝ) (_ : Fin 1) ↦ u) ∘ (fun x : Fin 1 → ℝ ↦ x 0) = id := by
    ext x k; simp [Fin.eq_zero k]
  rw [← map_coord_corrExpMeasure (Fin.forall_fin_one.mpr hμ) (Fin.forall_fin_one.mpr hlam) 0,
    Measure.map_map hg (measurable_pi_apply 0), hcomp, Measure.map_id]

/-- For `K = 1`, `corrRayleighMeasure σ lam` is the pushforward of `rayleighMeasure (σ 0)` along
the diagonal embedding `u ↦ (fun _ ↦ u)`. -/
theorem corrRayleighMeasure_fin_one {σ lam : Fin 1 → ℝ} (hσ : 0 < σ 0) (hlam : |lam 0| < 1) :
    corrRayleighMeasure σ lam = (rayleighMeasure (σ 0)).map (fun u (_ : Fin 1) ↦ u) := by
  have hg : Measurable fun (u : ℝ) (_ : Fin 1) ↦ u := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hcomp : (fun (u : ℝ) (_ : Fin 1) ↦ u) ∘ (fun x : Fin 1 → ℝ ↦ x 0) = id := by
    ext x k; simp [Fin.eq_zero k]
  rw [← map_coord_corrRayleighMeasure
      (Fin.forall_fin_one.mpr hσ) (Fin.forall_fin_one.mpr hlam) 0,
    Measure.map_map hg (measurable_pi_apply 0), hcomp, Measure.map_id]

/-- Joint non-vacuity witness: there exist `μ, lam : Fin 2 → ℝ` defining a probability measure
`corrExpMeasure μ lam` with strictly positive covariance and sum MGF `64 / 15` at `s = 1 / 2`. -/
theorem exists_corrExpMeasure_nonindep :
    ∃ μ lam : Fin 2 → ℝ, IsProbabilityMeasure (corrExpMeasure μ lam) ∧
      0 < covariance (fun x : Fin 2 → ℝ ↦ x 0) (fun x ↦ x 1) (corrExpMeasure μ lam) ∧
      mgf (fun x : Fin 2 → ℝ ↦ ∑ k, x k) (corrExpMeasure μ lam) (1 / 2) = 64 / 15 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1 / 2,
    isProbabilityMeasure_corrExpMeasure (fun _ ↦ one_pos) (fun _ ↦ by norm_num), ?_, ?_⟩
  · rw [covariance_coord_corrExpMeasure (fun _ ↦ one_pos) (fun _ ↦ by norm_num) (by decide)]
    norm_num
  · rw [mgf_sum_corrExpMeasure (fun _ ↦ one_pos) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (by simp; norm_num)]; simp; norm_num

/-- Joint non-vacuity witness for `corrRayleighMeasure`: there exist `σ, lam : Fin 2 → ℝ` defining
a probability measure with strictly positive squared-coordinate correlation. -/
theorem exists_corrRayleighMeasure_nonindep :
    ∃ σ lam : Fin 2 → ℝ, IsProbabilityMeasure (corrRayleighMeasure σ lam) ∧
      0 < covariance (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) (fun x ↦ x 1 ^ 2)
        (corrRayleighMeasure σ lam) /
        √(variance (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) (corrRayleighMeasure σ lam) *
          variance (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) (corrRayleighMeasure σ lam)) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1 / 2,
    isProbabilityMeasure_corrRayleighMeasure (fun _ ↦ one_pos) (fun _ ↦ by norm_num), ?_⟩
  rw [corr_sq_coord_corrRayleighMeasure_ne (fun _ ↦ one_pos) (fun _ ↦ by norm_num) (by decide)]
  norm_num

/-- Sharpness: if any coordinate violates `0 < μ k ∧ |lam k| < 1`, `corrExpMeasure μ lam`
vanishes. -/
theorem corrExpMeasure_eq_zero_of_not_param {K : ℕ} {μ lam : Fin K → ℝ}
    (h : ¬ ∀ k, 0 < μ k ∧ |lam k| < 1) : corrExpMeasure μ lam = 0 := by
  rw [corrExpMeasure_def, show corrExpPDF μ lam = 0 by
    ext x; rw [corrExpPDF_def, corrExpPDFReal_def,
      ite_eq_right fun hx ↦ h fun k ↦ ⟨(hx k).1, (hx k).2.1⟩, ENNReal.ofReal_zero, Pi.zero_apply],
    withDensity_zero]

/-- Sharpness: `corrExpMeasure μ lam` is not a probability measure if
`¬ ∀ k, 0 < μ k ∧ |lam k| < 1`. -/
theorem not_isProbabilityMeasure_corrExpMeasure_of_not_param {K : ℕ} {μ lam : Fin K → ℝ}
    (h : ¬ ∀ k, 0 < μ k ∧ |lam k| < 1) : ¬ IsProbabilityMeasure (corrExpMeasure μ lam) := by
  intro hp; have huniv := hp.measure_univ
  rw [corrExpMeasure_eq_zero_of_not_param h, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact zero_ne_one huniv

/-- Sharpness: if any coordinate violates `0 < σ k ∧ |lam k| < 1`, `corrRayleighMeasure σ lam`
vanishes. -/
theorem corrRayleighMeasure_eq_zero_of_not_param {K : ℕ} {σ lam : Fin K → ℝ}
    (h : ¬ ∀ k, 0 < σ k ∧ |lam k| < 1) : corrRayleighMeasure σ lam = 0 := by
  rw [corrRayleighMeasure_def, show corrRayleighPDF σ lam = 0 by
    ext x; rw [corrRayleighPDF_def, corrRayleighPDFReal_def,
      ite_eq_right fun hx ↦ h fun k ↦ ⟨(hx k).1, (hx k).2.1⟩, ENNReal.ofReal_zero, Pi.zero_apply],
    withDensity_zero]

/-- Sharpness: `corrRayleighMeasure σ lam` is not a probability measure if
`¬ ∀ k, 0 < σ k ∧ |lam k| < 1`. -/
theorem not_isProbabilityMeasure_corrRayleighMeasure_of_not_param {K : ℕ} {σ lam : Fin K → ℝ}
    (h : ¬ ∀ k, 0 < σ k ∧ |lam k| < 1) : ¬ IsProbabilityMeasure (corrRayleighMeasure σ lam) := by
  intro hp; have huniv := hp.measure_univ
  rw [corrRayleighMeasure_eq_zero_of_not_param h, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact zero_ne_one huniv

end SumMGFAndWitnesses

end ProbabilityTheory

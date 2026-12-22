/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.CorrelatedRayleigh.Conditional
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Beaulieu–Hemachandra Multivariate Correlated Exponential and Rayleigh Laws

This module defines the Beaulieu–Hemachandra rank-1 mixture family of multivariate correlated
exponential and Rayleigh distributions on `Fin K → ℝ` (Beaulieu–Hemachandra 2011), parameterized
by marginal exponential scales `μ : Fin K → ℝ` (respectively Rayleigh scales `σ : Fin K → ℝ` with
`μ k = 2 * σ k ^ 2`) and correlation parameters `lam : Fin K → ℝ` satisfying `|lam k| < 1`.

Conditioned on a unit-rate exponential latent variable `T ~ Exp(1)`, the coordinates are
independent with conditional density `besselExpCondPDFReal (c k) (w k) t (x k)`, where
`c k = (lam k) ^ 2 / (1 - (lam k) ^ 2)` and `w k = μ k * (1 - (lam k) ^ 2)`. Averaging over
`T ~ Exp(1)` gives `corrExpMeasure μ lam` and `corrRayleighMeasure σ lam`.

## Main declarations

* `ProbabilityTheory.corrExpPDFReal`, `ProbabilityTheory.corrExpPDF`,
  `ProbabilityTheory.corrExpMeasure`, `ProbabilityTheory.corrExpPDFReal_def`,
  `ProbabilityTheory.corrExpPDF_def`, `ProbabilityTheory.corrExpMeasure_def`,
  `ProbabilityTheory.corrExpPDFReal_of_neg`, `ProbabilityTheory.corrExpPDF_of_neg`,
  `ProbabilityTheory.corrExpPDFReal_finZero`,
  `ProbabilityTheory.corrExpPDF_eq_lintegral`,
  `ProbabilityTheory.corrExpPDFReal_eq_beaulieu`, `ProbabilityTheory.corrExpPDFReal_nonneg`,
  `ProbabilityTheory.corrExpPDFReal_pos`, `ProbabilityTheory.measurable_corrExpPDFReal`,
  `ProbabilityTheory.measurable_corrExpPDF`, `ProbabilityTheory.lintegral_corrExpMeasure_prod_eq`,
  `ProbabilityTheory.isProbabilityMeasure_corrExpMeasure`,
  `ProbabilityTheory.ae_nonneg_corrExpMeasure`.
* `ProbabilityTheory.corrRayleighPDFReal`, `ProbabilityTheory.corrRayleighPDF`,
  `ProbabilityTheory.corrRayleighMeasure`, `ProbabilityTheory.corrRayleighPDFReal_def`,
  `ProbabilityTheory.corrRayleighPDF_def`, `ProbabilityTheory.corrRayleighMeasure_def`,
  `ProbabilityTheory.corrRayleighPDFReal_of_neg`, `ProbabilityTheory.corrRayleighPDF_of_neg`,
  `ProbabilityTheory.corrRayleighPDFReal_finZero`,
  `ProbabilityTheory.corrRayleighPDFReal_nonneg`,
  `ProbabilityTheory.corrRayleighPDFReal_eq_beaulieu`,
  `ProbabilityTheory.measurable_corrRayleighPDFReal`,
  `ProbabilityTheory.measurable_corrRayleighPDF`,
  `ProbabilityTheory.corrRayleighMeasure_map_sq_mul`,
  `ProbabilityTheory.isProbabilityMeasure_corrRayleighMeasure`,
  `ProbabilityTheory.ae_pos_corrRayleighMeasure`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
  Rayleigh Fading Channels*, arXiv:2209.14767 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Multivariate Correlated Exponential Distribution -/

section CorrelatedExponential

/-- Real-valued Beaulieu–Hemachandra multivariate correlated exponential density on `Fin K → ℝ`
with marginal scales `μ` and correlation parameters `lam`. -/
def corrExpPDFReal {K : ℕ} (μ lam x : Fin K → ℝ) : ℝ :=
  if (∀ k, 0 < μ k ∧ |lam k| < 1 ∧ 0 ≤ x k) then
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
      ∏ k : Fin K,
        besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k)
  else 0

/-- Extended nonnegative Beaulieu–Hemachandra multivariate correlated exponential density. -/
def corrExpPDF {K : ℕ} (μ lam x : Fin K → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (corrExpPDFReal μ lam x)

/-- Multivariate correlated exponential measure `corrExpMeasure μ lam` on `Fin K → ℝ`. -/
def corrExpMeasure {K : ℕ} (μ lam : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  volume.withDensity (corrExpPDF μ lam)

/-- Unfolding identity for `corrExpPDFReal`. -/
theorem corrExpPDFReal_def {K : ℕ} (μ lam x : Fin K → ℝ) :
    corrExpPDFReal μ lam x =
      if (∀ k, 0 < μ k ∧ |lam k| < 1 ∧ 0 ≤ x k) then
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
          ∏ k : Fin K,
            besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k)
      else 0 := by rfl

/-- Unfolding identity for `corrExpPDF`. -/
theorem corrExpPDF_def {K : ℕ} (μ lam x : Fin K → ℝ) :
    corrExpPDF μ lam x = ENNReal.ofReal (corrExpPDFReal μ lam x) := by rfl

/-- Unfolding identity for `corrExpMeasure`. -/
theorem corrExpMeasure_def {K : ℕ} (μ lam : Fin K → ℝ) :
    corrExpMeasure μ lam = volume.withDensity (corrExpPDF μ lam) := by rfl

/-- Vanishing of `corrExpPDFReal` whenever any coordinate `x k` is negative. -/
theorem corrExpPDFReal_of_neg {K : ℕ} (μ lam x : Fin K → ℝ) {k : Fin K} (hk : x k < 0) :
    corrExpPDFReal μ lam x = 0 := by
  rw [corrExpPDFReal_def, ite_eq_right fun h ↦ not_le.mpr hk (h k).2.2]

/-- Vanishing of `corrExpPDF` whenever any coordinate `x k` is negative. -/
theorem corrExpPDF_of_neg {K : ℕ} (μ lam x : Fin K → ℝ) {k : Fin K} (hk : x k < 0) :
    corrExpPDF μ lam x = 0 := by
  rw [corrExpPDF_def, corrExpPDFReal_of_neg μ lam x hk, ENNReal.ofReal_zero]

/-- In dimension `K = 0`, `corrExpPDFReal μ lam x = 1`. -/
@[simp, grind =]
theorem corrExpPDFReal_finZero (μ lam x : Fin 0 → ℝ) :
    corrExpPDFReal μ lam x = 1 := by
  have h0 : ∀ k : Fin 0, 0 < μ k ∧ |lam k| < 1 ∧ 0 ≤ x k := fun k ↦ k.elim0
  simp only [corrExpPDFReal_def, h0, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact integral_exp_neg_Ioi_zero

private lemma one_sub_sq_pos {l : ℝ} (hl : |l| < 1) : 0 < 1 - l ^ 2 := by
  rw [← sq_abs l]; nlinarith [abs_nonneg l]

private lemma condC_nonneg {l : ℝ} (hl : |l| < 1) : 0 ≤ l ^ 2 / (1 - l ^ 2) :=
  div_nonneg (sq_nonneg _) (one_sub_sq_pos hl).le

private lemma condW_pos {μ l : ℝ} (hμ : 0 < μ) (hl : |l| < 1) : 0 < μ * (1 - l ^ 2) :=
  mul_pos hμ (one_sub_sq_pos hl)

/-- Beaulieu–Hemachandra closed-form integral representation of `corrExpPDFReal`. -/
theorem corrExpPDFReal_eq_beaulieu {K : ℕ} {μ lam x : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (hx : ∀ k, 0 ≤ x k) :
    corrExpPDFReal μ lam x =
      (∏ k : Fin K, (μ k * (1 - lam k ^ 2))⁻¹) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)) * t) *
            ∏ k : Fin K, Real.exp (-x k / (μ k * (1 - lam k ^ 2))) *
              (Complex.hypergeometric0F1 (1 : ℂ) (((x k * lam k ^ 2 * t) /
                (μ k * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re := by
  rw [corrExpPDFReal_def, ite_eq_left (fun k ↦ ⟨hμ k, hlam k, hx k⟩), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hfac : ∀ k : Fin K,
      besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k) =
        ((μ k * (1 - lam k ^ 2))⁻¹ * Real.exp (-(lam k ^ 2 / (1 - lam k ^ 2) * t))) *
          (Real.exp (-x k / (μ k * (1 - lam k ^ 2))) * (Complex.hypergeometric0F1 (1 : ℂ)
            (((x k * lam k ^ 2 * t) / (μ k * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re) := fun k ↦ by
    rw [besselExpCondPDFReal_of_nonneg _ _ t (hx k),
      show Real.exp (-(lam k ^ 2 / (1 - lam k ^ 2)) * t - x k / (μ k * (1 - lam k ^ 2))) =
        Real.exp (-(lam k ^ 2 / (1 - lam k ^ 2) * t)) * Real.exp (-x k / (μ k * (1 - lam k ^ 2)))
        by rw [← Real.exp_add]; congr 1; ring,
      show lam k ^ 2 / (1 - lam k ^ 2) * t * x k / (μ k * (1 - lam k ^ 2)) =
        (x k * lam k ^ 2 * t) / (μ k * (1 - lam k ^ 2) ^ 2) by
          field_simp [(one_sub_sq_pos (hlam k)).ne'], one_div]
    ring
  rw [Finset.prod_congr rfl fun k _ ↦ hfac k, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul, ← mul_assoc,
    mul_left_comm (Real.exp (-t)),
    show Real.exp (-t) * Real.exp (-((∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)) * t)) =
      Real.exp (-((1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)) * t)) by
        rw [← Real.exp_add]; congr 1; ring, mul_assoc]

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun t : ℝ ↦ t ^ 0)).mp (TauCeti.Probability.integrable_pow_expMeasure hr 0)).const_mul r⁻¹)
    (fun t _ ↦ by simp only [pow_zero, smul_eq_mul]; field_simp [hr.ne']) measurableSet_Ioi

private lemma lintegral_exp_neg_Ioi_zero :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi one_pos).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private lemma integrableOn_corrExpIntegrand {K : ℕ} {μ lam x : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (hx : ∀ k, 0 ≤ x k) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K,
      besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k))
      (Set.Ioi 0) := by
  let ε : ℝ := (2 * ((K : ℝ) + 1))⁻¹
  have hε : 0 < ε := by positivity
  have h1Kε : 0 < 1 - (K : ℝ) * ε := sub_pos.mpr <| by
    dsimp only [ε]; rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  let c : Fin K → ℝ := fun k ↦ lam k ^ 2 / (1 - lam k ^ 2)
  let w : Fin K → ℝ := fun k ↦ μ k * (1 - lam k ^ 2)
  let C : ℝ := ∏ k : Fin K, (w k)⁻¹ * Real.exp (c k * x k / (w k * ε))
  have hw : ∀ k, 0 < w k := fun k ↦ condW_pos (hμ k) (hlam k)
  have hc : ∀ k, 0 ≤ c k := fun k ↦ condC_nonneg (hlam k)
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-((1 - (K : ℝ) * ε) * t))) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi h1Kε).const_mul C
  have hmeas : Measurable fun t : ℝ ↦ Real.exp (-t) *
      ∏ k : Fin K, besselExpCondPDFReal (c k) (w k) t (x k) :=
    Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun k _ ↦
      (measurable_uncurry_besselExpCondPDFReal (c k) (w k)).comp
        (measurable_id.prodMk measurable_const))
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun k _ ↦
    besselExpCondPDFReal_nonneg (hw k) (hc k) ht0 (x k)))]
  have hprod_le : ∏ k : Fin K, besselExpCondPDFReal (c k) (w k) t (x k) ≤
      C * Real.exp (((K : ℝ) * ε) * t) := by
    refine (Finset.prod_le_prod₀ (fun k _ ↦ besselExpCondPDFReal_nonneg (hw k) (hc k) ht0 (x k))
      fun k _ ↦ besselExpCondPDFReal_le_exp_mul (hw k) (hc k) ht0 (hx k) hε).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← exp_natCast_mul]; congr 2; ring
  calc Real.exp (-t) * ∏ k : Fin K, besselExpCondPDFReal (c k) (w k) t (x k)
      ≤ Real.exp (-t) * (C * Real.exp (((K : ℝ) * ε) * t)) := by gcongr
    _ = C * Real.exp (-((1 - (K : ℝ) * ε) * t)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Nonnegativity of `corrExpPDFReal` at all parameters and sample points. -/
theorem corrExpPDFReal_nonneg {K : ℕ} (μ lam x : Fin K → ℝ) : 0 ≤ corrExpPDFReal μ lam x := by
  rw [corrExpPDFReal_def]; split_ifs with h
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun k _ ↦
        besselExpCondPDFReal_nonneg (condW_pos (h k).1 (h k).2.1) (condC_nonneg (h k).2.1)
          (le_of_lt ht) (x k))
  · exact le_rfl

/-- Strict positivity of `corrExpPDFReal μ lam x` on the nonnegative orthant. -/
theorem corrExpPDFReal_pos {K : ℕ} {μ lam x : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (hx : ∀ k, 0 ≤ x k) :
    0 < corrExpPDFReal μ lam x := by
  rw [corrExpPDFReal_def, ite_eq_left (fun k ↦ ⟨hμ k, hlam k, hx k⟩)]
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * ∏ k : Fin K,
    besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k)
  have hf_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t := fun t ht ↦
    mul_pos (Real.exp_pos _) (Finset.prod_pos fun k _ ↦
      besselExpCondPDFReal_pos (condW_pos (hμ k) (hlam k)) (condC_nonneg (hlam k))
        (le_of_lt ht) (hx k))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hf_pos t ht).le)
    (integrableOn_corrExpIntegrand hμ hlam hx),
    show Function.support f ∩ Set.Ioi 0 = Set.Ioi 0 by
      ext t; exact ⟨fun h ↦ h.2, fun ht ↦ ⟨(hf_pos t ht).ne', ht⟩⟩]
  simp

private lemma measurableSet_forall_nonneg {K : ℕ} :
    MeasurableSet {x : Fin K → ℝ | ∀ k, 0 ≤ x k} := by
  rw [show {x : Fin K → ℝ | ∀ k, 0 ≤ x k} = ⋂ k : Fin K, (fun x ↦ x k) ⁻¹' Set.Ici 0 by
    ext x; simp]
  exact MeasurableSet.iInter fun k ↦ measurableSet_Ici.preimage (measurable_pi_apply k)

/-- Borel measurability of `corrExpPDFReal μ lam`. -/
@[fun_prop]
theorem measurable_corrExpPDFReal {K : ℕ} (μ lam : Fin K → ℝ) :
    Measurable (corrExpPDFReal μ lam) := by
  by_cases hp : ∀ k, 0 < μ k ∧ |lam k| < 1
  · have hjoint : Measurable fun p : ℝ × (Fin K → ℝ) ↦ Real.exp (-p.1) * ∏ k : Fin K,
        besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) p.1 (p.2 k) :=
      Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun k _ ↦
        (measurable_uncurry_besselExpCondPDFReal _ _).comp
          (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))
    rw [show corrExpPDFReal μ lam = fun x ↦ if x ∈ {y : Fin K → ℝ | ∀ k, 0 ≤ y k} then
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ∏ k : Fin K,
          besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k)
        else 0 by
      ext x; rw [corrExpPDFReal_def]; simp only [Set.mem_ofPred_eq]
      by_cases hx : ∀ k, 0 ≤ x k
      · rw [ite_eq_left (fun k ↦ ⟨(hp k).1, (hp k).2, hx k⟩), ite_eq_left hx]
      · rw [ite_eq_right (fun h ↦ hx fun k ↦ (h k).2.2), ite_eq_right hx]]
    exact Measurable.ite measurableSet_forall_nonneg
      (hjoint.stronglyMeasurable.integral_prod_left).measurable measurable_const
  · rw [show corrExpPDFReal μ lam = 0 by
      ext x; rw [corrExpPDFReal_def]; exact ite_eq_right fun h ↦ hp fun k ↦ ⟨(h k).1, (h k).2.1⟩]
    exact measurable_const

/-- Borel measurability of `corrExpPDF μ lam`. -/
@[fun_prop]
theorem measurable_corrExpPDF {K : ℕ} (μ lam : Fin K → ℝ) : Measurable (corrExpPDF μ lam) :=
  (measurable_corrExpPDFReal μ lam).ennreal_ofReal

/-- Lebesgue integral mixture representation of the extended correlated exponential density. -/
theorem corrExpPDF_eq_lintegral {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) (x : Fin K → ℝ) :
    corrExpPDF μ lam x =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, ENNReal.ofReal (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          (μ k * (1 - lam k ^ 2)) t (x k)) := by
  by_cases hx : ∀ k, 0 ≤ x k
  · rw [corrExpPDF_def, corrExpPDFReal_def, ite_eq_left (fun k ↦ ⟨hμ k, hlam k, hx k⟩)]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ ↦ Real.exp (-t) *
        ∏ k : Fin K, besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          (μ k * (1 - lam k ^ 2)) t (x k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun k _ ↦
        besselExpCondPDFReal_nonneg (condW_pos (hμ k) (hlam k)) (condC_nonneg (hlam k))
          (le_of_lt ht) (x k))
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_corrExpIntegrand hμ hlam hx) hnn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg fun k _ ↦
      besselExpCondPDFReal_nonneg (condW_pos (hμ k) (hlam k)) (condC_nonneg (hlam k))
        (le_of_lt ht) (x k)]
  · rw [corrExpPDF_def, corrExpPDFReal_def,
      ite_eq_right (fun h ↦ hx fun k ↦ (h k).2.2), ENNReal.ofReal_zero]
    push Not at hx; obtain ⟨k₀, hk₀⟩ := hx
    have hzero : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-t)) * ∏ k : Fin K, ENNReal.ofReal
        (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k)) =
        0 := fun t ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀)
        (by rw [besselExpCondPDFReal_of_neg _ _ t hk₀, ENNReal.ofReal_zero]), mul_zero]
    simp [hzero]

/-- Conditional product factorization for Lebesgue expectations under `corrExpMeasure μ lam`. -/
theorem lintegral_corrExpMeasure_prod_eq {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1)
    {g : Fin K → ℝ → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) :
    ∫⁻ x : Fin K → ℝ, (∏ k : Fin K, g k (x k)) ∂corrExpMeasure μ lam =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          (μ k * (1 - lam k ^ 2)) t u) * g k u := by
  have hgprod : Measurable fun x : Fin K → ℝ ↦ ∏ k : Fin K, g k (x k) :=
    Finset.measurable_prod _ fun k _ ↦ (hg k).comp (measurable_pi_apply k)
  rw [corrExpMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_corrExpPDF μ lam) hgprod]
  have hcongr : (fun x : Fin K → ℝ ↦
        (corrExpPDF μ lam * fun y : Fin K → ℝ ↦ ∏ k : Fin K, g k (y k)) x) =
      fun x : Fin K → ℝ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, (ENNReal.ofReal (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          (μ k * (1 - lam k ^ 2)) t (x k)) * g k (x k)) := by
    ext x
    have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t)) * ∏ k : Fin K,
        ENNReal.ofReal (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          (μ k * (1 - lam k ^ 2)) t (x k)) :=
      Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun k _ ↦
        ((measurable_uncurry_besselExpCondPDFReal _ _).comp
          (measurable_id.prodMk measurable_const)).ennreal_ofReal)
    rw [Pi.mul_apply, corrExpPDF_eq_lintegral hμ hlam x, ← lintegral_mul_const _ hm]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hmeas_tx : Measurable fun p : (Fin K → ℝ) × ℝ ↦ ENNReal.ofReal (Real.exp (-p.2)) *
      ∏ k : Fin K, (ENNReal.ofReal (besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
        (μ k * (1 - lam k ^ 2)) p.2 (p.1 k)) * g k (p.1 k)) :=
    Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun k _ ↦ Measurable.mul
      (((measurable_uncurry_besselExpCondPDFReal _ _).comp
        (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))).ennreal_ofReal)
      ((hg k).comp ((measurable_pi_apply k).comp measurable_fst)))
  rw [hcongr, lintegral_lintegral_swap hmeas_tx.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hm : Measurable fun x : Fin K → ℝ ↦ ∏ k : Fin K, (ENNReal.ofReal (besselExpCondPDFReal
      (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t (x k)) * g k (x k)) :=
    Finset.measurable_prod _ fun k _ ↦ Measurable.mul
      ((measurable_besselExpCondPDFReal _ _ t).ennreal_ofReal.comp (measurable_pi_apply k))
      ((hg k).comp (measurable_pi_apply k))
  rw [lintegral_const_mul _ hm, volume_pi]; congr 1
  exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin K ↦ volume) fun k ↦
    (measurable_besselExpCondPDFReal _ _ t).ennreal_ofReal.mul (hg k)

/-- Probability normalization: `corrExpMeasure μ lam` is a probability measure whenever `0 < μ k`
and `|lam k| < 1` for all `k`. -/
theorem isProbabilityMeasure_corrExpMeasure {K : ℕ} {μ lam : Fin K → ℝ}
    (hμ : ∀ k, 0 < μ k) (hlam : ∀ k, |lam k| < 1) :
    IsProbabilityMeasure (corrExpMeasure μ lam) := by
  refine ⟨?_⟩
  let g : Fin K → ℝ → ℝ≥0∞ := fun _ _ ↦ 1
  rw [show (corrExpMeasure μ lam) Set.univ =
      ∫⁻ x : Fin K → ℝ, (∏ k : Fin K, g k (x k)) ∂corrExpMeasure μ lam by simp [g],
    lintegral_corrExpMeasure_prod_eq hμ hlam fun _ ↦ measurable_const]
  have hfac : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∏ k : Fin K, ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal
        (lam k ^ 2 / (1 - lam k ^ 2)) (μ k * (1 - lam k ^ 2)) t u) * g k u =
      ENNReal.ofReal (Real.exp (-t)) := fun t ht ↦ by
    rw [Finset.prod_eq_one fun k _ ↦ by
      simp_rw [g, mul_one]
      exact lintegral_besselExpCondPDFReal_eq_one (condW_pos (hμ k) (hlam k))
        (condC_nonneg (hlam k)) (le_of_lt ht), mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hfac]
  simpa using lintegral_exp_neg_Ioi_zero

private lemma ae_pos_of_withDensity_forall_nonneg {K : ℕ} {f : (Fin K → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hsupp : ∀ x, (¬ ∀ k, 0 ≤ x k) → f x = 0) :
    ∀ᵐ x ∂volume.withDensity f, ∀ k, 0 < x k := by
  have hne0 : ∀ᵐ x ∂(volume : Measure (Fin K → ℝ)), ∀ k : Fin K, x k ≠ 0 := by
    rw [ae_all_iff]; intro k; rw [volume_pi]; exact Measure.ae_eval_ne (fun _ ↦ volume) k 0
  have hnn : ∀ᵐ x ∂volume.withDensity f, ∀ k : Fin K, 0 ≤ x k :=
    (ae_withDensity_iff hf).mpr <| Filter.Eventually.of_forall fun x hfx ↦
      by_contra fun hx ↦ hfx (hsupp x hx)
  filter_upwards [hnn, (withDensity_absolutelyContinuous volume f).ae_le hne0] with x hxnn hxne k
  exact lt_of_le_of_ne (hxnn k) (hxne k).symm

/-- Almost-sure strict coordinate positivity under `corrExpMeasure μ lam`. -/
theorem ae_nonneg_corrExpMeasure {K : ℕ} (μ lam : Fin K → ℝ) :
    ∀ᵐ x ∂corrExpMeasure μ lam, ∀ k, 0 < x k :=
  ae_pos_of_withDensity_forall_nonneg (measurable_corrExpPDF μ lam) fun x hx ↦ by
    rw [corrExpPDF_def, corrExpPDFReal_def, ite_eq_right (fun h ↦ hx fun k ↦ (h k).2.2),
      ENNReal.ofReal_zero]

end CorrelatedExponential

/-! ### 2. Multivariate Correlated Rayleigh Distribution -/

section CorrelatedRayleigh

/-- Real-valued Beaulieu–Hemachandra multivariate correlated Rayleigh density on `Fin K → ℝ`
with marginal scales `σ` and correlation parameters `lam`. -/
def corrRayleighPDFReal {K : ℕ} (σ lam x : Fin K → ℝ) : ℝ :=
  if (∀ k, 0 < σ k ∧ |lam k| < 1 ∧ 0 ≤ x k) then
    (∏ k : Fin K, 2 * x k) * corrExpPDFReal (fun k ↦ 2 * σ k ^ 2) lam (fun k ↦ x k ^ 2)
  else 0

/-- Extended nonnegative Beaulieu–Hemachandra multivariate correlated Rayleigh density. -/
def corrRayleighPDF {K : ℕ} (σ lam x : Fin K → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (corrRayleighPDFReal σ lam x)

/-- Multivariate correlated Rayleigh measure `corrRayleighMeasure σ lam` on `Fin K → ℝ`. -/
def corrRayleighMeasure {K : ℕ} (σ lam : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  volume.withDensity (corrRayleighPDF σ lam)

/-- Unfolding identity for `corrRayleighPDFReal`. -/
theorem corrRayleighPDFReal_def {K : ℕ} (σ lam x : Fin K → ℝ) :
    corrRayleighPDFReal σ lam x =
      if (∀ k, 0 < σ k ∧ |lam k| < 1 ∧ 0 ≤ x k) then
        (∏ k : Fin K, 2 * x k) * corrExpPDFReal (fun k ↦ 2 * σ k ^ 2) lam (fun k ↦ x k ^ 2)
      else 0 := by rfl

/-- Unfolding identity for `corrRayleighPDF`. -/
theorem corrRayleighPDF_def {K : ℕ} (σ lam x : Fin K → ℝ) :
    corrRayleighPDF σ lam x = ENNReal.ofReal (corrRayleighPDFReal σ lam x) := by rfl

/-- Unfolding identity for `corrRayleighMeasure`. -/
theorem corrRayleighMeasure_def {K : ℕ} (σ lam : Fin K → ℝ) :
    corrRayleighMeasure σ lam = volume.withDensity (corrRayleighPDF σ lam) := by rfl

/-- Vanishing of `corrRayleighPDFReal` whenever any coordinate `x k` is negative. -/
theorem corrRayleighPDFReal_of_neg {K : ℕ} (σ lam x : Fin K → ℝ) {k : Fin K} (hk : x k < 0) :
    corrRayleighPDFReal σ lam x = 0 := by
  rw [corrRayleighPDFReal_def, ite_eq_right fun h ↦ not_le.mpr hk (h k).2.2]

/-- Vanishing of `corrRayleighPDF` whenever any coordinate `x k` is negative. -/
theorem corrRayleighPDF_of_neg {K : ℕ} (σ lam x : Fin K → ℝ) {k : Fin K} (hk : x k < 0) :
    corrRayleighPDF σ lam x = 0 := by
  rw [corrRayleighPDF_def, corrRayleighPDFReal_of_neg σ lam x hk, ENNReal.ofReal_zero]

/-- In dimension `K = 0`, `corrRayleighPDFReal σ lam x = 1`. -/
@[simp, grind =]
theorem corrRayleighPDFReal_finZero (σ lam x : Fin 0 → ℝ) :
    corrRayleighPDFReal σ lam x = 1 := by
  simp [corrRayleighPDFReal_def]

/-- Nonnegativity of `corrRayleighPDFReal` at all parameters and sample points. -/
theorem corrRayleighPDFReal_nonneg {K : ℕ} (σ lam x : Fin K → ℝ) :
    0 ≤ corrRayleighPDFReal σ lam x := by
  rw [corrRayleighPDFReal_def]; split_ifs with h
  · exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ mul_nonneg two_pos.le (h k).2.2)
      (corrExpPDFReal_nonneg _ _ _)
  · exact le_rfl

/-- Beaulieu–Hemachandra closed-form integral representation of `corrRayleighPDFReal`. -/
theorem corrRayleighPDFReal_eq_beaulieu {K : ℕ} {σ lam x : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hx : ∀ k, 0 ≤ x k) :
    corrRayleighPDFReal σ lam x =
      (∏ k : Fin K, x k / (σ k ^ 2 * (1 - lam k ^ 2))) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)) * t) *
            ∏ k : Fin K, Real.exp (-x k ^ 2 / (2 * σ k ^ 2 * (1 - lam k ^ 2))) *
              (Complex.hypergeometric0F1 (1 : ℂ) (((x k ^ 2 * lam k ^ 2 * t) /
                (2 * σ k ^ 2 * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re := by
  rw [corrRayleighPDFReal_def, ite_eq_left (fun k ↦ ⟨hσ k, hlam k, hx k⟩),
    corrExpPDFReal_eq_beaulieu (fun k ↦ mul_pos two_pos (sq_pos_of_pos (hσ k)))
      hlam (fun k ↦ sq_nonneg (x k)), ← mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (· * _) (Finset.prod_congr rfl fun k _ ↦ by
    field_simp [(hσ k).ne', (one_sub_sq_pos (hlam k)).ne'])

/-- Borel measurability of `corrRayleighPDFReal σ lam`. -/
@[fun_prop]
theorem measurable_corrRayleighPDFReal {K : ℕ} (σ lam : Fin K → ℝ) :
    Measurable (corrRayleighPDFReal σ lam) := by
  by_cases hp : ∀ k, 0 < σ k ∧ |lam k| < 1
  · have hmeas : Measurable fun x : Fin K → ℝ ↦
        (∏ k : Fin K, 2 * x k) * corrExpPDFReal (fun k ↦ 2 * σ k ^ 2) lam (fun k ↦ x k ^ 2) :=
      Measurable.mul
        (Finset.measurable_prod _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k))
        ((measurable_corrExpPDFReal _ _).comp
          (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).pow_const 2))
    rw [show corrRayleighPDFReal σ lam = fun x ↦ if x ∈ {y : Fin K → ℝ | ∀ k, 0 ≤ y k} then
        (∏ k : Fin K, 2 * x k) * corrExpPDFReal (fun k ↦ 2 * σ k ^ 2) lam (fun k ↦ x k ^ 2)
        else 0 by
      ext x; rw [corrRayleighPDFReal_def]; simp only [Set.mem_ofPred_eq]
      by_cases hx : ∀ k, 0 ≤ x k
      · rw [ite_eq_left (fun k ↦ ⟨(hp k).1, (hp k).2, hx k⟩), ite_eq_left hx]
      · rw [ite_eq_right (fun h ↦ hx fun k ↦ (h k).2.2), ite_eq_right hx]]
    exact Measurable.ite measurableSet_forall_nonneg hmeas measurable_const
  · rw [show corrRayleighPDFReal σ lam = 0 by
      ext x; rw [corrRayleighPDFReal_def]
      exact ite_eq_right fun h ↦ hp fun k ↦ ⟨(h k).1, (h k).2.1⟩]
    exact measurable_const

/-- Borel measurability of `corrRayleighPDF σ lam`. -/
@[fun_prop]
theorem measurable_corrRayleighPDF {K : ℕ} (σ lam : Fin K → ℝ) :
    Measurable (corrRayleighPDF σ lam) :=
  (measurable_corrRayleighPDFReal σ lam).ennreal_ofReal

private lemma lintegral_Ioi_eq_lintegral_of_neg_eq_zero {f : ℝ → ℝ≥0∞}
    (hneg : ∀ x < 0, f x = 0) : ∫⁻ x : ℝ, f x = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
  have hzero : ∫⁻ x in (Set.Ici (0 : ℝ))ᶜ, f x = 0 :=
    (setLIntegral_congr_fun measurableSet_Ici.compl fun x hx ↦ hneg x (not_le.mp hx)).trans
      (by simp)
  rw [← lintegral_add_compl (μ := volume) f (measurableSet_Ici (a := (0 : ℝ))), hzero, add_zero,
    setLIntegral_congr Ioi_ae_eq_Ici.symm]

private lemma corrRayleighPDF_eq_lintegral {K : ℕ} {σ lam : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (x : Fin K → ℝ) :
    corrRayleighPDF σ lam x =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, ENNReal.ofReal (if 0 < x k then
          (2 * x k) * besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
            ((2 * σ k ^ 2) * (1 - lam k ^ 2)) t (x k ^ 2)
        else 0) := by
  by_cases hx : ∀ k, 0 < x k
  · have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
    have hμ0 : ∀ k, 0 < 2 * σ k ^ 2 := fun k ↦ mul_pos two_pos (sq_pos_of_pos (hσ k))
    rw [corrRayleighPDF_def, corrRayleighPDFReal_def,
      ite_eq_left (fun k ↦ ⟨hσ k, hlam k, hx0 k⟩), corrExpPDFReal_def,
      ite_eq_left (fun k ↦ ⟨hμ0 k, hlam k, sq_nonneg (x k)⟩), ← integral_const_mul]
    have hcongr : (fun t : ℝ ↦ (∏ k : Fin K, 2 * x k) * (Real.exp (-t) * ∏ k : Fin K,
          besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
            ((2 * σ k ^ 2) * (1 - lam k ^ 2)) t (x k ^ 2))) =
        fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, ((2 * x k) * besselExpCondPDFReal
          (lam k ^ 2 / (1 - lam k ^ 2)) ((2 * σ k ^ 2) * (1 - lam k ^ 2)) t (x k ^ 2)) := by
      ext t; rw [mul_left_comm, ← Finset.prod_mul_distrib]
    have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ k : Fin K, 0 ≤ (2 * x k) * besselExpCondPDFReal
        (lam k ^ 2 / (1 - lam k ^ 2)) ((2 * σ k ^ 2) * (1 - lam k ^ 2)) t (x k ^ 2) :=
      fun t ht k ↦ mul_nonneg (mul_nonneg two_pos.le (hx0 k)) (besselExpCondPDFReal_nonneg
        (condW_pos (hμ0 k) (hlam k)) (condC_nonneg (hlam k)) (le_of_lt ht) (x k ^ 2))
    have hint := IntegrableOn.congr_fun
      ((integrableOn_corrExpIntegrand hμ0 hlam fun k ↦ sq_nonneg (x k)).const_mul
        (∏ k : Fin K, 2 * x k))
      (fun t _ ↦ by rw [mul_left_comm, ← Finset.prod_mul_distrib]) measurableSet_Ioi
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ ↦ Real.exp (-t) *
        ∏ k : Fin K, ((2 * x k) * besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
          ((2 * σ k ^ 2) * (1 - lam k ^ 2)) t (x k ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun k _ ↦ hpos t ht k)
    rw [hcongr, ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hpos t ht k]
    exact congrArg (ENNReal.ofReal (Real.exp (-t)) * ·)
      (Finset.prod_congr rfl fun k _ ↦ by rw [ite_eq_left (hx k)])
  · push Not at hx; obtain ⟨k₀, hk₀⟩ := hx
    have hzero_l : corrRayleighPDFReal σ lam x = 0 := by
      rw [corrRayleighPDFReal_def]; split_ifs with h
      · rw [Finset.prod_eq_zero (Finset.mem_univ k₀)
          (by simp [le_antisymm hk₀ (h k₀).2.2]), zero_mul]
      · rfl
    have hzero_r : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, ENNReal.ofReal (if 0 < x k then
          (2 * x k) * besselExpCondPDFReal (lam k ^ 2 / (1 - lam k ^ 2))
            ((2 * σ k ^ 2) * (1 - lam k ^ 2)) t (x k ^ 2) else 0) = 0 := fun t ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀)
        (by rw [ite_eq_right (not_lt.mpr hk₀), ENNReal.ofReal_zero]), mul_zero]
    rw [corrRayleighPDF_def, hzero_l, ENNReal.ofReal_zero]; simp [hzero_r]

private lemma lintegral_corrRayleighMeasure_prod_comp {K : ℕ} {a σ lam : Fin K → ℝ}
    (ha : ∀ k, 0 < a k) (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1)
    {g : Fin K → ℝ → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) :
    ∫⁻ x : Fin K → ℝ, (∏ k : Fin K, g k (a k * x k ^ 2)) ∂corrRayleighMeasure σ lam =
      ∫⁻ y : Fin K → ℝ, (∏ k : Fin K, g k (y k))
        ∂corrExpMeasure (fun k ↦ 2 * a k * σ k ^ 2) lam := by
  let c : Fin K → ℝ := fun k ↦ lam k ^ 2 / (1 - lam k ^ 2)
  let wR : Fin K → ℝ := fun k ↦ (2 * σ k ^ 2) * (1 - lam k ^ 2)
  let condRay : Fin K → ℝ → ℝ → ℝ := fun k t u ↦
    if 0 < u then (2 * u) * besselExpCondPDFReal (c k) (wR k) t (u ^ 2) else 0
  have hcond_meas : ∀ k : Fin K, Measurable fun p : ℝ × ℝ ↦ condRay k p.1 p.2 := fun k ↦
    Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
      (Measurable.mul (by fun_prop) ((measurable_uncurry_besselExpCondPDFReal _ _).comp
        (measurable_fst.prodMk (measurable_snd.pow_const 2)))) measurable_const
  have hgprod : Measurable fun x : Fin K → ℝ ↦ ∏ k : Fin K, g k (a k * x k ^ 2) :=
    Finset.measurable_prod _ fun k _ ↦
      (hg k).comp (measurable_const.mul ((measurable_pi_apply k).pow_const 2))
  rw [corrRayleighMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_corrRayleighPDF σ lam) hgprod]
  have hcongr : (fun x : Fin K → ℝ ↦
        (corrRayleighPDF σ lam * fun y : Fin K → ℝ ↦ ∏ k : Fin K, g k (a k * y k ^ 2)) x) =
      fun x : Fin K → ℝ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, (ENNReal.ofReal (condRay k t (x k)) * g k (a k * x k ^ 2)) := by
    ext x
    have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, ENNReal.ofReal (condRay k t (x k)) :=
      Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun k _ ↦
        ((hcond_meas k).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)
    rw [Pi.mul_apply, corrRayleighPDF_eq_lintegral hσ hlam x, ← lintegral_mul_const _ hm]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hmeas_tx : Measurable fun p : (Fin K → ℝ) × ℝ ↦ ENNReal.ofReal (Real.exp (-p.2)) *
      ∏ k : Fin K, (ENNReal.ofReal (condRay k p.2 (p.1 k)) * g k (a k * p.1 k ^ 2)) :=
    Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun k _ ↦ Measurable.mul
      (((hcond_meas k).comp
        (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))).ennreal_ofReal)
      ((hg k).comp
        (measurable_const.mul (((measurable_pi_apply k).comp measurable_fst).pow_const 2))))
  rw [hcongr, lintegral_lintegral_swap hmeas_tx.aemeasurable]
  have hswap : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : Fin K → ℝ, ENNReal.ofReal (Real.exp (-t)) *
        ∏ k : Fin K, (ENNReal.ofReal (condRay k t (x k)) * g k (a k * x k ^ 2)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ∏ k : Fin K, ∫⁻ u : ℝ,
        ENNReal.ofReal (besselExpCondPDFReal (c k) ((2 * a k * σ k ^ 2) * (1 - lam k ^ 2)) t u) *
          g k u := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    let F : Fin K → ℝ → ℝ≥0∞ := fun k u ↦ ENNReal.ofReal (condRay k t u) * g k (a k * u ^ 2)
    have hF : ∀ k, Measurable (F k) := fun k ↦ Measurable.mul
      ((hcond_meas k).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      ((hg k).comp (measurable_const.mul (measurable_id.pow_const 2)))
    have hm_x : Measurable fun x : Fin K → ℝ ↦
        ∏ k : Fin K, (ENNReal.ofReal (condRay k t (x k)) * g k (a k * x k ^ 2)) :=
      Finset.measurable_prod _ fun k _ ↦ (hF k).comp (measurable_pi_apply k)
    rw [lintegral_const_mul _ hm_x, volume_pi]; congr 1
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin K ↦ volume) hF]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hwR : 0 < wR k := condW_pos (mul_pos two_pos (sq_pos_of_pos (hσ k))) (hlam k)
    have hcompl0 : ∫⁻ u in (Set.Ioi (0 : ℝ))ᶜ, F k u = 0 :=
      (setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))).compl (g := fun _ ↦ 0)
        fun u hu ↦ by simp [F, condRay, ite_eq_right (show ¬ 0 < u by simpa using hu)]).trans
        (by simp)
    rw [← lintegral_add_compl (μ := volume) _ (measurableSet_Ioi (a := (0 : ℝ))), hcompl0, add_zero]
    let f : ℝ → ℝ := fun u ↦ a k * u ^ 2
    have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext y; refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ mul_pos (ha k) (sq_pos_of_pos hu), fun hy ↦
        ⟨√(y / a k), Real.sqrt_pos.mpr (div_pos hy (ha k)), by
          dsimp only [f]; rw [Real.sq_sqrt (div_pos hy (ha k)).le]; field_simp [(ha k).ne']⟩⟩
    have hf' : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (2 * a k * u) (Set.Ioi 0) u :=
      fun u _ ↦ by simpa [f, mul_assoc, mul_left_comm, mul_comm] using
        ((hasDerivAt_pow 2 u).const_mul (a k)).hasDerivWithinAt (s := Set.Ioi 0)
    have hf_inj : Set.InjOn f (Set.Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ heq ↦
      (sq_eq_sq₀ (le_of_lt hu₁) (le_of_lt hu₂)).mp (mul_left_cancel₀ (ha k).ne' heq)
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hf_inj
      (fun y : ℝ ↦ ENNReal.ofReal (besselExpCondPDFReal (c k) (a k * wR k) t y) * g k y)
    rw [himg] at hjac
    have hcongr_u : ∫⁻ u in Set.Ioi (0 : ℝ), F k u =
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal |2 * a k * u| *
          (ENNReal.ofReal (besselExpCondPDFReal (c k) (a k * wR k) t (f u)) * g k (f u)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have h2au : 0 ≤ 2 * a k * u := mul_nonneg (mul_nonneg two_pos.le (ha k).le) (le_of_lt hu)
      dsimp only [F, condRay, f]
      rw [ite_eq_left (Set.mem_Ioi.mp hu), ← besselExpCondPDFReal_scale (ha k) hwR,
        ENNReal.ofReal_mul h2au, abs_of_nonneg h2au, mul_assoc]
    rw [hcongr_u, ← hjac, ← lintegral_Ioi_eq_lintegral_of_neg_eq_zero fun y hy ↦ by
      simp [besselExpCondPDFReal_of_neg (c k) (a k * wR k) t hy]]
    congr 2; ext y; congr 1
    rw [show a k * wR k = (2 * a k * σ k ^ 2) * (1 - lam k ^ 2) by dsimp only [wR]; ring]
  rw [hswap]
  exact (lintegral_corrExpMeasure_prod_eq
    (fun k ↦ mul_pos (mul_pos two_pos (ha k)) (sq_pos_of_pos (hσ k))) hlam hg).symm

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

/-- **Scaled coordinatewise squaring pushforward.** For `0 < a k`, `0 < σ k`, and `|lam k| < 1`,
pushing `corrRayleighMeasure σ lam` forward under `x ↦ (fun k ↦ a k * x k ^ 2)` yields
`corrExpMeasure (fun k ↦ 2 * a k * σ k ^ 2) lam`. -/
theorem corrRayleighMeasure_map_sq_mul {K : ℕ} {a σ lam : Fin K → ℝ}
    (ha : ∀ k, 0 < a k) (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) :
    (corrRayleighMeasure σ lam).map (fun x k ↦ a k * x k ^ 2) =
      corrExpMeasure (fun k ↦ 2 * a k * σ k ^ 2) lam := by
  have hT_meas : Measurable fun x : Fin K → ℝ ↦ fun k ↦ a k * x k ^ 2 :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul ((measurable_pi_apply k).pow_const 2)
  let _ : IsProbabilityMeasure (corrExpMeasure (fun k ↦ 2 * a k * σ k ^ 2) lam) :=
    isProbabilityMeasure_corrExpMeasure
      (fun k ↦ mul_pos (mul_pos two_pos (ha k)) (sq_pos_of_pos (hσ k))) hlam
  symm; refine eq_of_lintegral_prod_eq fun g hg ↦ ?_
  have hgprod : Measurable fun y : Fin K → ℝ ↦ ∏ k : Fin K, g k (y k) :=
    Finset.measurable_prod _ fun k _ ↦ (hg k).comp (measurable_pi_apply k)
  rw [lintegral_map hgprod hT_meas]
  exact (lintegral_corrRayleighMeasure_prod_comp ha hσ hlam hg).symm

/-- Probability normalization: `corrRayleighMeasure σ lam` is a probability measure whenever
`0 < σ k` and `|lam k| < 1` for all `k`. -/
theorem isProbabilityMeasure_corrRayleighMeasure {K : ℕ} {σ lam : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) :
    IsProbabilityMeasure (corrRayleighMeasure σ lam) := by
  refine ⟨?_⟩
  have hT_meas : Measurable fun x : Fin K → ℝ ↦ fun k ↦ (1 : ℝ) * x k ^ 2 :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul ((measurable_pi_apply k).pow_const 2)
  rw [show (corrRayleighMeasure σ lam) Set.univ =
      ((corrRayleighMeasure σ lam).map (fun x k ↦ (1 : ℝ) * x k ^ 2)) Set.univ by
    rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ],
    corrRayleighMeasure_map_sq_mul (fun _ : Fin K ↦ one_pos) hσ hlam]
  let _ := isProbabilityMeasure_corrExpMeasure
    (fun k ↦ mul_pos (mul_pos two_pos one_pos) (sq_pos_of_pos (hσ k))) hlam
  exact measure_univ

/-- Almost-sure strict coordinate positivity under `corrRayleighMeasure σ lam`. -/
theorem ae_pos_corrRayleighMeasure {K : ℕ} (σ lam : Fin K → ℝ) :
    ∀ᵐ x ∂corrRayleighMeasure σ lam, ∀ k, 0 < x k :=
  ae_pos_of_withDensity_forall_nonneg (measurable_corrRayleighPDF σ lam) fun x hx ↦ by
    rw [corrRayleighPDF_def, corrRayleighPDFReal_def, ite_eq_right (fun h ↦ hx fun k ↦ (h k).2.2),
      ENNReal.ofReal_zero]

end CorrelatedRayleigh

end ProbabilityTheory

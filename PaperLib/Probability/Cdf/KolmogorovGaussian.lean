/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Kolmogorov–Smirnov Comparison, Location Mixtures, and Lévy Concentration

This module develops quantitative Kolmogorov–Smirnov comparison inequalities for Gaussian laws and
Gaussian location mixtures together with the classical Lévy concentration function on `ℝ`:

1. **Affine invariance and Gaussian Kolmogorov–Smirnov comparison**: exact invariance of
   `ProbabilityTheory.kolmogorovSmirnovDist` under translations `x ↦ x + b` and positive affine
   maps `x ↦ a * x + b` (`0 < a`), same-variance mean-shift bound `|μ₁ - μ₂| / (√(2 * π) * σ)`,
   two-parameter Gaussian comparison `(|μ₁ - μ₂| + |σ₁ - σ₂|) / max σ₁ σ₂` (including singular
   zero-variance boundaries), and centered variance-difference comparison `|v₁ - v₂| / max v₁ v₂`.
2. **Gaussian location mixtures and mixture-disintegration KS triangle inequality**: second-order
   Taylor comparison for convolutions `μ.conv (gaussianReal 0 ⟨σ ^ 2, _⟩)` against
   `gaussianReal 0 ⟨σ ^ 2, _⟩` in both measure-level
   (`∫ y, y ^ 2 ∂μ / (2 * √(2 * π * exp 1) * σ²)`) and random-variable forms (centered and
   uncentered with variance), plus a general disintegration inequality bounding
   `kolmogorovSmirnovDist μ₁ μ₂` by `∫ ω, kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω) ∂P` whenever
   `cdf μ₁` and `cdf μ₂` average `cdf (κ₁ ω)` and `cdf (κ₂ ω)` under `P`.
3. **Lévy concentration function and KS–Lévy transfer**: `ProbabilityTheory.levyConcentrationIcc`
   defined as `sSup (Set.range fun x ↦ μ.real (Set.Icc x (x + ε)))`, its order, range,
   translation-invariance, and singleton-mass API, the atom-mass KS bound
   `μ.real {x} ≤ 2 * kolmogorovSmirnovDist μ ν` against atomless `ν`, the Gaussian concentration
   bound `ε / (√(2 * π) * σ)`, and the KS-to-Lévy bridge
   `levyConcentrationIcc μ ε ≤ levyConcentrationIcc ν ε + 2 * kolmogorovSmirnovDist μ ν`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.levyConcentrationIcc`: the Lévy concentration function
  `sup_{x ∈ ℝ} μ.real [x, x + ε]` of a Borel measure on `ℝ`.

## Main results

* `ProbabilityTheory.kolmogorovSmirnovDist_map_affine`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_add_const`: positive affine and translation
  invariance of `kolmogorovSmirnovDist`.
* `ProbabilityTheory.kolmogorovSmirnovDist_gaussianReal_mean_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_gaussianReal_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_gaussianReal_zero_le_variance_diff`: quantitative
  Kolmogorov–Smirnov comparison bounds between real Gaussian laws.
* `ProbabilityTheory.kolmogorovSmirnovDist_conv_gaussianReal_le_of_mean_zero`,
  `ProbabilityTheory.kolmogorovSmirnovDist_conv_gaussianReal_le_of_integral_eq_zero`,
  `ProbabilityTheory.kolmogorovSmirnovDist_conv_gaussianReal_le`: second-order Kolmogorov–Smirnov
  bounds for Gaussian location mixtures.
* `ProbabilityTheory.kolmogorovSmirnovDist_le_integral_of_cdf_eq_integral`,
  `ProbabilityTheory.kolmogorovSmirnovDist_le_integral_gaussianReal_of_cdf_eq_integral`:
  mixture-disintegration Kolmogorov–Smirnov triangle inequalities.
* `ProbabilityTheory.measureReal_singleton_le_two_mul_kolmogorovSmirnovDist_of_noAtoms`,
  `ProbabilityTheory.levyConcentrationIcc_gaussianReal_le`,
  `ProbabilityTheory.levyConcentrationIcc_le_add_two_mul_kolmogorovSmirnovDist`,
  `ProbabilityTheory.levyConcentrationIcc_le_gaussianReal_add_two_mul_kolmogorovSmirnovDist`:
  atom-mass and Gaussian Lévy concentration bounds and Kolmogorov–Smirnov transfer.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975,
  `doi:10.1007/978-3-642-65809-9`.
* R. N. Bhattacharya and R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*, SIAM,
  2010, `doi:10.1137/1.9780898719895`.
* Pandelis Dodos, Konstantinos Tyros, *Anticoncentration and Berry–Esseen bounds for random
  tensors*, arXiv:2205.00708 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Affine Invariance and Gaussian Kolmogorov–Smirnov Comparison -/

section AffineAndGaussianComparison

private lemma one_le_sqrt_two_pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
  rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
  linarith [Real.two_le_pi]

private lemma nnreal_one_eq_sq : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := by
  apply NNReal.eq; change (1 : ℝ) = (1 : ℝ) ^ 2; norm_num

private lemma gaussianReal_sq_var_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'

private lemma cdf_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (b x : ℝ) :
    cdf (μ.map fun y : ℝ ↦ a * y + b) x = cdf μ ((x - b) / a) := by
  rw [Measure.cdf_map μ _ (by fun_prop : Measurable _).aemeasurable x, cdf_eq_real]
  congr 1; ext y; simp only [Set.mem_preimage, Set.mem_Iic]
  exact ⟨fun h ↦ (le_div_iff₀' ha).mpr (by linarith), fun h ↦ by linarith [(le_div_iff₀' ha).mp h]⟩

private lemma cdf_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (b x : ℝ) :
    cdf (μ.map fun y : ℝ ↦ y + b) x = cdf μ (x - b) := by
  simpa only [one_mul, div_one] using cdf_map_affine μ zero_lt_one b x

/-- Positive affine invariance of `kolmogorovSmirnovDist`: pushing two Borel probability measures
on `ℝ` forward along `x ↦ a * x + b` with `0 < a` preserves their Kolmogorov–Smirnov distance. -/
theorem kolmogorovSmirnovDist_map_affine (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a) (b : ℝ) :
    kolmogorovSmirnovDist (μ.map fun x : ℝ ↦ a * x + b) (ν.map fun x : ℝ ↦ a * x + b) =
      kolmogorovSmirnovDist μ ν := by
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]; intro x
    rw [cdf_map_affine μ ha b x, cdf_map_affine ν ha b x]
    exact abs_cdf_sub_le_kolmogorovSmirnovDist μ ν ((x - b) / a)
  · rw [kolmogorovSmirnovDist_le_iff]; intro y
    have hxy : ((a * y + b) - b) / a = y := by rw [add_sub_cancel_right]; field_simp [ha.ne']
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (μ.map fun x : ℝ ↦ a * x + b) (ν.map fun x : ℝ ↦ a * x + b) (a * y + b)
    rwa [cdf_map_affine μ ha b (a * y + b), cdf_map_affine ν ha b (a * y + b), hxy] at hle

/-- Translation invariance of `kolmogorovSmirnovDist`: shifting two Borel probability measures on
`ℝ` by the same constant `b` preserves their Kolmogorov–Smirnov distance. -/
@[simp]
theorem kolmogorovSmirnovDist_map_add_const (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b : ℝ) :
    kolmogorovSmirnovDist (μ.map fun x : ℝ ↦ x + b) (ν.map fun x : ℝ ↦ x + b) =
      kolmogorovSmirnovDist μ ν := by
  simpa only [one_mul] using kolmogorovSmirnovDist_map_affine μ ν zero_lt_one b

/-- Same-variance Gaussian Kolmogorov–Smirnov mean-shift bound: for any `μ₁, μ₂ : ℝ` and `0 < σ`,
`kolmogorovSmirnovDist (gaussianReal μ₁ ⟨σ ^ 2, _⟩) (gaussianReal μ₂ ⟨σ ^ 2, _⟩) ≤
  |μ₁ - μ₂| / (√(2 * π) * σ)`. -/
theorem kolmogorovSmirnovDist_gaussianReal_mean_le (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    kolmogorovSmirnovDist (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      |μ₁ - μ₂| / (Real.sqrt (2 * Real.pi) * σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := gaussianReal_sq_var_ne_zero hσ
  have hsqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
  change kolmogorovSmirnovDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) ≤ _
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₁ hv x,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₂ hv x, hsqrt]
  have hlip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero ((x - μ₁) / σ) ((x - μ₂) / σ)
  simp only [NNReal.coe_one, mul_one] at hlip
  have hdiff : |(x - μ₁) / σ - (x - μ₂) / σ| = |μ₁ - μ₂| / σ := by
    rw [show (x - μ₁) / σ - (x - μ₂) / σ = -(μ₁ - μ₂) / σ by ring, abs_div, abs_neg,
      abs_of_pos hσ]
  rw [hdiff] at hlip
  exact hlip.trans_eq (by ring)

private lemma mul_exp_neg_sq_div_two_le (x : ℝ) :
    x * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have h1 : x ^ 2 ≤ Real.exp (x ^ 2 - 1) := by linarith [Real.add_one_le_exp (x ^ 2 - 1)]
  have hsq : (x * Real.exp (-(x ^ 2 / 2))) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      show (2 : ℕ) * -(x ^ 2 / 2) = -x ^ 2 by push_cast; ring,
      show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by push_cast; ring]
    calc x ^ 2 * Real.exp (-x ^ 2)
        ≤ Real.exp (x ^ 2 - 1) * Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  exact le_of_sq_le_sq hsq (Real.exp_pos _).le

private lemma two_mul_exp_neg_half_le_sqrt_two_pi :
    2 * Real.exp (-(1 / 2 : ℝ)) ≤ Real.sqrt (2 * Real.pi) := by
  have h_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h_pi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsq : (2 * Real.exp (-(1 / 2 : ℝ))) ^ 2 ≤ (Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul, Real.sq_sqrt (by positivity),
      show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by push_cast; ring, Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two h_e
    nlinarith
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma kolmogorovSmirnovDist_gaussianReal_zero_one_scale_le {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) ≤ 1 - s := by
  let vs : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  change kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vs) ≤ 1 - s
  by_cases hs_half : s ≤ 1 / 2
  · by_cases hs_pos : 0 < s
    · have hv : vs ≠ 0 := gaussianReal_sq_var_ne_zero hs_pos
      have hsqrt : Real.sqrt (vs : ℝ) = s := Real.sqrt_sq hs0
      rw [kolmogorovSmirnovDist_le_iff]; intro x
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv x, sub_zero, hsqrt]
      rcases le_total x 0 with hx | hx
      · have h1 : cdf (gaussianReal 0 1) x ≤ 1 / 2 := by
          simpa using monotone_cdf (gaussianReal 0 1) hx
        have h2 : cdf (gaussianReal 0 1) (x / s) ≤ 1 / 2 := by
          simpa using monotone_cdf (gaussianReal 0 1) (div_nonpos_of_nonpos_of_nonneg hx hs0)
        exact abs_sub_le_iff.mpr ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (x / s)],
          by linarith [cdf_nonneg (gaussianReal 0 1) x]⟩
      · have h1 : 1 / 2 ≤ cdf (gaussianReal 0 1) x := by
          simpa using monotone_cdf (gaussianReal 0 1) hx
        have h2 : 1 / 2 ≤ cdf (gaussianReal 0 1) (x / s) := by
          simpa using monotone_cdf (gaussianReal 0 1) (div_nonneg hx hs0)
        exact abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) x],
          by linarith [cdf_le_one (gaussianReal 0 1) (x / s)]⟩
    · rw [le_antisymm (not_lt.mp hs_pos) hs0, sub_zero]
      exact kolmogorovSmirnovDist_le_one (gaussianReal 0 1) (gaussianReal 0 vs)
  · push Not at hs_half
    have hs_pos : 0 < s := by linarith
    have hv : vs ≠ 0 := gaussianReal_sq_var_ne_zero hs_pos
    have hsqrt : Real.sqrt (vs : ℝ) = s := Real.sqrt_sq hs0
    have h_nonneg_case : ∀ x : ℝ, 0 ≤ x →
        |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x / s)| ≤ 1 - s := by
      intro x hx
      have hx_le : x ≤ x / s := le_div_self hx hs_pos hs1
      have hcdf_le : cdf (gaussianReal 0 1) x ≤ cdf (gaussianReal 0 1) (x / s) :=
        monotone_cdf (gaussianReal 0 1) hx_le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcdf_le)]
      have hderiv : ∀ t, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
        fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
      have hbound : ∀ t ∈ Set.Icc x (x / s),
          ‖deriv (cdf (gaussianReal 0 1)) t‖ ≤
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
        intro t ht
        rw [(hderiv t).deriv, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
          gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [pow_le_pow_left₀ hx ht.1 2]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc x (x / s))
        (Set.left_mem_Icc.mpr hx_le) (Set.right_mem_Icc.mpr hx_le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcdf_le),
        abs_of_nonneg (sub_nonneg.mpr hx_le)] at hmvt
      have h_sub : x / s - x = ((1 - s) / s) * x := by field_simp [hs_pos.ne']
      have h_inv_s : (1 - s) / s ≤ 2 * (1 - s) := (div_le_iff₀ hs_pos).mpr (by nlinarith)
      calc cdf (gaussianReal 0 1) (x / s) - cdf (gaussianReal 0 1) x
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * (x / s - x) := hmvt
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((1 - s) / s) * (x * Real.exp (-(x ^ 2 / 2))) := by
              rw [h_sub]; ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * (1 - s)) * Real.exp (-(1 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h_inv_s (by positivity))
                (mul_exp_neg_sq_div_two_le x) (by positivity) (by positivity)
        _ = (2 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)) * (1 - s) := by ring
        _ ≤ 1 * (1 - s) := mul_le_mul_of_nonneg_right
              ((div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
                two_mul_exp_neg_half_le_sqrt_two_pi) (by linarith)
        _ = 1 - s := one_mul _
    rw [kolmogorovSmirnovDist_le_iff]; intro x
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv x, sub_zero, hsqrt]
    rcases le_total 0 x with hx | hx
    · exact h_nonneg_case x hx
    · rw [show |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x / s)| =
            |cdf (gaussianReal 0 1) (-x) - cdf (gaussianReal 0 1) ((-x) / s)| by
          rw [neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg x,
            TauCeti.Probability.cdf_gaussianReal_zero_one_neg (x / s),
            show (1 - cdf (gaussianReal 0 1) x) - (1 - cdf (gaussianReal 0 1) (x / s)) =
              -(cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x / s)) by ring, abs_neg]]
      exact h_nonneg_case (-x) (neg_nonneg.mpr hx)

private lemma kolmogorovSmirnovDist_gaussianReal_le_of_le (m₁ m₂ : ℝ) {s₁ s₂ : ℝ}
    (hs₂ : 0 ≤ s₂) (hs₁_pos : 0 < s₁) (hs₂₁ : s₂ ≤ s₁) :
    kolmogorovSmirnovDist (gaussianReal m₁ ⟨s₁ ^ 2, sq_nonneg s₁⟩)
        (gaussianReal m₂ ⟨s₂ ^ 2, sq_nonneg s₂⟩) ≤
      (|m₁ - m₂| + |s₁ - s₂|) / s₁ := by
  set s : ℝ := s₂ / s₁
  have hs0 : 0 ≤ s := div_nonneg hs₂ hs₁_pos.le
  have hs1 : s ≤ 1 := (div_le_one hs₁_pos).mpr hs₂₁
  let v₁ : ℝ≥0 := ⟨s₁ ^ 2, sq_nonneg s₁⟩
  let v₂ : ℝ≥0 := ⟨s₂ ^ 2, sq_nonneg s₂⟩
  let vs : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  change kolmogorovSmirnovDist (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≤ _
  -- Step 1: Standardize the first Gaussian to N(0, 1) via x ↦ s₁⁻¹ * x - m₁ / s₁.
  have hcomp : (fun x : ℝ ↦ s₁⁻¹ * x + (-m₁ / s₁)) =
      (fun y : ℝ ↦ y + (-m₁ / s₁)) ∘ (fun x : ℝ ↦ s₁⁻¹ * x) := rfl
  have hmap1 : (gaussianReal m₁ v₁).map (fun x : ℝ ↦ s₁⁻¹ * x + (-m₁ / s₁)) =
      gaussianReal 0 1 := by
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · field_simp [hs₁_pos.ne']; ring
    · apply NNReal.eq; change (s₁⁻¹) ^ 2 * s₁ ^ 2 = 1; field_simp [hs₁_pos.ne']
  have hmap2 : (gaussianReal m₂ v₂).map (fun x : ℝ ↦ s₁⁻¹ * x + (-m₁ / s₁)) =
      gaussianReal ((m₂ - m₁) / s₁) vs := by
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · field_simp [hs₁_pos.ne']; ring
    · apply NNReal.eq; change (s₁⁻¹) ^ 2 * s₂ ^ 2 = s ^ 2; dsimp only [s]
      field_simp [hs₁_pos.ne']
  -- Step 2: Split into mean-shift and pure-scale terms via the KS triangle inequality.
  have hshift : kolmogorovSmirnovDist (gaussianReal ((m₂ - m₁) / s₁) 1)
      (gaussianReal ((m₂ - m₁) / s₁) vs) =
      kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vs) := by
    have h1 : (gaussianReal 0 1).map (fun x : ℝ ↦ x + (m₂ - m₁) / s₁) =
        gaussianReal ((m₂ - m₁) / s₁) 1 := by rw [gaussianReal_map_add_const, zero_add]
    have h2 : (gaussianReal 0 vs).map (fun x : ℝ ↦ x + (m₂ - m₁) / s₁) =
        gaussianReal ((m₂ - m₁) / s₁) vs := by rw [gaussianReal_map_add_const, zero_add]
    rw [← h1, ← h2, kolmogorovSmirnovDist_map_add_const]
  have hmean : kolmogorovSmirnovDist (gaussianReal 0 1)
      (gaussianReal ((m₂ - m₁) / s₁) 1) ≤ |m₁ - m₂| / s₁ := by
    have h := kolmogorovSmirnovDist_gaussianReal_mean_le 0 ((m₂ - m₁) / s₁) zero_lt_one
    rw [← nnreal_one_eq_sq, mul_one,
      show |0 - (m₂ - m₁) / s₁| = |m₁ - m₂| / s₁ by
        rw [zero_sub, abs_neg, abs_div, abs_sub_comm, abs_of_pos hs₁_pos]] at h
    exact h.trans (div_le_self (by positivity) one_le_sqrt_two_pi)
  have hscale :
      kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vs) ≤ |s₁ - s₂| / s₁ := by
    have h : kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vs) ≤ 1 - s :=
      kolmogorovSmirnovDist_gaussianReal_zero_one_scale_le hs0 hs1
    have h_eq : 1 - s = |s₁ - s₂| / s₁ := by
      dsimp only [s]; rw [abs_of_nonneg (sub_nonneg.mpr hs₂₁)]; field_simp [hs₁_pos.ne']
    rwa [h_eq] at h
  calc kolmogorovSmirnovDist (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)
      = kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal ((m₂ - m₁) / s₁) vs) := by
          rw [← kolmogorovSmirnovDist_map_affine (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)
            (inv_pos.mpr hs₁_pos) (-m₁ / s₁), hmap1, hmap2]
    _ ≤ kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal ((m₂ - m₁) / s₁) 1) +
          kolmogorovSmirnovDist (gaussianReal ((m₂ - m₁) / s₁) 1)
            (gaussianReal ((m₂ - m₁) / s₁) vs) := kolmogorovSmirnovDist_triangle _ _ _
    _ = kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal ((m₂ - m₁) / s₁) 1) +
          kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vs) := by rw [hshift]
    _ ≤ |m₁ - m₂| / s₁ + |s₁ - s₂| / s₁ := add_le_add hmean hscale
    _ = (|m₁ - m₂| + |s₁ - s₂|) / s₁ := (add_div _ _ _).symm

/-- **Two-parameter Gaussian Kolmogorov–Smirnov comparison**: for any means `μ₁, μ₂ : ℝ` and
nonnegative standard deviations `σ₁, σ₂ : ℝ` with `0 < max σ₁ σ₂`,
`kolmogorovSmirnovDist (gaussianReal μ₁ ⟨σ₁ ^ 2, _⟩) (gaussianReal μ₂ ⟨σ₂ ^ 2, _⟩) ≤
  (|μ₁ - μ₂| + |σ₁ - σ₂|) / max σ₁ σ₂`. -/
theorem kolmogorovSmirnovDist_gaussianReal_le (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hmax : 0 < max σ₁ σ₂) :
    kolmogorovSmirnovDist (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) ≤
      (|μ₁ - μ₂| + |σ₁ - σ₂|) / max σ₁ σ₂ := by
  rcases le_total σ₂ σ₁ with hle | hle
  · rw [max_eq_left hle] at hmax ⊢
    exact kolmogorovSmirnovDist_gaussianReal_le_of_le μ₁ μ₂ hσ₂ hmax hle
  · rw [max_eq_right hle] at hmax ⊢
    rw [kolmogorovSmirnovDist_comm, abs_sub_comm μ₁ μ₂, abs_sub_comm σ₁ σ₂]
    exact kolmogorovSmirnovDist_gaussianReal_le_of_le μ₂ μ₁ hσ₁ hmax hle

/-- Centered Gaussian Kolmogorov–Smirnov variance-difference comparison: for nonnegative variances
`v₁, v₂ : ℝ` with `0 < max v₁ v₂`,
`kolmogorovSmirnovDist (gaussianReal 0 ⟨v₁, hv₁⟩) (gaussianReal 0 ⟨v₂, hv₂⟩) ≤
  |v₁ - v₂| / max v₁ v₂`. -/
theorem kolmogorovSmirnovDist_gaussianReal_zero_le_variance_diff {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hmax : 0 < max v₁ v₂) :
    kolmogorovSmirnovDist (gaussianReal 0 ⟨v₁, hv₁⟩) (gaussianReal 0 ⟨v₂, hv₂⟩) ≤
      |v₁ - v₂| / max v₁ v₂ := by
  have hmax_sqrt : 0 < max (Real.sqrt v₁) (Real.sqrt v₂) := by
    rcases le_total v₁ v₂ with hle | hle
    · rw [max_eq_right hle] at hmax; exact (Real.sqrt_pos.mpr hmax).trans_le (le_max_right _ _)
    · rw [max_eq_left hle] at hmax; exact (Real.sqrt_pos.mpr hmax).trans_le (le_max_left _ _)
  have hks := kolmogorovSmirnovDist_gaussianReal_le 0 0 (Real.sqrt_nonneg v₁) (Real.sqrt_nonneg v₂)
    hmax_sqrt
  rw [show (⟨(Real.sqrt v₁) ^ 2, sq_nonneg (Real.sqrt v₁)⟩ : ℝ≥0) = ⟨v₁, hv₁⟩ from
      NNReal.eq (Real.sq_sqrt hv₁),
    show (⟨(Real.sqrt v₂) ^ 2, sq_nonneg (Real.sqrt v₂)⟩ : ℝ≥0) = ⟨v₂, hv₂⟩ from
      NNReal.eq (Real.sq_sqrt hv₂), sub_self, abs_zero, zero_add] at hks
  refine hks.trans ?_
  have hmax_sq : (max (Real.sqrt v₁) (Real.sqrt v₂)) ^ 2 = max v₁ v₂ := by
    rcases le_total v₁ v₂ with hle | hle
    · rw [max_eq_right hle, max_eq_right (Real.sqrt_le_sqrt hle), Real.sq_sqrt hv₂]
    · rw [max_eq_left hle, max_eq_left (Real.sqrt_le_sqrt hle), Real.sq_sqrt hv₁]
  have hdiff : |v₁ - v₂| = |Real.sqrt v₁ - Real.sqrt v₂| * (Real.sqrt v₁ + Real.sqrt v₂) := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg v₁) (Real.sqrt_nonneg v₂)), ← abs_mul]
    congr 1; nlinarith [Real.sq_sqrt hv₁, Real.sq_sqrt hv₂]
  have hsum : max (Real.sqrt v₁) (Real.sqrt v₂) ≤ Real.sqrt v₁ + Real.sqrt v₂ :=
    max_le (le_add_of_nonneg_right (Real.sqrt_nonneg v₂))
      (le_add_of_nonneg_left (Real.sqrt_nonneg v₁))
  rw [div_le_div_iff₀ hmax_sqrt hmax, ← hmax_sq, hdiff]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (abs_nonneg (Real.sqrt v₁ - Real.sqrt v₂))) hmax_sqrt.le
  linarith [show |Real.sqrt v₁ - Real.sqrt v₂| * max (Real.sqrt v₁) (Real.sqrt v₂) *
      max (Real.sqrt v₁) (Real.sqrt v₂) =
      |Real.sqrt v₁ - Real.sqrt v₂| * (max (Real.sqrt v₁) (Real.sqrt v₂)) ^ 2 by ring]

end AffineAndGaussianComparison

/-! ### Gaussian Location Mixtures and Mixture Disintegration -/

section GaussianLocationMixtures

private lemma abs_gaussianPDFReal_sub_le (σ : ℝ) (hσ : 0 < σ) (x t : ℝ) :
    |gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ t - gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x| ≤
      |t - x| / (Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change |gaussianPDFReal 0 v t - gaussianPDFReal 0 v x| ≤ _
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hpdf_eq (u : ℝ) :
      gaussianPDFReal 0 v u =
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) := by
    rw [gaussianPDFReal_def]; dsimp only
    rw [hv_coe, sub_zero, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_sq hσ.le, neg_div]
  let g : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 v u
  let g' : ℝ → ℝ := fun u ↦
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (-(u / σ ^ 2) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))
  have hg_deriv (u : ℝ) : HasDerivAt g (g' u) u := by
    rw [show g = fun u ↦ (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
        Real.exp (-(u ^ 2 / (2 * σ ^ 2))) from funext hpdf_eq]
    have hinner : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / (2 * σ ^ 2))) (-(u / σ ^ 2)) u := by
      have h2 := ((by simpa using (hasDerivAt_pow 2 u) :
        HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * u) u).div_const (2 * σ ^ 2)).neg
      convert h2 using 1; field_simp [hσ.ne']
    simpa only [g', mul_comm (Real.exp _)] using
      (hinner.exp).const_mul (Real.sqrt (2 * Real.pi) * σ)⁻¹
  have hbound : ∀ u ∈ Set.uIcc t x,
      ‖deriv g u‖ ≤ (Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2)⁻¹ := by
    intro u _
    rw [(hg_deriv u).deriv, Real.norm_eq_abs]; dsimp only [g']
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (inv_pos.mpr (by positivity)),
      abs_of_pos (sq_pos_of_pos hσ), abs_of_pos (Real.exp_pos _)]
    have hexp_bound : (|u| / σ) * Real.exp (-(u ^ 2 / (2 * σ ^ 2))) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      simpa only [div_pow, sq_abs, div_div, mul_comm (σ ^ 2)] using
        mul_exp_neg_sq_div_two_le (|u| / σ)
    have h_sqrt_e : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul, Real.exp_neg]
    have h_sqrt_prod :
        Real.sqrt (2 * Real.pi * Real.exp 1) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1) :=
      Real.sqrt_mul (by positivity) (Real.exp 1)
    calc (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (|u| / σ ^ 2 * Real.exp (-(u ^ 2 / (2 * σ ^ 2))))
        = (Real.sqrt (2 * Real.pi) * σ ^ 2)⁻¹ *
            ((|u| / σ) * Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) := by field_simp [hσ.ne']
      _ ≤ (Real.sqrt (2 * Real.pi) * σ ^ 2)⁻¹ * Real.exp (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = (Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2)⁻¹ := by
            rw [h_sqrt_e, h_sqrt_prod]; field_simp
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hg_deriv u).differentiableAt) hbound (convex_uIcc t x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x t, abs_sub_comm (g x) (g t)] at hmvt
  simpa only [g, inv_mul_eq_div] using hmvt

private lemma intervalIntegral_abs_sub_endpoint (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, |t - b| = (b - a) ^ 2 / 2) ∧ (∫ t in a..b, |t - a| = (b - a) ^ 2 / 2) := by
  constructor
  · have hcongr : EqOn (fun t ↦ |t - b|) (fun t ↦ b - t) (Set.uIcc a b) := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht; change |t - b| = b - t
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  · have hcongr : EqOn (fun t ↦ |t - a|) (fun t ↦ t - a) (Set.uIcc a b) := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht; change |t - a| = t - a
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable a b)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring

private lemma abs_cdf_gaussianReal_sub_linear_le {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    |cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (x - y) -
        cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) x +
        gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x * y| ≤
      y ^ 2 / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := gaussianReal_sq_var_ne_zero hσ
  let φ : ℝ → ℝ := gaussianPDFReal 0 v
  let C : ℝ := (Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2)⁻¹
  have hφ_cont : Continuous φ := by
    rw [show φ = fun u ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-u ^ 2 / (2 * (v : ℝ))) from funext fun u ↦ by simp [φ, gaussianPDFReal_def]]
    fun_prop
  have hftc : cdf (gaussianReal 0 v) x - cdf (gaussianReal 0 v) (x - y) =
      ∫ t in (x - y)..x, φ t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := cdf (gaussianReal 0 v)) (f' := φ) (a := x - y) (b := x)
      (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv t)
      (hφ_cont.intervalIntegrable _ _)).symm
  have hdiff_eq :
      cdf (gaussianReal 0 v) (x - y) - cdf (gaussianReal 0 v) x + φ x * y =
        ∫ t in (x - y)..x, (φ x - φ t) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hφ_cont.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      sub_sub_cancel, mul_comm, ← hftc]
    ring
  change |cdf (gaussianReal 0 v) (x - y) - cdf (gaussianReal 0 v) x + φ x * y| ≤ _
  rw [hdiff_eq]
  have hstep (a b : ℝ) (hab : a ≤ b) (hlin : ∫ t in a..b, |t - x| = y ^ 2 / 2) :
      |∫ t in a..b, (φ x - φ t)| ≤ y ^ 2 / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
    calc |∫ t in a..b, (φ x - φ t)|
        ≤ ∫ t in a..b, |φ x - φ t| :=
          intervalIntegral.abs_integral_le_integral_abs (μ := volume) hab (f := fun t ↦ φ x - φ t)
      _ ≤ ∫ t in a..b, C * |t - x| :=
          intervalIntegral.integral_mono_on (μ := volume) (f := fun t ↦ |φ x - φ t|)
            (g := fun t ↦ C * |t - x|) hab
            (((continuous_const.sub hφ_cont).abs).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable _ _)
            fun t _ ↦ by
              rw [abs_sub_comm]
              simpa only [φ, v, C, inv_mul_eq_div] using abs_gaussianPDFReal_sub_le σ hσ x t
      _ = C * ∫ t in a..b, |t - x| := intervalIntegral.integral_const_mul _ _
      _ = y ^ 2 / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
            rw [hlin]; dsimp only [C]; ring
  rcases le_total 0 y with hy | hy
  · have hle : x - y ≤ x := by linarith
    exact hstep (x - y) x hle <| by
      simpa only [sub_sub_cancel] using (intervalIntegral_abs_sub_endpoint (x - y) x hle).1
  · have hle : x ≤ x - y := by linarith
    rw [intervalIntegral.integral_symm x (x - y), abs_neg]
    exact hstep x (x - y) hle <| by
      simpa only [sub_sub_cancel_left, even_two, Even.neg_pow] using
        (intervalIntegral_abs_sub_endpoint x (x - y) hle).2

/-- **Gaussian location mixture Kolmogorov–Smirnov bound (measure level, zero mean)**:
for a Borel probability measure `μ` on `ℝ` with `MemLp id 2 μ` and `∫ y, y ∂μ = 0`, and any
`0 < σ`, the convolution `μ ∗ N(0, σ²)` satisfies
`kolmogorovSmirnovDist (μ.conv (gaussianReal 0 ⟨σ ^ 2, _⟩)) (gaussianReal 0 ⟨σ ^ 2, _⟩) ≤
  (∫ y, y ^ 2 ∂μ) / (2 * √(2 * π * exp 1) * σ ^ 2)`. -/
theorem kolmogorovSmirnovDist_conv_gaussianReal_le_of_mean_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ2 : MemLp (id : ℝ → ℝ) 2 μ) (hmean : ∫ y, y ∂μ = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    kolmogorovSmirnovDist (μ.conv (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩))
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      (∫ y, y ^ 2 ∂μ) / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let c : ℝ := 2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2
  have hμ1 : Integrable (fun y : ℝ ↦ y) μ := hμ2.integrable one_le_two
  have hμ_sq : Integrable (fun y : ℝ ↦ y ^ 2) μ := hμ2.integrable_sq
  change kolmogorovSmirnovDist (μ.conv (gaussianReal 0 v)) (gaussianReal 0 v) ≤ _
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  rw [Measure.cdf_conv μ (gaussianReal 0 v) x]
  have hcdf_int : Integrable (fun y : ℝ ↦ cdf (gaussianReal 0 v) (x - y)) μ := by
    have hmeas : AEMeasurable (fun y : ℝ ↦ x - y) μ :=
      (measurable_const.sub measurable_id).aemeasurable
    simpa [Function.comp_def] using
      (Measure.memLp_cdf_comp (gaussianReal 0 v) hmeas 1).integrable le_rfl
  have hlin_int : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 v x * y) μ := hμ1.const_mul _
  have hconst_int : Integrable (fun _ : ℝ ↦ cdf (gaussianReal 0 v) x) μ := integrable_const _
  have hcomb_eq :
      (∫ y, cdf (gaussianReal 0 v) (x - y) ∂μ) - cdf (gaussianReal 0 v) x =
        ∫ y, (cdf (gaussianReal 0 v) (x - y) - cdf (gaussianReal 0 v) x +
          gaussianPDFReal 0 v x * y) ∂μ := by
    have h1 := integral_add (hcdf_int.sub hconst_int) hlin_int
    have h2 := integral_sub hcdf_int hconst_int
    have h3 : ∫ y, gaussianPDFReal 0 v x * y ∂μ = 0 := by rw [integral_const_mul, hmean, mul_zero]
    have h4 : ∫ _ : ℝ, cdf (gaussianReal 0 v) x ∂μ = cdf (gaussianReal 0 v) x := by
      rw [integral_const, probReal_univ, one_smul]
    simp only [Pi.sub_apply] at h1 h2; linarith
  rw [hcomb_eq, ← Real.norm_eq_abs]
  calc ‖∫ y, (cdf (gaussianReal 0 v) (x - y) - cdf (gaussianReal 0 v) x +
          gaussianPDFReal 0 v x * y) ∂μ‖
      ≤ ∫ y, ‖cdf (gaussianReal 0 v) (x - y) - cdf (gaussianReal 0 v) x +
          gaussianPDFReal 0 v x * y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, y ^ 2 / c ∂μ :=
        integral_mono (((hcdf_int.sub hconst_int).add hlin_int).norm) (hμ_sq.div_const c) fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_cdf_gaussianReal_sub_linear_le hσ x y
    _ = (∫ y, y ^ 2 ∂μ) / c := integral_div c _

/-- **Gaussian location mixture Kolmogorov–Smirnov bound (random variable form, zero mean)**:
for a probability space `(Ω, P)`, `Y ∈ L²(P)` with `∫ ω, Y ω ∂P = 0`, and `0 < σ`,
`kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 ⟨σ ^ 2, _⟩)) (gaussianReal 0 ⟨σ ^ 2, _⟩) ≤
  (∫ ω, Y ω ^ 2 ∂P) / (2 * √(2 * π * exp 1) * σ ^ 2)`. -/
theorem kolmogorovSmirnovDist_conv_gaussianReal_le_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY2 : MemLp Y 2 P) (hmean : ∫ ω, Y ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ) :
    kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩))
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      (∫ ω, Y ω ^ 2 ∂P) / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
  have hYaem : AEMeasurable Y P := hY2.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYaem).mpr inferInstance
  have hid2 : MemLp (id : ℝ → ℝ) 2 (P.map Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hYaem).mpr hY2
  have hmean_map : ∫ y, y ∂(P.map Y) = 0 := by
    have h := integral_map hYaem (f := fun y : ℝ ↦ y) aestronglyMeasurable_id; rwa [hmean] at h
  have hsq_map : ∫ y, y ^ 2 ∂(P.map Y) = ∫ ω, Y ω ^ 2 ∂P := integral_map hYaem (by fun_prop)
  simpa only [hsq_map] using
    kolmogorovSmirnovDist_conv_gaussianReal_le_of_mean_zero (P.map Y) hid2 hmean_map hσ

/-- **Gaussian location mixture Kolmogorov–Smirnov bound (uncentered)**:
for a probability space `(Ω, P)`, `Y ∈ L²(P)`, and `0 < σ`,
`kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 ⟨σ ^ 2, _⟩)) (gaussianReal 0 ⟨σ ^ 2, _⟩) ≤
  |∫ ω, Y ω ∂P| / σ + variance Y P / (2 * √(2 * π * exp 1) * σ ^ 2)`. -/
theorem kolmogorovSmirnovDist_conv_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY2 : MemLp Y 2 P) {σ : ℝ} (hσ : 0 < σ) :
    kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩))
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      |∫ ω, Y ω ∂P| / σ + variance Y P / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
  let m : ℝ := ∫ ω, Y ω ∂P
  let Y₀ : Ω → ℝ := fun ω ↦ Y ω - m
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 v)) (gaussianReal 0 v) ≤ _
  have hYaem : AEMeasurable Y P := hY2.aestronglyMeasurable.aemeasurable
  have hY₀2 : MemLp Y₀ 2 P := hY2.sub (memLp_const m)
  have hY₀aem : AEMeasurable Y₀ P := hY₀2.aestronglyMeasurable.aemeasurable
  have hY₀_mean : ∫ ω, Y₀ ω ∂P = 0 := by
    rw [integral_sub (hY2.integrable one_le_two) (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self]
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYaem).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y₀) :=
    (Measure.isProbabilityMeasure_map_iff hY₀aem).mpr inferInstance
  have hconv_shift :
      (P.map Y).conv (gaussianReal 0 v) =
        ((P.map Y₀).conv (gaussianReal 0 v)).map (fun x : ℝ ↦ x + m) := by
    apply Measure.eq_of_cdf; ext x
    have hmeas1 : AEStronglyMeasurable (fun y : ℝ ↦ cdf (gaussianReal 0 v) (x - y)) (P.map Y) :=
      ((monotone_cdf (gaussianReal 0 v)).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable (fun y : ℝ ↦ cdf (gaussianReal 0 v) (x - m - y))
        (P.map Y₀) :=
      ((monotone_cdf (gaussianReal 0 v)).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
    rw [Measure.cdf_conv (P.map Y) (gaussianReal 0 v) x, cdf_map_add_const,
      Measure.cdf_conv (P.map Y₀) (gaussianReal 0 v) (x - m),
      integral_map hYaem hmeas1, integral_map hY₀aem hmeas2]
    congr 1 with ω; dsimp only [Y₀]; ring_nf
  have hgauss_shift : gaussianReal m v = (gaussianReal 0 v).map (fun x : ℝ ↦ x + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  have h_center :
      kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 v)) (gaussianReal m v) ≤
        variance Y P / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) := by
    rw [hconv_shift, hgauss_shift, kolmogorovSmirnovDist_map_add_const, variance_eq_integral hYaem]
    exact kolmogorovSmirnovDist_conv_gaussianReal_le_of_integral_eq_zero hY₀2 hY₀_mean hσ
  have h_mean : kolmogorovSmirnovDist (gaussianReal m v) (gaussianReal 0 v) ≤ |m| / σ := by
    have h1 : kolmogorovSmirnovDist (gaussianReal m v) (gaussianReal 0 v) ≤
        |m| / (Real.sqrt (2 * Real.pi) * σ) := by
      simpa only [sub_zero] using kolmogorovSmirnovDist_gaussianReal_mean_le m 0 hσ
    calc kolmogorovSmirnovDist (gaussianReal m v) (gaussianReal 0 v)
        ≤ |m| / (Real.sqrt (2 * Real.pi) * σ) := h1
      _ ≤ |m| / (1 * σ) := by gcongr; exact one_le_sqrt_two_pi
      _ = |m| / σ := by rw [one_mul]
  calc kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 v)) (gaussianReal 0 v)
      ≤ kolmogorovSmirnovDist ((P.map Y).conv (gaussianReal 0 v)) (gaussianReal m v) +
          kolmogorovSmirnovDist (gaussianReal m v) (gaussianReal 0 v) :=
        kolmogorovSmirnovDist_triangle _ _ _
    _ ≤ variance Y P / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) + |m| / σ :=
        add_le_add h_center h_mean
    _ = |m| / σ + variance Y P / (2 * Real.sqrt (2 * Real.pi * Real.exp 1) * σ ^ 2) :=
        add_comm _ _

/-- **General mixture-disintegration Kolmogorov–Smirnov inequality**:
if `cdf μ₁ x = ∫ ω, cdf (κ₁ ω) x ∂P` and `cdf μ₂ x = ∫ ω, cdf (κ₂ ω) x ∂P` for all `x : ℝ`, and
each integrand `ω ↦ cdf (κᵢ ω) x` is integrable alongside `ω ↦ kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω)`,
then `kolmogorovSmirnovDist μ₁ μ₂ ≤ ∫ ω, kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω) ∂P`. -/
theorem kolmogorovSmirnovDist_le_integral_of_cdf_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {μ₁ μ₂ : Measure ℝ} {κ₁ κ₂ : Ω → Measure ℝ}
    (h₁ : ∀ x : ℝ, cdf μ₁ x = ∫ ω, cdf (κ₁ ω) x ∂P)
    (h₂ : ∀ x : ℝ, cdf μ₂ x = ∫ ω, cdf (κ₂ ω) x ∂P)
    (h₁_int : ∀ x : ℝ, Integrable (fun ω ↦ cdf (κ₁ ω) x) P)
    (h₂_int : ∀ x : ℝ, Integrable (fun ω ↦ cdf (κ₂ ω) x) P)
    (hks_aem : AEStronglyMeasurable (fun ω ↦ kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω)) P) :
    kolmogorovSmirnovDist μ₁ μ₂ ≤ ∫ ω, kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω) ∂P := by
  have hks_int : Integrable (fun ω ↦ kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω)) P :=
    (integrable_const (1 : ℝ)).mono' hks_aem (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
      exact kolmogorovSmirnovDist_le_one _ _)
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  rw [h₁ x, h₂ x, ← integral_sub (h₁_int x) (h₂_int x), ← Real.norm_eq_abs]
  calc ‖∫ ω, (cdf (κ₁ ω) x - cdf (κ₂ ω) x) ∂P‖
      ≤ ∫ ω, ‖cdf (κ₁ ω) x - cdf (κ₂ ω) x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω) ∂P :=
        integral_mono ((h₁_int x).sub (h₂_int x)).norm hks_int fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_cdf_sub_le_kolmogorovSmirnovDist (κ₁ ω) (κ₂ ω) x

/-- **Gaussian-mixture disintegration Kolmogorov–Smirnov inequality**:
if `cdf μ_Z x = ∫ ω, cdf (κ ω) x ∂P` for all `x : ℝ`, and `Y : Ω → ℝ` is `P`-a.e. measurable,
then for any variance `v : ℝ≥0`,
`kolmogorovSmirnovDist μ_Z ((P.map Y).conv (gaussianReal 0 v)) ≤
  ∫ ω, kolmogorovSmirnovDist (κ ω) (gaussianReal (Y ω) v) ∂P`. -/
theorem kolmogorovSmirnovDist_le_integral_gaussianReal_of_cdf_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_Z : Measure ℝ} {κ : Ω → Measure ℝ} {Y : Ω → ℝ} (v : ℝ≥0)
    (hY : AEMeasurable Y P)
    (hZ : ∀ x : ℝ, cdf μ_Z x = ∫ ω, cdf (κ ω) x ∂P)
    (hκ_int : ∀ x : ℝ, Integrable (fun ω ↦ cdf (κ ω) x) P)
    (hks_aem : AEStronglyMeasurable
      (fun ω ↦ kolmogorovSmirnovDist (κ ω) (gaussianReal (Y ω) v)) P) :
    kolmogorovSmirnovDist μ_Z ((P.map Y).conv (gaussianReal 0 v)) ≤
      ∫ ω, kolmogorovSmirnovDist (κ ω) (gaussianReal (Y ω) v) ∂P := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hcdf_shift (y x : ℝ) : cdf (gaussianReal y v) x = cdf (gaussianReal 0 v) (x - y) := by
    have hmap : gaussianReal y v = (gaussianReal 0 v).map (fun z : ℝ ↦ z + y) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [hmap, cdf_map_add_const]
  have hM : ∀ x : ℝ, cdf ((P.map Y).conv (gaussianReal 0 v)) x =
      ∫ ω, cdf (gaussianReal (Y ω) v) x ∂P := fun x ↦ by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ cdf (gaussianReal 0 v) (x - y)) (P.map Y) :=
      ((monotone_cdf (gaussianReal 0 v)).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
    rw [Measure.cdf_conv (P.map Y) (gaussianReal 0 v) x, integral_map hY hmeas]
    congr 1 with ω; exact (hcdf_shift (Y ω) x).symm
  have hM_int : ∀ x : ℝ, Integrable (fun ω ↦ cdf (gaussianReal (Y ω) v) x) P := fun x ↦ by
    rw [show (fun ω ↦ cdf (gaussianReal (Y ω) v) x) =
        cdf (gaussianReal 0 v) ∘ (fun ω ↦ x - Y ω) from funext fun ω ↦ hcdf_shift (Y ω) x]
    exact (Measure.memLp_cdf_comp (gaussianReal 0 v)
      (aemeasurable_const.sub hY) 1).integrable le_rfl
  exact kolmogorovSmirnovDist_le_integral_of_cdf_eq_integral hZ hM hκ_int hM_int hks_aem

end GaussianLocationMixtures

/-! ### Lévy Concentration Function and Kolmogorov–Smirnov Transfer -/

section LevyConcentration

/-- The **Lévy concentration function** of a Borel measure `μ` on `ℝ` at window width `ε : ℝ`:
`levyConcentrationIcc μ ε = sSup (Set.range fun x : ℝ ↦ μ.real (Set.Icc x (x + ε)))`. -/
@[expose] def levyConcentrationIcc (μ : Measure ℝ) (ε : ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ μ.real (Set.Icc x (x + ε)))

/-- Definitional unfolding of `ProbabilityTheory.levyConcentrationIcc`. -/
lemma levyConcentrationIcc_def (μ : Measure ℝ) (ε : ℝ) :
    levyConcentrationIcc μ ε = sSup (Set.range fun x : ℝ ↦ μ.real (Set.Icc x (x + ε))) :=
  rfl

private lemma bddAbove_range_measureReal_Icc_add (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ μ.real (Set.Icc x (x + ε))) :=
  ⟨μ.real Set.univ, by rintro _ ⟨x, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩

/-- Every closed interval `[x, x + ε]` has mass at most `levyConcentrationIcc μ ε` for any finite
Borel measure `μ` on `ℝ`. -/
theorem measureReal_Icc_le_levyConcentrationIcc (μ : Measure ℝ) [IsFiniteMeasure μ] (x ε : ℝ) :
    μ.real (Set.Icc x (x + ε)) ≤ levyConcentrationIcc μ ε :=
  le_csSup (bddAbove_range_measureReal_Icc_add μ ε) ⟨x, rfl⟩

/-- Least-upper-bound characterization of `levyConcentrationIcc`: for any finite Borel measure
`μ` on `ℝ`, `levyConcentrationIcc μ ε ≤ c` iff `μ.real (Set.Icc x (x + ε)) ≤ c` for all `x : ℝ`. -/
theorem levyConcentrationIcc_le_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {ε c : ℝ} :
    levyConcentrationIcc μ ε ≤ c ↔ ∀ x : ℝ, μ.real (Set.Icc x (x + ε)) ≤ c :=
  ⟨fun h x ↦ (measureReal_Icc_le_levyConcentrationIcc μ x ε).trans h,
   fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)⟩

/-- `levyConcentrationIcc μ ε` is nonnegative for every finite Borel measure `μ` on `ℝ`. -/
theorem levyConcentrationIcc_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    0 ≤ levyConcentrationIcc μ ε :=
  measureReal_nonneg.trans (measureReal_Icc_le_levyConcentrationIcc μ 0 ε)

/-- `levyConcentrationIcc μ ε ≤ 1` for every Borel probability measure `μ` on `ℝ`. -/
theorem levyConcentrationIcc_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) :
    levyConcentrationIcc μ ε ≤ 1 :=
  (levyConcentrationIcc_le_iff μ).mpr fun _ ↦ measureReal_le_one

/-- Monotonicity of `levyConcentrationIcc μ` in the window width `ε`. -/
theorem levyConcentrationIcc_mono (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Monotone (levyConcentrationIcc μ) := fun _ ε₂ hε ↦
  (levyConcentrationIcc_le_iff μ).mpr fun x ↦
    (measureReal_mono (Set.Icc_subset_Icc_right (by linarith))).trans
      (measureReal_Icc_le_levyConcentrationIcc μ x ε₂)

/-- Translation invariance of `levyConcentrationIcc`: shifting a Borel finite measure on `ℝ` by `b`
preserves its Lévy concentration function. -/
@[simp]
theorem levyConcentrationIcc_map_add_const (μ : Measure ℝ) [IsFiniteMeasure μ] (b ε : ℝ) :
    levyConcentrationIcc (μ.map fun x : ℝ ↦ x + b) ε = levyConcentrationIcc μ ε := by
  have : IsFiniteMeasure (μ.map fun x : ℝ ↦ x + b) :=
    Measure.isFiniteMeasure_map μ (fun x : ℝ ↦ x + b)
  have hmeas (x : ℝ) :
      (μ.map fun y : ℝ ↦ y + b).real (Set.Icc x (x + ε)) =
        μ.real (Set.Icc (x - b) (x - b + ε)) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Icc]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩
  apply le_antisymm
  · rw [levyConcentrationIcc_le_iff]; intro x; rw [hmeas x]
    exact measureReal_Icc_le_levyConcentrationIcc μ (x - b) ε
  · rw [levyConcentrationIcc_le_iff]; intro y
    have h := measureReal_Icc_le_levyConcentrationIcc (μ.map fun x : ℝ ↦ x + b) (y + b) ε
    rwa [hmeas (y + b), add_sub_cancel_right] at h

/-- At width `ε = 0`, `levyConcentrationIcc μ 0` equals the supremum of singleton masses
`sSup (Set.range fun x : ℝ ↦ μ.real {x})`. -/
theorem levyConcentrationIcc_zero_eq_sSup_singleton (μ : Measure ℝ) :
    levyConcentrationIcc μ 0 = sSup (Set.range fun x : ℝ ↦ μ.real {x}) := by
  simp only [levyConcentrationIcc_def, add_zero, Set.Icc_self]

/-- For every `x : ℝ` and `0 ≤ ε`, the singleton mass `μ.real {x}` is bounded above by
`levyConcentrationIcc μ ε`. -/
theorem measureReal_singleton_le_levyConcentrationIcc (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x} ≤ levyConcentrationIcc μ ε := by
  calc μ.real {x} = μ.real (Set.Icc x x) := by rw [Set.Icc_self]
    _ ≤ μ.real (Set.Icc x (x + ε)) := measureReal_mono (Set.Icc_subset_Icc_right (by linarith))
    _ ≤ levyConcentrationIcc μ ε := measureReal_Icc_le_levyConcentrationIcc μ x ε

private lemma measureReal_Icc_le_add_two_mul_kolmogorovSmirnovDist
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) ≤ ν.real (Set.Icc a b) + 2 * kolmogorovSmirnovDist μ ν := by
  have hIcc_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Tendsto (fun n : ℕ ↦ ρ.real (Set.Ioc (a - ((n : ℝ) + 1)⁻¹) b)) atTop
        (𝓝 (ρ.real (Set.Icc a b))) := by
    have hanti : Antitone (fun n : ℕ ↦ Set.Ioc (a - ((n : ℝ) + 1)⁻¹) b) := fun m n hmn x hx ↦ by
      have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hcast
      exact ⟨by linarith [hx.1], hx.2⟩
    have hinter : ⋂ n : ℕ, Set.Ioc (a - ((n : ℝ) + 1)⁻¹) b = Set.Icc a b := by
      ext x; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_Icc]
      refine ⟨fun h ↦ ⟨le_of_forall_pos_le_add fun δ hδ ↦ ?_, (h 0).2⟩,
        fun ⟨hax, hxb⟩ n ↦
          ⟨by linarith [hax, inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)], hxb⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      rw [one_div] at hn; linarith [(h n).1]
    have htend_enn := tendsto_measure_iInter_atTop
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top ρ _⟩
    rw [hinter] at htend_enn
    exact (ENNReal.continuousAt_toReal (measure_ne_top ρ _)).tendsto.comp htend_enn
  have hstep (n : ℕ) :
      μ.real (Set.Ioc (a - ((n : ℝ) + 1)⁻¹) b) ≤
        ν.real (Set.Ioc (a - ((n : ℝ) + 1)⁻¹) b) + 2 * kolmogorovSmirnovDist μ ν := by
    have hle : a - ((n : ℝ) + 1)⁻¹ ≤ b := by
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith [(abs_le.mp (abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist μ ν hle)).2]
  exact le_of_tendsto_of_tendsto (hIcc_eq μ)
    ((hIcc_eq ν).add tendsto_const_nhds) (Eventually.of_forall hstep)

/-- **Atom mass vs. Kolmogorov–Smirnov distance against an atomless law**:
if `μ, ν` are Borel probability measures on `ℝ` and `ν` has no atoms (`[NullSingletonClass ν]`),
then for every `x : ℝ`, `μ.real {x} ≤ 2 * kolmogorovSmirnovDist μ ν`. -/
theorem measureReal_singleton_le_two_mul_kolmogorovSmirnovDist_of_noAtoms
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (x : ℝ) :
    μ.real {x} ≤ 2 * kolmogorovSmirnovDist μ ν := by
  have h := measureReal_Icc_le_add_two_mul_kolmogorovSmirnovDist μ ν (le_refl x)
  rw [Set.Icc_self] at h
  have hν : ν.real {x} = 0 := by rw [measureReal_def, measure_singleton x, ENNReal.toReal_zero]
  rwa [hν, zero_add] at h

/-- **Gaussian Lévy concentration bound**: for any mean `m : ℝ`, standard deviation `0 < σ`, and
nonnegative width `0 ≤ ε`,
`levyConcentrationIcc (gaussianReal m ⟨σ ^ 2, _⟩) ε ≤ ε / (√(2 * π) * σ)`. -/
theorem levyConcentrationIcc_gaussianReal_le (m : ℝ) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    levyConcentrationIcc (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) ε ≤
      ε / (Real.sqrt (2 * Real.pi) * σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := gaussianReal_sq_var_ne_zero hσ
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  change levyConcentrationIcc (gaussianReal m v) ε ≤ _
  rw [levyConcentrationIcc_le_iff]; intro x
  rw [measureReal_congr (Ioc_ae_eq_Icc.symm : (Set.Icc x (x + ε) : Set ℝ) =ᵐ[gaussianReal m v] _),
    Measure.measureReal_Ioc_eq_cdf_sub (gaussianReal m v) (by linarith)]
  have hlip := abs_cdf_gaussianReal_sub_le m hv (x + ε) x
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
    rw [hv_coe, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]
  rw [hsqrt, add_sub_cancel_left, abs_of_nonneg hε] at hlip
  exact (le_abs_self _).trans (hlip.trans_eq (inv_mul_eq_div _ _))

/-- **Kolmogorov–Smirnov to Lévy concentration bridge**: for any two Borel probability measures
`μ, ν` on `ℝ` and any `ε : ℝ`,
`levyConcentrationIcc μ ε ≤ levyConcentrationIcc ν ε + 2 * kolmogorovSmirnovDist μ ν`. -/
theorem levyConcentrationIcc_le_add_two_mul_kolmogorovSmirnovDist
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) :
    levyConcentrationIcc μ ε ≤ levyConcentrationIcc ν ε + 2 * kolmogorovSmirnovDist μ ν := by
  rcases lt_or_ge ε 0 with hε | hε
  · have h_empty (ρ : Measure ℝ) : levyConcentrationIcc ρ ε = 0 := by
      have hr : (Set.range fun x : ℝ ↦ ρ.real (Set.Icc x (x + ε))) = {0} := by
        ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Set.Icc_eq_empty (by linarith), measureReal_empty],
          fun hr ↦ ⟨0, by rw [hr, Set.Icc_eq_empty (by linarith), measureReal_empty]⟩⟩
      rw [levyConcentrationIcc_def, hr, csSup_singleton]
    rw [h_empty μ, h_empty ν, zero_add]
    exact mul_nonneg zero_le_two (kolmogorovSmirnovDist_nonneg μ ν)
  · rw [levyConcentrationIcc_le_iff]; intro x
    calc μ.real (Set.Icc x (x + ε))
        ≤ ν.real (Set.Icc x (x + ε)) + 2 * kolmogorovSmirnovDist μ ν :=
          measureReal_Icc_le_add_two_mul_kolmogorovSmirnovDist μ ν (by linarith)
      _ ≤ levyConcentrationIcc ν ε + 2 * kolmogorovSmirnovDist μ ν :=
          add_le_add (measureReal_Icc_le_levyConcentrationIcc ν x ε) le_rfl

/-- **Gaussian Kolmogorov–Smirnov anti-concentration corollary**: for any Borel probability measure
`μ` on `ℝ`, mean `m : ℝ`, standard deviation `0 < σ`, and width `0 ≤ ε`,
`levyConcentrationIcc μ ε ≤ ε / (√(2 * π) * σ) + 2 * kolmogorovSmirnovDist μ (gaussianReal m _)`. -/
theorem levyConcentrationIcc_le_gaussianReal_add_two_mul_kolmogorovSmirnovDist
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    levyConcentrationIcc μ ε ≤
      ε / (Real.sqrt (2 * Real.pi) * σ) +
        2 * kolmogorovSmirnovDist μ (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change levyConcentrationIcc μ ε ≤
    ε / (Real.sqrt (2 * Real.pi) * σ) + 2 * kolmogorovSmirnovDist μ (gaussianReal m v)
  exact (levyConcentrationIcc_le_add_two_mul_kolmogorovSmirnovDist μ (gaussianReal m v) ε).trans
    (add_le_add (levyConcentrationIcc_gaussianReal_le m hσ hε) le_rfl)

end LevyConcentration

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact Lévy concentration of a Dirac point mass at any nonnegative width `0 ≤ ε`:
`levyConcentrationIcc (Measure.dirac a) ε = 1`. -/
@[simp]
theorem levyConcentrationIcc_dirac_of_nonneg (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    levyConcentrationIcc (Measure.dirac a) ε = 1 := by
  apply le_antisymm (levyConcentrationIcc_le_one (Measure.dirac a) ε)
  have h := measureReal_Icc_le_levyConcentrationIcc (Measure.dirac a) a ε
  rw [measureReal_def, Measure.dirac_apply' a measurableSet_Icc,
    Set.indicator_of_mem (⟨le_rfl, by linarith⟩ : a ∈ Set.Icc a (a + ε)),
    Pi.one_apply, ENNReal.toReal_one] at h
  exact h

/-- Non-vacuity and strict separation witness for `levyConcentrationIcc` on `Nontrivial ℝ`:
`Measure.dirac 0` achieves `levyConcentrationIcc (Measure.dirac 0) 1 = 1` whereas
`gaussianReal 0 1` satisfies `levyConcentrationIcc (gaussianReal 0 1) 1 ≤ 1 / √(2 * π) < 1`. -/
theorem exists_levyConcentrationIcc_witness :
    Nontrivial ℝ ∧
      levyConcentrationIcc (Measure.dirac (0 : ℝ)) 1 = 1 ∧
      levyConcentrationIcc (gaussianReal 0 1) 1 < 1 := by
  refine ⟨inferInstance, levyConcentrationIcc_dirac_of_nonneg 0 zero_le_one, ?_⟩
  have hle := levyConcentrationIcc_gaussianReal_le 0 zero_lt_one zero_le_one
  rw [← nnreal_one_eq_sq, mul_one] at hle
  have hgt : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]; linarith [Real.two_le_pi]
  exact hle.trans_lt ((div_lt_one (by positivity)).mpr hgt)

/-- Active witness for `kolmogorovSmirnovDist_gaussianReal_le` on `Nontrivial ℝ` with distinct
means and distinct positive standard deviations, attaining strictly positive KS distance. -/
theorem exists_kolmogorovSmirnovDist_gaussianReal_witness :
    Nontrivial ℝ ∧
      0 < kolmogorovSmirnovDist (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
        (gaussianReal 1 ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩) ∧
      kolmogorovSmirnovDist (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
        (gaussianReal 1 ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩) ≤ 1 := by
  let v₁ : ℝ≥0 := ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
  let v₂ : ℝ≥0 := ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩
  change Nontrivial ℝ ∧ 0 < kolmogorovSmirnovDist (gaussianReal 0 v₁) (gaussianReal 1 v₂) ∧
    kolmogorovSmirnovDist (gaussianReal 0 v₁) (gaussianReal 1 v₂) ≤ 1
  have hle : kolmogorovSmirnovDist (gaussianReal 0 v₁) (gaussianReal 1 v₂) ≤
      (|(0 : ℝ) - 1| + |(1 : ℝ) - 2|) / max (1 : ℝ) 2 :=
    kolmogorovSmirnovDist_gaussianReal_le 0 1 zero_le_one (by norm_num) (by norm_num)
  have hpos : 0 < kolmogorovSmirnovDist (gaussianReal 0 v₁) (gaussianReal 1 v₂) := by
    by_contra h
    have heq := (kolmogorovSmirnovDist_eq_zero_iff).mp
      (le_antisymm (not_lt.mp h) (kolmogorovSmirnovDist_nonneg _ _))
    have hm := congrArg (fun ρ : Measure ℝ ↦ ∫ x, x ∂ρ) heq
    have h1 : ∫ x : ℝ, x ∂(gaussianReal 0 v₁) = 0 := integral_id_gaussianReal
    have h2 : ∫ x : ℝ, x ∂(gaussianReal 1 v₂) = 1 := integral_id_gaussianReal
    linarith
  exact ⟨inferInstance, hpos, hle.trans_eq (by norm_num)⟩

/-- Active witness for `kolmogorovSmirnovDist_conv_gaussianReal_le_of_mean_zero` on `Nontrivial ℝ`:
convolving `gaussianReal 0 1` with `gaussianReal 0 1` produces `gaussianReal 0 2`, with strictly
positive KS distance bounded by `1 / (2 * √(2 * π * exp 1))`. -/
theorem exists_kolmogorovSmirnovDist_conv_gaussianReal_witness :
    Nontrivial ℝ ∧
      0 < kolmogorovSmirnovDist ((gaussianReal 0 1).conv (gaussianReal 0 1)) (gaussianReal 0 1) ∧
      kolmogorovSmirnovDist ((gaussianReal 0 1).conv (gaussianReal 0 1)) (gaussianReal 0 1) ≤
        1 / (2 * Real.sqrt (2 * Real.pi * Real.exp 1)) := by
  have hsq : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    simpa using h
  have hle := kolmogorovSmirnovDist_conv_gaussianReal_le_of_mean_zero (gaussianReal 0 1)
    (memLp_id_gaussianReal 2) integral_id_gaussianReal zero_lt_one
  rw [← nnreal_one_eq_sq, hsq, one_pow, mul_one] at hle
  have hpos : 0 < kolmogorovSmirnovDist ((gaussianReal 0 1).conv (gaussianReal 0 1))
      (gaussianReal 0 1) := by
    by_contra h
    have heq := (kolmogorovSmirnovDist_eq_zero_iff).mp
      (le_antisymm (not_lt.mp h) (kolmogorovSmirnovDist_nonneg _ _))
    rw [gaussianReal_conv_gaussianReal, add_zero] at heq
    have hv_eq := congrArg (fun ρ : Measure ℝ ↦ variance id ρ) heq
    simp only [variance_id_gaussianReal, NNReal.coe_add, NNReal.coe_one] at hv_eq
    linarith
  exact ⟨inferInstance, hpos, hle⟩

end Witnesses

end ProbabilityTheory

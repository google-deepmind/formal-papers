module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Heteroscedastic Two-Gaussian Scale-Weighted Decision Threshold

This module develops the one-dimensional heteroscedastic two-Gaussian scale-weighted decision
threshold
$$\Delta(\mu_1, \sigma_1, \mu_2, \sigma_2)
  = \frac{\sigma_2}{\sigma_1 + \sigma_2}\,\mu_1 + \frac{\sigma_1}{\sigma_1 + \sigma_2}\,\mu_2$$
on top of Mathlib's `ProbabilityTheory.gaussianReal` and `ProbabilityTheory.gaussianPDFReal`.

For positive standard deviations $\sigma_1, \sigma_2 > 0$,
$\Delta(\mu_1, \sigma_1, \mu_2, \sigma_2)$ is the unique threshold at equal standardized distance
from $\mu_1$ and $\mu_2$, equalizes the upper tail error probability of
$\mathcal{N}(\mu_1, \sigma_1^2)$ with the lower tail error probability of
$\mathcal{N}(\mu_2, \sigma_2^2)$ at the common value
$\mathcal{N}(0, 1)((\frac{\mu_2 - \mu_1}{\sigma_1 + \sigma_2}, \infty))$, is the unique minimax
threshold classifier minimizing the maximum of the two tail errors over all $t \in \mathbb{R}$, and
coincides with the exact Bayes equal-density midpoint classifier in the homoscedastic case
$\sigma_1 = \sigma_2 > 0$.

## Main declarations

- `ProbabilityTheory.gaussianScaleThreshold`, `ProbabilityTheory.gaussianScaleThreshold_def`,
  `ProbabilityTheory.gaussianScaleThreshold_eq_div`: definition and combined-fraction form.
- `ProbabilityTheory.gaussianScaleThreshold_comm`,
  `ProbabilityTheory.gaussianScaleThreshold_same_mean`,
  `ProbabilityTheory.gaussianScaleThreshold_same_scale`,
  `ProbabilityTheory.gaussianScaleThreshold_scale_mul`,
  `ProbabilityTheory.gaussianScaleThreshold_affine`,
  `ProbabilityTheory.gaussianScaleThreshold_neg`: symmetry, specializations, scale invariance,
  and affine equivariance.
- `ProbabilityTheory.lt_gaussianScaleThreshold`, `ProbabilityTheory.gaussianScaleThreshold_lt`,
  `ProbabilityTheory.gaussianScaleThreshold_mem_Ioo`,
  `ProbabilityTheory.gaussianScaleThreshold_sub_div_eq`,
  `ProbabilityTheory.sub_gaussianScaleThreshold_div_eq`,
  `ProbabilityTheory.gaussianScaleThreshold_sub_div_eq_sub_div`,
  `ProbabilityTheory.eq_gaussianScaleThreshold_of_sub_div_eq`,
  `ProbabilityTheory.sub_div_eq_sub_div_iff_eq_gaussianScaleThreshold`: interval localization and
  unique characterization via equal standardized distance.
- `ProbabilityTheory.gaussianReal_Ioi_gaussianScaleThreshold`,
  `ProbabilityTheory.gaussianReal_Iio_gaussianScaleThreshold`,
  `ProbabilityTheory.gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio`,
  `ProbabilityTheory.gaussianReal_Ioi_eq_Iio_iff_eq_gaussianScaleThreshold`: standardization of
  both Gaussian tails at $\Delta$ and unique equal-tail characterization.
- `ProbabilityTheory.gaussianReal_Ioi_gaussianScaleThreshold_le_max`,
  `ProbabilityTheory.gaussianReal_Ioi_gaussianScaleThreshold_lt_max`,
  `ProbabilityTheory.eq_gaussianScaleThreshold_of_max_tail_le`: minimax optimality and uniqueness
  among all threshold classifiers on $\mathbb{R}$.
- `ProbabilityTheory.gaussianPDFReal_gaussianScaleThreshold_eq`,
  `ProbabilityTheory.lt_gaussianScaleThreshold_iff_gaussianPDFReal_lt`,
  `ProbabilityTheory.gaussianScaleThreshold_lt_iff_gaussianPDFReal_lt`: homoscedastic equal-density
  coincidence and exact Bayes likelihood-ratio decision regions.
- `ProbabilityTheory.gaussianScaleThreshold_zero_one_three_two`,
  `ProbabilityTheory.gaussianScaleThreshold_neg_one_one`,
  `ProbabilityTheory.gaussianReal_Ioi_gaussianScaleThreshold_zero_one_three_two`: concrete
  heteroscedastic and homoscedastic non-vacuity witnesses.

## References

* Lukas Fesser, Sergio Serrano de Haro Iváñez, Karel Devriendt, Melanie Weber, Renaud Lambiotte,
  *Augmentations of Forman's Ricci Curvature and their Applications in Community Detection*,
  arXiv:2306.06474 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal Real

namespace ProbabilityTheory

/-! ### Definition and Algebraic API -/

/-- The scale-weighted decision threshold separating two one-dimensional location–scale
distributions with means `μ₁, μ₂` and scales `σ₁, σ₂`, defined by
`(σ₂ / (σ₁ + σ₂)) * μ₁ + (σ₁ / (σ₁ + σ₂)) * μ₂`. For positive standard deviations `σ₁, σ₂ > 0`,
this is the unique equal-tail and minimax threshold separating `𝒩(μ₁, σ₁²)` and `𝒩(μ₂, σ₂²)`. -/
noncomputable def gaussianScaleThreshold (μ₁ σ₁ μ₂ σ₂ : ℝ) : ℝ :=
  (σ₂ / (σ₁ + σ₂)) * μ₁ + (σ₁ / (σ₁ + σ₂)) * μ₂

/-- Definitional unfolding of `gaussianScaleThreshold`. -/
theorem gaussianScaleThreshold_def (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ =
      (σ₂ / (σ₁ + σ₂)) * μ₁ + (σ₁ / (σ₁ + σ₂)) * μ₂ := by
  rfl

/-- Combined single-fraction form of `gaussianScaleThreshold`. -/
theorem gaussianScaleThreshold_eq_div (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ = (σ₂ * μ₁ + σ₁ * μ₂) / (σ₁ + σ₂) := by
  simp only [gaussianScaleThreshold_def, div_mul_eq_mul_div, add_div]

/-- Swapping the two location–scale pairs leaves `gaussianScaleThreshold` invariant. -/
theorem gaussianScaleThreshold_comm (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ = gaussianScaleThreshold μ₂ σ₂ μ₁ σ₁ := by
  rw [gaussianScaleThreshold_def, gaussianScaleThreshold_def, add_comm σ₁ σ₂, add_comm]

/-- When both distributions share a common mean `μ` and `σ₁ + σ₂ ≠ 0`, the scale-weighted
threshold equals `μ`. -/
@[simp]
theorem gaussianScaleThreshold_same_mean (μ : ℝ) {σ₁ σ₂ : ℝ} (h : σ₁ + σ₂ ≠ 0) :
    gaussianScaleThreshold μ σ₁ μ σ₂ = μ := by
  rw [gaussianScaleThreshold_eq_div]
  have hnum : σ₂ * μ + σ₁ * μ = (σ₁ + σ₂) * μ := by ring
  rw [hnum, mul_div_cancel_left₀ μ h]

/-- When both distributions share the same nonzero scale `σ`, the scale-weighted threshold reduces
to the arithmetic midpoint `(μ₁ + μ₂) / 2`. -/
@[simp]
theorem gaussianScaleThreshold_same_scale (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    gaussianScaleThreshold μ₁ σ μ₂ σ = (μ₁ + μ₂) / 2 := by
  rw [gaussianScaleThreshold_eq_div]
  have hden : σ + σ = σ * 2 := by ring
  have hnum : σ * μ₁ + σ * μ₂ = σ * (μ₁ + μ₂) := by ring
  rw [hden, hnum, mul_div_mul_left _ _ hσ]

/-- Scaling both scale parameters by the same nonzero factor `c` leaves `gaussianScaleThreshold`
unchanged. -/
@[simp]
theorem gaussianScaleThreshold_scale_mul (μ₁ σ₁ μ₂ σ₂ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    gaussianScaleThreshold μ₁ (c * σ₁) μ₂ (c * σ₂) = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ := by
  rw [gaussianScaleThreshold_def, gaussianScaleThreshold_def, ← mul_add,
    mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]

/-- When `σ₁ + σ₂ ≠ 0`, the scale-weighted threshold is equivariant under affine transformations
`x ↦ a * x + b` of the locations. -/
theorem gaussianScaleThreshold_affine (a b μ₁ σ₁ μ₂ σ₂ : ℝ) (h : σ₁ + σ₂ ≠ 0) :
    gaussianScaleThreshold (a * μ₁ + b) σ₁ (a * μ₂ + b) σ₂ =
      a * gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ + b := by
  rw [gaussianScaleThreshold_eq_div, gaussianScaleThreshold_eq_div]
  field_simp [h]
  ring

/-- Negating both means negates `gaussianScaleThreshold` unconditionally. -/
@[simp, grind =]
theorem gaussianScaleThreshold_neg (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    gaussianScaleThreshold (-μ₁) σ₁ (-μ₂) σ₂ = -gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ := by
  rw [gaussianScaleThreshold_def, gaussianScaleThreshold_def]
  ring

/-! ### Order and Equal Standardized Distance Properties -/

/-- Exact offset from `μ₁` to `gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂` when `σ₁ + σ₂ ≠ 0`. -/
theorem gaussianScaleThreshold_sub_left (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (h : σ₁ + σ₂ ≠ 0) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ - μ₁ = (σ₁ / (σ₁ + σ₂)) * (μ₂ - μ₁) := by
  rw [gaussianScaleThreshold_eq_div]
  field_simp [h]
  ring

/-- Exact offset from `gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂` to `μ₂` when `σ₁ + σ₂ ≠ 0`. -/
theorem right_sub_gaussianScaleThreshold (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (h : σ₁ + σ₂ ≠ 0) :
    μ₂ - gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ = (σ₂ / (σ₁ + σ₂)) * (μ₂ - μ₁) := by
  rw [gaussianScaleThreshold_eq_div]
  field_simp [h]
  ring

/-- When `μ₁ < μ₂` and `σ₁, σ₂ > 0`, the threshold strictly exceeds `μ₁`. -/
theorem lt_gaussianScaleThreshold {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ : μ₁ < μ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    μ₁ < gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ := by
  rw [← sub_pos, gaussianScaleThreshold_sub_left μ₁ μ₂ (add_pos hσ₁ hσ₂).ne']
  have hdiff : 0 < μ₂ - μ₁ := sub_pos.mpr hμ
  positivity

/-- When `μ₁ < μ₂` and `σ₁, σ₂ > 0`, the threshold is strictly below `μ₂`. -/
theorem gaussianScaleThreshold_lt {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ : μ₁ < μ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ < μ₂ := by
  rw [← sub_pos, right_sub_gaussianScaleThreshold μ₁ μ₂ (add_pos hσ₁ hσ₂).ne']
  have hdiff : 0 < μ₂ - μ₁ := sub_pos.mpr hμ
  positivity

/-- When `μ₁ < μ₂` and `σ₁, σ₂ > 0`, the scale-weighted threshold lies in `(μ₁, μ₂)`. -/
theorem gaussianScaleThreshold_mem_Ioo {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ : μ₁ < μ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ ∈ Ioo μ₁ μ₂ :=
  ⟨lt_gaussianScaleThreshold hμ hσ₁ hσ₂, gaussianScaleThreshold_lt hμ hσ₁ hσ₂⟩

/-- When `μ₁ ≤ μ₂` and `σ₁, σ₂ > 0`, `μ₁` is at most the scale-weighted threshold. -/
theorem le_gaussianScaleThreshold {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    μ₁ ≤ gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ := by
  rw [← sub_nonneg, gaussianScaleThreshold_sub_left μ₁ μ₂ (add_pos hσ₁ hσ₂).ne']
  have hdiff : 0 ≤ μ₂ - μ₁ := sub_nonneg.mpr hμ
  positivity

/-- When `μ₁ ≤ μ₂` and `σ₁, σ₂ > 0`, the scale-weighted threshold is at most `μ₂`. -/
theorem gaussianScaleThreshold_le {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ ≤ μ₂ := by
  rw [← sub_nonneg, right_sub_gaussianScaleThreshold μ₁ μ₂ (add_pos hσ₁ hσ₂).ne']
  have hdiff : 0 ≤ μ₂ - μ₁ := sub_nonneg.mpr hμ
  positivity

/-- When `μ₁ ≤ μ₂` and `σ₁, σ₂ > 0`, the scale-weighted threshold lies in `[μ₁, μ₂]`. -/
theorem gaussianScaleThreshold_mem_Icc {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ ∈ Icc μ₁ μ₂ :=
  ⟨le_gaussianScaleThreshold hμ hσ₁ hσ₂, gaussianScaleThreshold_le hμ hσ₁ hσ₂⟩

/-- Standardized distance from `μ₁` to `gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂` equals
`(μ₂ - μ₁) / (σ₁ + σ₂)` whenever `σ₁ ≠ 0` and `σ₁ + σ₂ ≠ 0`. -/
theorem gaussianScaleThreshold_sub_div_eq (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (h : σ₁ + σ₂ ≠ 0) :
    (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ - μ₁) / σ₁ = (μ₂ - μ₁) / (σ₁ + σ₂) := by
  rw [gaussianScaleThreshold_sub_left μ₁ μ₂ h]
  field_simp [hσ₁, h]

/-- Standardized distance from `gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂` to `μ₂` equals
`(μ₂ - μ₁) / (σ₁ + σ₂)` whenever `σ₂ ≠ 0` and `σ₁ + σ₂ ≠ 0`. -/
theorem sub_gaussianScaleThreshold_div_eq (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₂ : σ₂ ≠ 0) (h : σ₁ + σ₂ ≠ 0) :
    (μ₂ - gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂) / σ₂ = (μ₂ - μ₁) / (σ₁ + σ₂) := by
  rw [right_sub_gaussianScaleThreshold μ₁ μ₂ h]
  field_simp [hσ₂, h]

/-- Equal standardized distance identity: `(Δ - μ₁) / σ₁ = (μ₂ - Δ) / σ₂` whenever `σ₁ ≠ 0`,
`σ₂ ≠ 0`, and `σ₁ + σ₂ ≠ 0`. -/
theorem gaussianScaleThreshold_sub_div_eq_sub_div (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (h : σ₁ + σ₂ ≠ 0) :
    (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ - μ₁) / σ₁ =
      (μ₂ - gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂) / σ₂ := by
  rw [gaussianScaleThreshold_sub_div_eq μ₁ μ₂ hσ₁ h,
    sub_gaussianScaleThreshold_div_eq μ₁ μ₂ hσ₂ h]

/-- Uniqueness of the equal standardized distance point: if `(t - μ₁) / σ₁ = (μ₂ - t) / σ₂` with
`σ₁ ≠ 0`, `σ₂ ≠ 0`, and `σ₁ + σ₂ ≠ 0`, then `t = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂`. -/
theorem eq_gaussianScaleThreshold_of_sub_div_eq {t μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (h : σ₁ + σ₂ ≠ 0)
    (ht : (t - μ₁) / σ₁ = (μ₂ - t) / σ₂) :
    t = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ := by
  rw [gaussianScaleThreshold_eq_div]
  field_simp [hσ₁, hσ₂] at ht
  field_simp [h]
  linarith

/-- Equivalence characterizing `gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂` as the unique point at equal
standardized distance from `μ₁` and `μ₂` whenever `σ₁ ≠ 0`, `σ₂ ≠ 0`, and `σ₁ + σ₂ ≠ 0`. -/
theorem sub_div_eq_sub_div_iff_eq_gaussianScaleThreshold {t μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (h : σ₁ + σ₂ ≠ 0) :
    (t - μ₁) / σ₁ = (μ₂ - t) / σ₂ ↔ t = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ :=
  ⟨eq_gaussianScaleThreshold_of_sub_div_eq hσ₁ hσ₂ h, fun ht ↦
    ht ▸ gaussianScaleThreshold_sub_div_eq_sub_div μ₁ μ₂ hσ₁ hσ₂ h⟩

/-! ### Gaussian Tail-Error Equality, Minimax Optimality, and Equal-Variance Bayes Optimality -/

private lemma nnreal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
  intro h
  exact (sq_pos_of_pos hσ).ne' (congr_arg NNReal.toReal h)

private lemma gaussianReal_Ioi_eq_std (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ)) (Ioi t) = gaussianReal 0 1 (Ioi ((t - μ) / σ)) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := nnreal_sq_ne_zero hσ
  have hmap : (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).map (fun x ↦ (x - μ) / σ) =
      gaussianReal 0 1 := by
    have hcomp : (fun x ↦ (x - μ) / σ) = (· / σ) ∘ (· - μ) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
      sub_self, gaussianReal_map_div_const, zero_div, div_self hv]
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ioi, div_lt_div_iff_of_pos_right hσ, sub_lt_sub_iff_right]

private lemma gaussianReal_Iio_eq_std (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ)) (Iio t) = gaussianReal 0 1 (Ioi ((μ - t) / σ)) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := nnreal_sq_ne_zero hσ
  have hmap : (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).map (fun x ↦ (μ - x) / σ) =
      gaussianReal 0 1 := by
    have hcomp : (fun x ↦ (μ - x) / σ) = (· / σ) ∘ (μ - ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_sub,
      sub_self, gaussianReal_map_div_const, zero_div, div_self hv]
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ioi, mem_Iio, div_lt_div_iff_of_pos_right hσ, sub_lt_sub_iff_left]

private lemma gaussianReal_Ioo_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal μ v (Ioo a b) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hvol : volume (Ioo a b) = 0 := gaussianReal_absolutelyContinuous' μ hv h0
  rw [Real.volume_Ioo] at hvol
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

private lemma gaussianReal_Ioi_strictAnti (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    gaussianReal μ v (Ioi b) < gaussianReal μ v (Ioi a) := by
  have hdisj : Disjoint (Ioi b) (Ioo a b) :=
    Set.disjoint_left.mpr fun _ hxb hxab ↦ not_lt_of_gt hxb hxab.2
  have hsub : Ioi b ∪ Ioo a b ⊆ Ioi a :=
    Set.union_subset (fun _ hxb ↦ hab.trans hxb) (fun _ hxab ↦ hxab.1)
  have hadd : gaussianReal μ v (Ioi b) + gaussianReal μ v (Ioo a b) ≤ gaussianReal μ v (Ioi a) := by
    rw [← measure_union hdisj measurableSet_Ioo]
    exact measure_mono hsub
  exact (ENNReal.lt_add_right (measure_ne_top _ _)
    (gaussianReal_Ioo_pos μ hv hab).ne').trans_le hadd

private lemma gaussianReal_Iio_strictMono (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    gaussianReal μ v (Iio a) < gaussianReal μ v (Iio b) := by
  have hdisj : Disjoint (Iio a) (Ioo a b) :=
    Set.disjoint_left.mpr fun _ hxa hxab ↦ not_lt_of_gt hxa hxab.1
  have hsub : Iio a ∪ Ioo a b ⊆ Iio b :=
    Set.union_subset (fun _ hxa ↦ hxa.trans hab) (fun _ hxab ↦ hxab.2)
  have hadd : gaussianReal μ v (Iio a) + gaussianReal μ v (Ioo a b) ≤ gaussianReal μ v (Iio b) := by
    rw [← measure_union hdisj measurableSet_Ioo]
    exact measure_mono hsub
  exact (ENNReal.lt_add_right (measure_ne_top _ _)
    (gaussianReal_Ioo_pos μ hv hab).ne').trans_le hadd

private lemma gaussianPDFReal_lt_iff_sq_lt {μ₁ μ₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ₂ v x < gaussianPDFReal μ₁ v x ↔ (x - μ₁) ^ 2 < (x - μ₂) ^ 2 := by
  simp only [gaussianPDFReal_def]
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpref : 0 < (√(2 * π * (v : ℝ)))⁻¹ := by positivity
  have h2v : (0 : ℝ) < 2 * v := by positivity
  rw [mul_lt_mul_iff_right₀ hpref, Real.exp_lt_exp, div_lt_div_iff_of_pos_right h2v, neg_lt_neg_iff]

/-- Standardized upper-tail formula for `𝒩(μ₁, σ₁²)` at `gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂`. -/
theorem gaussianReal_Ioi_gaussianScaleThreshold (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂)) =
      gaussianReal 0 1 (Ioi ((μ₂ - μ₁) / (σ₁ + σ₂))) := by
  rw [gaussianReal_Ioi_eq_std μ₁ hσ₁,
    gaussianScaleThreshold_sub_div_eq μ₁ μ₂ hσ₁.ne' (add_pos hσ₁ hσ₂).ne']

/-- Standardized lower-tail formula for `𝒩(μ₂, σ₂²)` at `gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂`. -/
theorem gaussianReal_Iio_gaussianScaleThreshold (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianReal μ₂ (.mk (σ₂ ^ 2) (sq_nonneg σ₂)) (Iio (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂)) =
      gaussianReal 0 1 (Ioi ((μ₂ - μ₁) / (σ₁ + σ₂))) := by
  rw [gaussianReal_Iio_eq_std μ₂ hσ₂,
    sub_gaussianScaleThreshold_div_eq μ₁ μ₂ hσ₂.ne' (add_pos hσ₁ hσ₂).ne']

/-- Equal tail-error probability theorem: at `Δ = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂`, the upper
tail probability of `𝒩(μ₁, σ₁²)` equals the lower tail probability of `𝒩(μ₂, σ₂²)`. -/
theorem gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂)) =
      gaussianReal μ₂ (.mk (σ₂ ^ 2) (sq_nonneg σ₂)) (Iio (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂)) := by
  rw [gaussianReal_Ioi_gaussianScaleThreshold μ₁ μ₂ hσ₁ hσ₂,
    gaussianReal_Iio_gaussianScaleThreshold μ₁ μ₂ hσ₁ hσ₂]

/-- Unique equal-tail characterization: a real threshold `t` equalizes the upper tail of
`𝒩(μ₁, σ₁²)` and the lower tail of `𝒩(μ₂, σ₂²)` if and only if
`t = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂`. -/
theorem gaussianReal_Ioi_eq_Iio_iff_eq_gaussianScaleThreshold {t μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi t) =
        gaussianReal μ₂ (.mk (σ₂ ^ 2) (sq_nonneg σ₂)) (Iio t) ↔
      t = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio μ₁ μ₂ hσ₁ hσ₂⟩
  have heq := gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio μ₁ μ₂ hσ₁ hσ₂
  rcases lt_trichotomy t (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂) with hlt | rfl | hgt
  · have h1 := gaussianReal_Ioi_strictAnti μ₁ (nnreal_sq_ne_zero hσ₁) hlt
    have h2 := gaussianReal_Iio_strictMono μ₂ (nnreal_sq_ne_zero hσ₂) hlt
    exact absurd ht (ne_of_gt (h2.trans (heq ▸ h1)))
  · rfl
  · have h1 := gaussianReal_Ioi_strictAnti μ₁ (nnreal_sq_ne_zero hσ₁) hgt
    have h2 := gaussianReal_Iio_strictMono μ₂ (nnreal_sq_ne_zero hσ₂) hgt
    exact absurd ht (ne_of_lt ((h1.trans_eq heq).trans h2))

/-- Minimax optimality of `gaussianScaleThreshold`: over all threshold classifiers `t : ℝ`, the
worst-case tail error `max (𝒩(μ₁, σ₁²)(t, ∞)) (𝒩(μ₂, σ₂²)(-∞, t))` is minimized at
`Δ = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂`. -/
theorem gaussianReal_Ioi_gaussianScaleThreshold_le_max (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (t : ℝ) :
    gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂)) ≤
      max (gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi t))
          (gaussianReal μ₂ (.mk (σ₂ ^ 2) (sq_nonneg σ₂)) (Iio t)) := by
  rcases le_total t (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂) with hle | hge
  · exact (measure_mono (Ioi_subset_Ioi hle)).trans (le_max_left _ _)
  · rw [gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio μ₁ μ₂ hσ₁ hσ₂]
    exact (measure_mono (Iio_subset_Iio hge)).trans (le_max_right _ _)

/-- Strict minimax optimality of `gaussianScaleThreshold`: every threshold `t ≠ Δ` incurs strictly
larger worst-case tail error than `Δ = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂`. -/
theorem gaussianReal_Ioi_gaussianScaleThreshold_lt_max (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {t : ℝ} (ht : t ≠ gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂) :
    gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂)) <
      max (gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi t))
          (gaussianReal μ₂ (.mk (σ₂ ^ 2) (sq_nonneg σ₂)) (Iio t)) := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact (gaussianReal_Ioi_strictAnti μ₁ (nnreal_sq_ne_zero hσ₁) hlt).trans_le (le_max_left _ _)
  · rw [gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio μ₁ μ₂ hσ₁ hσ₂]
    exact (gaussianReal_Iio_strictMono μ₂ (nnreal_sq_ne_zero hσ₂) hgt).trans_le (le_max_right _ _)

/-- Uniqueness of the minimax threshold classifier: any threshold `t` whose worst-case tail error
does not exceed that of `Δ = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂` must equal `Δ`. -/
theorem eq_gaussianScaleThreshold_of_max_tail_le {t μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (ht : max (gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁)) (Ioi t))
              (gaussianReal μ₂ (.mk (σ₂ ^ 2) (sq_nonneg σ₂)) (Iio t)) ≤
          gaussianReal μ₁ (.mk (σ₁ ^ 2) (sq_nonneg σ₁))
            (Ioi (gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂))) :
    t = gaussianScaleThreshold μ₁ σ₁ μ₂ σ₂ := by
  by_contra hne
  exact (gaussianReal_Ioi_gaussianScaleThreshold_lt_max μ₁ μ₂ hσ₁ hσ₂ hne).not_ge ht

/-- Homoscedastic equal-density coincidence: for any common nonzero scale `σ` and any common
variance `v : ℝ≥0`, the Gaussian densities of `𝒩(μ₁, v)` and `𝒩(μ₂, v)` coincide at
`Δ = gaussianScaleThreshold μ₁ σ μ₂ σ`. -/
theorem gaussianPDFReal_gaussianScaleThreshold_eq (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (v : ℝ≥0) :
    gaussianPDFReal μ₁ v (gaussianScaleThreshold μ₁ σ μ₂ σ) =
      gaussianPDFReal μ₂ v (gaussianScaleThreshold μ₁ σ μ₂ σ) := by
  rw [gaussianScaleThreshold_same_scale μ₁ μ₂ hσ]
  simp only [gaussianPDFReal_def]
  congr 2
  ring

/-- Homoscedastic Bayes decision region (lower side): for `μ₁ < μ₂`, nonzero `σ`, and positive
common variance `v ≠ 0`, `x < gaussianScaleThreshold μ₁ σ μ₂ σ` holds if and only if
`𝒩(μ₁, v)` has strictly larger density than `𝒩(μ₂, v)` at `x`. -/
theorem lt_gaussianScaleThreshold_iff_gaussianPDFReal_lt {μ₁ μ₂ σ : ℝ} {v : ℝ≥0}
    (hμ : μ₁ < μ₂) (hσ : σ ≠ 0) (hv : v ≠ 0) (x : ℝ) :
    x < gaussianScaleThreshold μ₁ σ μ₂ σ ↔ gaussianPDFReal μ₂ v x < gaussianPDFReal μ₁ v x := by
  rw [gaussianScaleThreshold_same_scale μ₁ μ₂ hσ, gaussianPDFReal_lt_iff_sq_lt hv]
  constructor <;> intro h <;> nlinarith

/-- Homoscedastic Bayes decision region (upper side): for `μ₁ < μ₂`, nonzero `σ`, and positive
common variance `v ≠ 0`, `gaussianScaleThreshold μ₁ σ μ₂ σ < x` holds if and only if
`𝒩(μ₂, v)` has strictly larger density than `𝒩(μ₁, v)` at `x`. -/
theorem gaussianScaleThreshold_lt_iff_gaussianPDFReal_lt {μ₁ μ₂ σ : ℝ} {v : ℝ≥0}
    (hμ : μ₁ < μ₂) (hσ : σ ≠ 0) (hv : v ≠ 0) (x : ℝ) :
    gaussianScaleThreshold μ₁ σ μ₂ σ < x ↔ gaussianPDFReal μ₁ v x < gaussianPDFReal μ₂ v x := by
  rw [gaussianScaleThreshold_same_scale μ₁ μ₂ hσ, gaussianPDFReal_lt_iff_sq_lt hv]
  constructor <;> intro h <;> nlinarith

/-! ### Non-Vacuity Concrete Witnesses -/

/-- Concrete heteroscedastic witness: for `𝒩(0, 1²)` and `𝒩(3, 2²)`, the scale-weighted threshold
equals `1` (strictly distinct from the arithmetic midpoint `3 / 2`). -/
theorem gaussianScaleThreshold_zero_one_three_two :
    gaussianScaleThreshold 0 1 3 2 = 1 := by
  rw [gaussianScaleThreshold_def]
  norm_num

/-- Concrete symmetric homoscedastic witness: for `𝒩(-1, 1²)` and `𝒩(1, 1²)`, the scale-weighted
threshold equals `0`. -/
theorem gaussianScaleThreshold_neg_one_one :
    gaussianScaleThreshold (-1) 1 1 1 = 0 := by
  rw [gaussianScaleThreshold_def]
  norm_num

/-- Concrete Gaussian equal-tail witness on the nontrivial heteroscedastic pair
`𝒩(0, 1)` and `𝒩(3, 4)` at threshold `1`. -/
theorem gaussianReal_Ioi_gaussianScaleThreshold_zero_one_three_two :
    gaussianReal 0 1 (Ioi (gaussianScaleThreshold 0 1 3 2)) =
      gaussianReal 3 4 (Iio (gaussianScaleThreshold 0 1 3 2)) := by
  have h1 : (1 : ℝ≥0) = .mk (1 ^ 2) (sq_nonneg 1) := by ext; norm_num
  have h4 : (4 : ℝ≥0) = .mk (2 ^ 2) (sq_nonneg 2) := by ext; norm_num
  rw [h1, h4]
  exact gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio 0 3
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num)

end ProbabilityTheory

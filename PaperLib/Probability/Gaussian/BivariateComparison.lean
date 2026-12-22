module

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.BivariateGaussian.Plackett
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bivariate Normal Comparison, Upper-Tail Bounds, and Smooth Gaussian Interpolation

This module develops two foundational Gaussian comparison tools under standard Lean axioms:

1. **Integrated Plackett identities and bivariate normal upper-tail estimates**:
   Integrating Plackett's derivative identity `d/dρ Φ₂(x, y; ρ) = φ₂(x, y; ρ)` (imported from
   `PaperLib.Probability.Distributions.BivariateGaussian.Plackett`) in `ρ` gives the exact
   representations `Φ₂(x, y; ρ) - Φ(x) Φ(y) = ∫ t in 0..ρ, φ₂(x, y; t)` and
   `P(X > x, Y > y) - Q(x) Q(y) = ∫ t in 0..ρ, φ₂(x, y; t)`, an explicit upper bound for
   `0 ≤ ρ < 1`, and a uniform upper-tail estimate
   `P(X > x, Y > y) ≤ C(δ) / (x * y) * exp (-(x ^ 2 + y ^ 2) / (2 * (1 + |ρ|)))` valid for all
   `x, y > 0` and `|ρ| ≤ δ < 1`.
2. **Multivariate Stein's identity and smooth Gaussian interpolation**:
   For any finite index type `ι` and positive semidefinite (possibly singular) covariance matrices
   `S, S₁, S₀ : Matrix ι ι ℝ`, we prove multivariate Gaussian integration by parts
   `E[Y_i G(Y)] = ∑ j, S_{ij} E[∂_j G(Y)]` and the smooth Gaussian interpolation formula
   differentiating and integrating `h ↦ E[F(√h Y + √(1 - h) Z)]` along `h ∈ [0, 1]`.

## Main declarations

* `ProbabilityTheory.bivariateStdGaussianCDF_sub_mul_eq_integral`: integrated Plackett formula for
  the joint CDF `Φ₂(x, y; ρ) - Φ(x) Φ(y)`.
* `ProbabilityTheory.bivariateStdNormal_Ioi_sub_mul_eq_integral`: integrated Plackett formula for
  the upper-orthant probability `P(X > x, Y > y) - Q(x) Q(y)`.
* `ProbabilityTheory.bivariateStdNormal_Ioi_sub_mul_le`: explicit upper bound on
  `P(X > x, Y > y) - Q(x) Q(y)` for `0 ≤ ρ < 1`.
* `ProbabilityTheory.bivariateTailConst`, `ProbabilityTheory.bivariateTailConst_pos`,
  `ProbabilityTheory.bivariateStdNormal_Ioi_le_of_le`: uniform bivariate Gaussian upper-tail bound
  for all `x, y > 0` and `|ρ| ≤ δ < 1`.
* `ProbabilityTheory.partial₁`, `ProbabilityTheory.partial₁_def`, `ProbabilityTheory.partial₂`,
  `ProbabilityTheory.partial₂_def`: first- and second-order coordinate partial derivatives on
  `ι → ℝ`.
* `ProbabilityTheory.integral_mul_eq_sum_integral_partial₁_multivariateGaussian`: multivariate
  Stein's identity for any positive semidefinite covariance matrix.
* `ProbabilityTheory.gaussian_interpolation_hasDerivAt`,
  `ProbabilityTheory.gaussian_interpolation_sub_eq_integral`: differential and integrated smooth
  Gaussian interpolation formulas on finite-dimensional spaces.

## References

* Zhijun Ning, Zhongquan Tan, *The asymptotic relation between the first crossing point and the
  last exit time of Gaussian order statistics sequences*, arXiv:2303.01088 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Integrated Plackett Identities and Bivariate Normal Upper-Tail Bounds -/

section BivariatePlackett

private lemma one_sub_sq_pos {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg r]

private lemma continuousOn_bivariateStdGaussianPDF_corr (x y : ℝ) {s : Set ℝ}
    (hs : ∀ t ∈ s, |t| < 1) : ContinuousOn (fun t ↦ bivariateStdGaussianPDF x y t) s := by
  refine ContinuousOn.congr (f := fun t ↦ (2 * π * √(1 - t ^ 2))⁻¹ *
    Real.exp (-(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)))) ?_ ?_
  · intro t ht
    have htsq : 0 < 1 - t ^ 2 := one_sub_sq_pos (hs t ht)
    have hmul : 2 * π * √(1 - t ^ 2) ≠ 0 := by positivity
    have hden : 2 * (1 - t ^ 2) ≠ 0 := by positivity
    have hsub : ContinuousAt (fun r : ℝ ↦ 1 - r ^ 2) t :=
      continuousAt_const.sub ((continuous_pow 2).continuousAt)
    have hnum : ContinuousAt (fun r : ℝ ↦ -(x ^ 2 - 2 * r * x * y + y ^ 2)) t := by
      exact (((continuousAt_const.sub
        (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul
          continuousAt_const)).add continuousAt_const).neg)
    exact (ContinuousAt.mul ((continuousAt_const.mul hsub.sqrt).inv₀ hmul)
      (Real.continuous_exp.continuousAt.comp
        (hnum.div (continuousAt_const.mul hsub) hden))).continuousWithinAt
  · intro t ht
    exact bivariateStdGaussianPDF_of_abs_lt_one (hs t ht)

/-- Integrated Plackett formula for the standard bivariate normal joint CDF: for `|ρ| < 1`,
`Φ₂(x, y; ρ) - Φ(x) * Φ(y) = ∫ t in 0..ρ, φ₂(x, y; t)`. -/
theorem bivariateStdGaussianCDF_sub_mul_eq_integral (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussianCDF x y ρ - cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y =
      ∫ t in (0 : ℝ)..ρ, bivariateStdGaussianPDF x y t := by
  have hsub : ∀ t ∈ uIcc (0 : ℝ) ρ, |t| < 1 := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [abs_of_nonneg h0]
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self ρ) hρ)
    · rw [abs_of_nonpos h0]
      have : -ρ ≤ |ρ| := neg_le_abs ρ
      linarith
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) ρ,
      HasDerivAt (fun r ↦ bivariateStdGaussianCDF x y r) (bivariateStdGaussianPDF x y t) t :=
    fun t ht ↦ hasDerivAt_bivariateStdGaussianCDF_corr x y (hsub t ht)
  have hcont := continuousOn_bivariateStdGaussianPDF_corr x y hsub
  rw [← bivariateStdGaussianCDF_zero x y]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

/-- Integrated Plackett formula for upper-orthant probabilities: for `|ρ| < 1`,
`P(X > x, Y > y) - Q(x) * Q(y) = ∫ t in 0..ρ, φ₂(x, y; t)`. -/
theorem bivariateStdNormal_Ioi_sub_mul_eq_integral (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) - gaussianQ x * gaussianQ y =
      ∫ t in (0 : ℝ)..ρ, bivariateStdGaussianPDF x y t := by
  rw [← bivariateStdGaussianCDF_eq_measureReal_Ioi x y hρ.le,
    gaussianQ_eq_cdf_neg x, gaussianQ_eq_cdf_neg y,
    bivariateStdGaussianCDF_sub_mul_eq_integral (-x) (-y) hρ]
  exact intervalIntegral.integral_congr fun t _ ↦ bivariateStdGaussianPDF_neg_neg x y t

private lemma quadForm_ge_sum_sq_div (x y : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (x ^ 2 + y ^ 2) / (2 * (1 + t)) ≤ (x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)) := by
  have h1t : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h1tsq : 0 < 1 - t ^ 2 := by nlinarith
  have hid : (x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)) =
      (x ^ 2 + y ^ 2) / (2 * (1 + t)) + t * (x - y) ^ 2 / (2 * (1 - t ^ 2)) := by
    field_simp [h1pt.ne', h1tsq.ne']
    ring
  rw [hid]
  have hnonneg : 0 ≤ t * (x - y) ^ 2 / (2 * (1 - t ^ 2)) := by positivity
  linarith

/-- Explicit upper bound on the excess bivariate upper-orthant probability for nonnegative
correlation `0 ≤ ρ < 1`:
`P(X > x, Y > y) - Q(x) Q(y) ≤ ρ / (2π √(1 - ρ²)) * exp(-(x² + y²) / (2(1 + ρ)))`. -/
theorem bivariateStdNormal_Ioi_sub_mul_le (x y : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) - gaussianQ x * gaussianQ y ≤
      ρ / (2 * π * √(1 - ρ ^ 2)) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
  have hρ : |ρ| < 1 := by rw [abs_of_nonneg hρ0]; exact hρ1
  rw [bivariateStdNormal_Ioi_sub_mul_eq_integral x y hρ]
  have hρsq : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hcont : ContinuousOn (fun t ↦ bivariateStdGaussianPDF x y t) (uIcc 0 ρ) :=
    continuousOn_bivariateStdGaussianPDF_corr x y fun t ht ↦ by
      rw [uIcc_of_le hρ0] at ht
      rw [abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hρ1
  have hmono : ∫ t in (0 : ℝ)..ρ, bivariateStdGaussianPDF x y t ≤
      ∫ _ in (0 : ℝ)..ρ,
        (2 * π * √(1 - ρ ^ 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
    refine intervalIntegral.integral_mono_on hρ0 hcont.intervalIntegrable
      intervalIntegrable_const fun t ht ↦ ?_
    have ht_abs : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hρ1
    rw [bivariateStdGaussianPDF_of_abs_lt_one ht_abs]
    have htsq_ge : 1 - ρ ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hpref : (2 * π * √(1 - t ^ 2))⁻¹ ≤ (2 * π * √(1 - ρ ^ 2))⁻¹ :=
      inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htsq_ge) (by positivity))
    have hexp_le : -(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2)) ≤
        -(x ^ 2 + y ^ 2) / (2 * (1 + ρ)) := by
      have h1 := quadForm_ge_sum_sq_div x y ht.1 (lt_of_le_of_lt ht.2 hρ1)
      have h2 : (x ^ 2 + y ^ 2) / (2 * (1 + ρ)) ≤ (x ^ 2 + y ^ 2) / (2 * (1 + t)) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith [ht.1]) (by linarith [ht.2])
      have h3 := le_trans h2 h1
      linarith [neg_div (2 * (1 - t ^ 2)) (x ^ 2 - 2 * t * x * y + y ^ 2),
        neg_div (2 * (1 + ρ)) (x ^ 2 + y ^ 2)]
    exact mul_le_mul hpref (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (by positivity)
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Explicit positive constant appearing in the uniform bivariate Gaussian upper-tail bound
for `|ρ| ≤ δ < 1`. -/
def bivariateTailConst (δ : ℝ) : ℝ :=
  max ((√(2 * π))⁻¹ * √((1 + δ) / (1 - ((1 + √δ) / 2) ^ 2)))
    ((2 * π)⁻¹ * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹)

/-- Definitional unfolding of `bivariateTailConst`. -/
theorem bivariateTailConst_def (δ : ℝ) :
    bivariateTailConst δ =
      max ((√(2 * π))⁻¹ * √((1 + δ) / (1 - ((1 + √δ) / 2) ^ 2)))
        ((2 * π)⁻¹ * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹) := by rfl

/-- `bivariateTailConst δ` is strictly positive whenever `0 ≤ δ < 1`. -/
theorem bivariateTailConst_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 < bivariateTailConst δ := by
  rw [bivariateTailConst_def]
  have hsqrt_lt : √δ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have h1 : 0 < 1 + δ := by linarith
  have hq : (1 + √δ) / 2 < 1 := by linarith
  have hq0 : 0 ≤ (1 + √δ) / 2 := by linarith [Real.sqrt_nonneg δ]
  have h2 : 0 < 1 - ((1 + √δ) / 2) ^ 2 := by nlinarith
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma bivariateStdNormal_snd_Ioi {ρ : ℝ} (hρ : |ρ| ≤ 1) (y : ℝ) :
    (bivariateStdNormal ρ).real (univ ×ˢ Ioi y) = gaussianQ y := by
  have hswap := bivariateStdGaussian_map_swap ρ
  have hmap : (bivariateStdNormal ρ).map Prod.snd = gaussianReal 0 1 := by
    have hfst : (bivariateStdNormal ρ).map Prod.fst = gaussianReal 0 1 := by
      rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ,
        Measure.map_map measurable_fst (by fun_prop)]
      simp [Function.comp_def]
    rw [← hswap, Measure.map_map measurable_snd measurable_swap]
    exact hfst
  rw [gaussianQ_eq_measureReal_Ioi, ← hmap, Measure.real_def, Measure.real_def,
    Measure.map_apply measurable_snd measurableSet_Ioi]
  congr 2
  ext p
  simp

private lemma gaussianQ_le_inv_mul_exp {x : ℝ} (hx : 0 < x) :
    gaussianQ x ≤ (√(2 * π) * x)⁻¹ * Real.exp (-x ^ 2 / 2) := by
  have h := (mul_gaussianQ_lt_gaussianPDFReal x).le
  rw [gaussianPDFReal_zero_one] at h
  have hdiv : gaussianQ x ≤ (√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) / x :=
    (le_div_iff₀' hx).mpr h
  refine hdiv.trans_eq ?_
  rw [neg_div, mul_inv, div_eq_mul_inv]
  ring

private lemma bivariateStdNormal_Ioi_le_of_pos_le {x y ρ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρδ : ρ ≤ δ) (hx : 0 < x) (hxy : x ≤ y) :
    (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) ≤
      bivariateTailConst δ / (x * y) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρδ hδ1
  have hρ_abs : |ρ| < 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hsqrt_ρ_le : √ρ ≤ √δ := Real.sqrt_le_sqrt hρδ
  have hsqrt_δ_lt : √δ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  by_cases hcase : x ≤ (ρ + √ρ) / 2 * y
  · -- Case 1: `x ≤ (ρ + √ρ) / 2 * y`, bound by the second marginal `Q(y)`.
    let q : ℝ := (1 + √δ) / 2
    have hq_pos : 0 < q := by dsimp [q]; linarith [Real.sqrt_nonneg δ]
    have hq_lt : q < 1 := by dsimp [q]; linarith
    have hc_pos : 0 < 1 - q ^ 2 := by nlinarith
    have hx_le : x ≤ √ρ * q * y := by
      have h1 : (ρ + √ρ) / 2 ≤ √ρ * q := by
        dsimp [q]
        have hsq : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ0.le
        nlinarith [Real.sqrt_nonneg ρ]
      exact hcase.trans (mul_le_mul_of_nonneg_right h1 hy.le)
    have hsq_le : x ^ 2 ≤ ρ * q ^ 2 * y ^ 2 := by
      have hsq : x ^ 2 ≤ (√ρ * q * y) ^ 2 := by nlinarith [hx.le]
      simpa [mul_pow, Real.sq_sqrt hρ0.le] using hsq
    have hdiff_ge : (1 - q ^ 2) * x ^ 2 ≤ ρ * y ^ 2 - x ^ 2 := by
      have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
      have hq2_le : q ^ 2 ≤ 1 := by nlinarith
      have h1 : (1 - q ^ 2) * x ^ 2 ≤ q ^ 2 * (ρ * y ^ 2 - x ^ 2) := by nlinarith
      have hnn : 0 ≤ ρ * y ^ 2 - x ^ 2 := by
        have hpos_lhs : 0 ≤ (1 - q ^ 2) * x ^ 2 := by positivity
        exact nonneg_of_mul_nonneg_right (hpos_lhs.trans h1) hq2_pos
      nlinarith
    let α : ℝ := (1 - q ^ 2) / (2 * (1 + δ))
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hexp_split : -y ^ 2 / 2 =
        -(x ^ 2 + y ^ 2) / (2 * (1 + ρ)) - (ρ * y ^ 2 - x ^ 2) / (2 * (1 + ρ)) := by
      have h1ρ : (1 + ρ) ≠ 0 := by linarith
      field_simp [h1ρ]
      ring
    have hα_le : α * x ^ 2 ≤ (ρ * y ^ 2 - x ^ 2) / (2 * (1 + ρ)) := by
      dsimp [α]
      have h1 : (1 - q ^ 2) * x ^ 2 / (2 * (1 + δ)) ≤ (1 - q ^ 2) * x ^ 2 / (2 * (1 + ρ)) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      have h2 : (1 - q ^ 2) * x ^ 2 / (2 * (1 + ρ)) ≤ (ρ * y ^ 2 - x ^ 2) / (2 * (1 + ρ)) :=
        div_le_div_of_nonneg_right hdiff_ge (by linarith)
      linarith [mul_div_right_comm (1 - q ^ 2) (x ^ 2) (2 * (1 + δ))]
    have hxe : x * Real.exp (-(α * x ^ 2)) ≤ √((1 + δ) / (1 - q ^ 2)) := by
      have hlin : 2 * α * x ^ 2 ≤ Real.exp (2 * α * x ^ 2) := by
        linarith [Real.add_one_le_exp (2 * α * x ^ 2)]
      have hsqe : (√(2 * α) * x) ^ 2 ≤ (Real.exp (α * x ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← exp_natCast_mul]
        simpa [mul_assoc] using hlin
      have hrt : √(2 * α) * x ≤ Real.exp (α * x ^ 2) :=
        le_of_sq_le_sq hsqe (Real.exp_nonneg _)
      have h2α : 2 * α = (1 - q ^ 2) / (1 + δ) := by
        dsimp [α]
        field_simp [(by linarith : (1 + δ) ≠ 0)]
      have hinv : (√(2 * α))⁻¹ = √((1 + δ) / (1 - q ^ 2)) := by
        rw [h2α, ← Real.sqrt_inv, inv_div]
      rw [← hinv, Real.exp_neg]
      have hrt_pos : 0 < √(2 * α) := Real.sqrt_pos.mpr (by positivity)
      calc x * (Real.exp (α * x ^ 2))⁻¹
          ≤ x * (√(2 * α) * x)⁻¹ := by
            gcongr
        _ = (√(2 * α))⁻¹ := by
            field_simp [hx.ne', hrt_pos.ne']
    have hmeas_le : (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) ≤ gaussianQ y := by
      rw [← bivariateStdNormal_snd_Ioi hρ_abs.le y]
      exact measureReal_mono (Set.prod_mono (Set.subset_univ _) le_rfl)
    have hQ := gaussianQ_le_inv_mul_exp hy
    have hC_le : (√(2 * π))⁻¹ * √((1 + δ) / (1 - q ^ 2)) ≤ bivariateTailConst δ := by
      rw [bivariateTailConst_def]
      exact le_max_left _ _
    calc (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y)
        ≤ (√(2 * π) * y)⁻¹ * Real.exp (-y ^ 2 / 2) := hmeas_le.trans hQ
      _ = (√(2 * π) * (x * y))⁻¹ * (x * Real.exp (-((ρ * y ^ 2 - x ^ 2) / (2 * (1 + ρ))))) *
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
          rw [hexp_split, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
          field_simp [hx.ne', hy.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne']
      _ ≤ (√(2 * π) * (x * y))⁻¹ * (x * Real.exp (-(α * x ^ 2))) *
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
          gcongr
      _ ≤ (√(2 * π) * (x * y))⁻¹ * √((1 + δ) / (1 - q ^ 2)) *
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
          gcongr
      _ = ((√(2 * π))⁻¹ * √((1 + δ) / (1 - q ^ 2))) / (x * y) *
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
          rw [mul_inv, div_eq_mul_inv]
          ring
      _ ≤ bivariateTailConst δ / (x * y) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
          gcongr
  · -- Case 2: `(ρ + √ρ) / 2 * y < x ≤ y`, bound density exponentially in `(s - x)` and `(t - y)`.
    push Not at hcase
    have hρsq : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ_abs
    have hsqrt_ρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ0
    have hx_sub : ((1 - √δ) / (1 + √δ)) * x ≤ x - ρ * y := by
      have hsum_pos : 0 < ρ + √ρ := by linarith
      have hy_lt : y < 2 / (ρ + √ρ) * x := by
        have hmul : y * ((ρ + √ρ) / 2) < x := by linarith
        have hdiv : y < x / ((ρ + √ρ) / 2) := (lt_div_iff₀ (by positivity)).mpr hmul
        calc y < x / ((ρ + √ρ) / 2) := hdiv
          _ = 2 / (ρ + √ρ) * x := by field_simp [hsum_pos.ne']
      have h1 : (1 - √ρ) / (1 + √ρ) * x ≤ x - ρ * y := by
        have hratio : 1 - ρ * (2 / (ρ + √ρ)) = (1 - √ρ) / (1 + √ρ) := by
          have hsq : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ0.le
          have h1p : 1 + √ρ ≠ 0 := by linarith
          field_simp [hsum_pos.ne', h1p]
          nlinarith [hsq]
        have hlt : ρ * y < ρ * (2 / (ρ + √ρ) * x) := mul_lt_mul_of_pos_left hy_lt hρ0
        have hle' : (1 - ρ * (2 / (ρ + √ρ))) * x ≤ x - ρ * y := by linarith
        simpa [hratio] using hle'
      have hmono : (1 - √δ) / (1 + √δ) ≤ (1 - √ρ) / (1 + √ρ) := by
        rw [div_le_div_iff₀ (by linarith [Real.sqrt_nonneg δ]) (by linarith)]
        nlinarith
      exact (mul_le_mul_of_nonneg_right hmono hx.le).trans h1
    have hy_sub : (1 - δ) * y ≤ y - ρ * x := by nlinarith
    let a : ℝ := (x - ρ * y) / (1 - ρ ^ 2)
    let b : ℝ := (y - ρ * x) / (1 - ρ ^ 2)
    have ha_lb : 0 < ((1 - √δ) / (1 + √δ)) * x := by
      have : 0 < 1 - √δ := by linarith
      positivity
    have ha_pos : 0 < a := div_pos (lt_of_lt_of_le ha_lb hx_sub) hρsq
    have hb_lb : 0 < (1 - δ) * y := by
      have : 0 < 1 - δ := by linarith
      positivity
    have hb_pos : 0 < b := div_pos (lt_of_lt_of_le hb_lb hy_sub) hρsq
    have hpdf_bound : ∀ s ∈ Ioi x, ∀ t ∈ Ioi y,
        bivariateStdGaussianPDF s t ρ ≤
          bivariateStdGaussianPDF x y ρ * Real.exp (-a * (s - x)) * Real.exp (-b * (t - y)) := by
      intro s hs t ht
      have hu : 0 ≤ s - x := sub_nonneg.mpr (le_of_lt hs)
      have hv : 0 ≤ t - y := sub_nonneg.mpr (le_of_lt ht)
      simp_rw [bivariateStdGaussianPDF_of_abs_lt_one hρ_abs]
      have hrhs : (2 * π * √(1 - ρ ^ 2))⁻¹ *
            Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) *
            Real.exp (-a * (s - x)) * Real.exp (-b * (t - y)) =
          (2 * π * √(1 - ρ ^ 2))⁻¹ *
            Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) +
              (-a * (s - x)) + (-b * (t - y))) := by
        rw [Real.exp_add, Real.exp_add]; ring
      rw [hrhs]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hquad : (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) +
          a * (s - x) + b * (t - y) ≤ (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2)) := by
        have hrem : 0 ≤ (s - x) ^ 2 - 2 * ρ * (s - x) * (t - y) + (t - y) ^ 2 := by
          have : (s - x) ^ 2 - 2 * ρ * (s - x) * (t - y) + (t - y) ^ 2 =
              (1 - ρ) * ((s - x) ^ 2 + (t - y) ^ 2) + ρ * ((s - x) - (t - y)) ^ 2 := by ring
          rw [this]
          have : 0 ≤ 1 - ρ := by linarith
          positivity
        have hdiff : (s ^ 2 - 2 * ρ * s * t + t ^ 2) / (2 * (1 - ρ ^ 2)) -
            ((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) +
              a * (s - x) + b * (t - y)) =
            ((s - x) ^ 2 - 2 * ρ * (s - x) * (t - y) + (t - y) ^ 2) / (2 * (1 - ρ ^ 2)) := by
          dsimp [a, b]
          field_simp [hρsq.ne']
          ring
        have hpos : 0 ≤ ((s - x) ^ 2 - 2 * ρ * (s - x) * (t - y) + (t - y) ^ 2) /
            (2 * (1 - ρ ^ 2)) := div_nonneg hrem (by linarith)
        linarith
      linarith [neg_div (2 * (1 - ρ ^ 2)) (s ^ 2 - 2 * ρ * s * t + t ^ 2),
        neg_div (2 * (1 - ρ ^ 2)) (x ^ 2 - 2 * ρ * x * y + y ^ 2)]
    have hexp_int : ∀ (c x₀ : ℝ), 0 < c →
        IntegrableOn (fun s : ℝ ↦ Real.exp (-c * (s - x₀))) (Ioi x₀) volume ∧
        ∫ s in Ioi x₀, Real.exp (-c * (s - x₀)) = c⁻¹ := by
      intro c x₀ hc
      have hshift : (fun s : ℝ ↦ Real.exp (-c * (s - x₀))) =
          fun s ↦ Real.exp (c * x₀) * Real.exp (-c * s) := by
        ext s; rw [← Real.exp_add]; congr 1; ring
      have hint0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-c * s)) (Ioi x₀) volume :=
        integrableOn_exp_mul_Ioi (by linarith : -c < 0) x₀
      have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-c * (s - x₀))) (Ioi x₀) volume := by
        rw [hshift]; exact hint0.const_mul _
      refine ⟨hint, ?_⟩
      rw [hshift, integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0) x₀,
        ← mul_div_assoc, mul_neg, neg_div_neg_eq, ← Real.exp_add]
      have : c * x₀ + -c * x₀ = 0 := by ring
      rw [this, Real.exp_zero, one_div]
    obtain ⟨ha_int, ha_val⟩ := hexp_int a x ha_pos
    obtain ⟨hb_int, hb_val⟩ := hexp_int b y hb_pos
    have hmeas_eq : (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) =
        ∫ s in Ioi x, ∫ t in Ioi y, bivariateStdGaussianPDF s t ρ := by
      have hset : MeasurableSet (Ioi x ×ˢ Ioi y) := measurableSet_Ioi.prod measurableSet_Ioi
      rw [bivariateStdGaussian_eq_withDensity hρ_abs, Measure.real,
        withDensity_apply _ hset]
      have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDF p.1 p.2 ρ)
          (Ioi x ×ˢ Ioi y) volume := (integrable_bivariateStdGaussianPDF ρ).integrableOn
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_of_all _ fun p ↦ bivariateStdGaussianPDF_nonneg p.1 p.2 ρ),
        ENNReal.toReal_ofReal (setIntegral_nonneg hset fun p _ ↦
          bivariateStdGaussianPDF_nonneg p.1 p.2 ρ)]
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDF p.1 p.2 ρ)
        (by rw [← Measure.volume_eq_prod]; exact hint_on)
    have hint_prod : ∫ s in Ioi x, ∫ t in Ioi y, bivariateStdGaussianPDF s t ρ ≤
        bivariateStdGaussianPDF x y ρ * (a⁻¹ * b⁻¹) := by
      have hint_s : ∀ s ∈ Ioi x,
          IntegrableOn (fun t ↦ bivariateStdGaussianPDF s t ρ) (Ioi y) volume := by
        intro s hs
        refine ((hb_int.const_mul (bivariateStdGaussianPDF x y ρ * Real.exp (-a * (s - x)))).mono'
          ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_))
        · exact ((measurable_bivariateStdGaussianPDF ρ).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (bivariateStdGaussianPDF_nonneg s t ρ)]
          exact (hpdf_bound s hs t ht).trans_eq (by ring)
      have hinner : ∀ s ∈ Ioi x, ∫ t in Ioi y, bivariateStdGaussianPDF s t ρ ≤
          bivariateStdGaussianPDF x y ρ * Real.exp (-a * (s - x)) * b⁻¹ := by
        intro s hs
        have hle := setIntegral_mono_on (hint_s s hs)
          (hb_int.const_mul (bivariateStdGaussianPDF x y ρ * Real.exp (-a * (s - x))))
          measurableSet_Ioi fun t ht ↦ hpdf_bound s hs t ht
        rw [integral_const_mul, hb_val] at hle
        exact hle
      have houter_int : IntegrableOn (fun s ↦ ∫ t in Ioi y, bivariateStdGaussianPDF s t ρ)
          (Ioi x) volume := by
        have hint_on : Integrable (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDF p.1 p.2 ρ)
            ((volume.restrict (Ioi x)).prod (volume.restrict (Ioi y))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact (integrable_bivariateStdGaussianPDF ρ).integrableOn
        exact hint_on.integral_prod_left
      have hbound_outer : IntegrableOn
          (fun s ↦ bivariateStdGaussianPDF x y ρ * Real.exp (-a * (s - x)) * b⁻¹)
          (Ioi x) volume :=
        (ha_int.const_mul (bivariateStdGaussianPDF x y ρ)).mul_const b⁻¹
      calc ∫ s in Ioi x, ∫ t in Ioi y, bivariateStdGaussianPDF s t ρ
          ≤ ∫ s in Ioi x, bivariateStdGaussianPDF x y ρ * Real.exp (-a * (s - x)) * b⁻¹ :=
            setIntegral_mono_on houter_int hbound_outer measurableSet_Ioi hinner
        _ = bivariateStdGaussianPDF x y ρ * (a⁻¹ * b⁻¹) := by
            rw [integral_mul_const, integral_const_mul, ha_val]
            ring
    have ha_inv : a⁻¹ ≤ (1 - ρ ^ 2) * ((1 + √δ) / (1 - √δ)) * x⁻¹ := by
      dsimp [a]
      rw [inv_div]
      have hinv : (x - ρ * y)⁻¹ ≤ (((1 - √δ) / (1 + √δ)) * x)⁻¹ :=
        inv_anti₀ ha_lb hx_sub
      calc (1 - ρ ^ 2) / (x - ρ * y)
          = (1 - ρ ^ 2) * (x - ρ * y)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (1 - ρ ^ 2) * (((1 - √δ) / (1 + √δ)) * x)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv hρsq.le
        _ = (1 - ρ ^ 2) * ((1 + √δ) / (1 - √δ)) * x⁻¹ := by
            rw [mul_inv, inv_div]; ring
    have hb_inv : b⁻¹ ≤ (1 - ρ ^ 2) * (1 - δ)⁻¹ * y⁻¹ := by
      dsimp [b]
      rw [inv_div]
      have hinv : (y - ρ * x)⁻¹ ≤ ((1 - δ) * y)⁻¹ := inv_anti₀ hb_lb hy_sub
      calc (1 - ρ ^ 2) / (y - ρ * x)
          = (1 - ρ ^ 2) * (y - ρ * x)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (1 - ρ ^ 2) * ((1 - δ) * y)⁻¹ := mul_le_mul_of_nonneg_left hinv hρsq.le
        _ = (1 - ρ ^ 2) * (1 - δ)⁻¹ * y⁻¹ := by rw [mul_inv]; ring
    have hpdf_xy : bivariateStdGaussianPDF x y ρ ≤
        (2 * π * √(1 - ρ ^ 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
      rw [bivariateStdGaussianPDF_of_abs_lt_one hρ_abs]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hq := quadForm_ge_sum_sq_div x y hρ0.le hρ1
      linarith [neg_div (2 * (1 - ρ ^ 2)) (x ^ 2 - 2 * ρ * x * y + y ^ 2),
        neg_div (2 * (1 + ρ)) (x ^ 2 + y ^ 2)]
    have hρ_factor : (1 - ρ ^ 2) ^ 2 / √(1 - ρ ^ 2) ≤ 1 := by
      have h1 : (1 - ρ ^ 2) ^ 2 / √(1 - ρ ^ 2) = (1 - ρ ^ 2) * √(1 - ρ ^ 2) := by
        have hsq := Real.sq_sqrt hρsq.le
        field_simp [(Real.sqrt_pos.mpr hρsq).ne']
        exact hsq.symm
      rw [h1]
      have hle1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
      have hrt1 : √(1 - ρ ^ 2) ≤ 1 := (Real.sqrt_le_sqrt hle1).trans_eq Real.sqrt_one
      nlinarith [Real.sqrt_nonneg (1 - ρ ^ 2)]
    have hC2_le : (2 * π)⁻¹ * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹ ≤ bivariateTailConst δ := by
      rw [bivariateTailConst_def]
      exact le_max_right _ _
    have h1 : a⁻¹ * b⁻¹ ≤ (1 - ρ ^ 2) ^ 2 * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹ * (x * y)⁻¹ := by
      have h1md : 0 < 1 - √δ := by linarith
      have h1d : 0 < 1 - δ := by linarith
      calc a⁻¹ * b⁻¹
          ≤ ((1 - ρ ^ 2) * ((1 + √δ) / (1 - √δ)) * x⁻¹) *
              ((1 - ρ ^ 2) * (1 - δ)⁻¹ * y⁻¹) :=
            mul_le_mul ha_inv hb_inv (inv_nonneg.mpr hb_pos.le) (by positivity)
        _ = (1 - ρ ^ 2) ^ 2 * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹ * (x * y)⁻¹ := by
            rw [mul_inv]; ring
    calc (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y)
        ≤ bivariateStdGaussianPDF x y ρ * (a⁻¹ * b⁻¹) := by
          rw [hmeas_eq]; exact hint_prod
      _ ≤ ((2 * π * √(1 - ρ ^ 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ)))) *
            ((1 - ρ ^ 2) ^ 2 * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹ * (x * y)⁻¹) := by
          exact mul_le_mul hpdf_xy h1 (by positivity) (by positivity)
      _ = ((1 - ρ ^ 2) ^ 2 / √(1 - ρ ^ 2)) *
            (((2 * π)⁻¹ * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹) / (x * y) *
              Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ)))) := by
          field_simp [hx.ne', hy.ne', (Real.sqrt_pos.mpr hρsq).ne',
            (by positivity : (2 * π : ℝ) ≠ 0)]
      _ ≤ 1 * (((2 * π)⁻¹ * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹) / (x * y) *
            Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ)))) := by
          refine mul_le_mul_of_nonneg_right hρ_factor ?_
          have : 0 < 1 - √δ := by linarith
          have : 0 < 1 - δ := by linarith
          positivity
      _ ≤ bivariateTailConst δ / (x * y) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + ρ))) := by
          rw [one_mul]
          gcongr

/-- **Uniform bivariate Gaussian upper-tail bound**: for `0 ≤ δ < 1`, `|ρ| ≤ δ`, and any
`x > 0, y > 0`,
`P(X > x, Y > y) ≤ bivariateTailConst δ / (x * y) * exp (-(x ^ 2 + y ^ 2) / (2 * (1 + |ρ|)))`. -/
theorem bivariateStdNormal_Ioi_le_of_le (x y : ℝ) {ρ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hρ : |ρ| ≤ δ) (hx : 0 < x) (hy : 0 < y) :
    (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) ≤
      bivariateTailConst δ / (x * y) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + |ρ|))) := by
  have hρ_lt : |ρ| < 1 := lt_of_le_of_lt hρ hδ1
  by_cases hρ0 : ρ ≤ 0
  · -- Nonpositive correlation: `P(X > x, Y > y) ≤ Q(x) Q(y)`.
    have hdiff := bivariateStdNormal_Ioi_sub_mul_eq_integral x y hρ_lt
    have hint_nonpos : ∫ t in (0 : ℝ)..ρ, bivariateStdGaussianPDF x y t ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      have hnonneg : 0 ≤ ∫ t in ρ..(0 : ℝ), bivariateStdGaussianPDF x y t :=
        intervalIntegral.integral_nonneg hρ0 fun t _ ↦ bivariateStdGaussianPDF_nonneg x y t
      linarith
    have hleQ : (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) ≤ gaussianQ x * gaussianQ y := by
      linarith
    have hQx := gaussianQ_le_inv_mul_exp hx
    have hQy := gaussianQ_le_inv_mul_exp hy
    have hsqrt_lt : √δ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    have hC0_le : (2 * π)⁻¹ ≤ bivariateTailConst δ := by
      rw [bivariateTailConst_def]
      refine le_trans ?_ (le_max_right _ _)
      have h1 : 1 ≤ (1 + √δ) / (1 - √δ) := by
        rw [one_le_div (by linarith)]
        linarith [Real.sqrt_nonneg δ]
      have h2 : 1 ≤ (1 - δ)⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
      have h12 : 1 ≤ ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹ := one_le_mul_of_one_le_of_one_le h1 h2
      calc (2 * π)⁻¹ = (2 * π)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (2 * π)⁻¹ * (((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = (2 * π)⁻¹ * ((1 + √δ) / (1 - √δ)) * (1 - δ)⁻¹ := by ring
    have hexp_le : Real.exp (-(x ^ 2 + y ^ 2) / 2) ≤
        Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + |ρ|))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (x ^ 2 + y ^ 2) / (2 * (1 + |ρ|)) ≤ (x ^ 2 + y ^ 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) two_pos (by linarith [abs_nonneg ρ])
      linarith [neg_div 2 (x ^ 2 + y ^ 2), neg_div (2 * (1 + |ρ|)) (x ^ 2 + y ^ 2)]
    have hC_pos : 0 ≤ bivariateTailConst δ := (bivariateTailConst_pos hδ0 hδ1).le
    calc (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y)
        ≤ ((√(2 * π) * x)⁻¹ * Real.exp (-x ^ 2 / 2)) *
            ((√(2 * π) * y)⁻¹ * Real.exp (-y ^ 2 / 2)) :=
          hleQ.trans (mul_le_mul hQx hQy (gaussianQ_nonneg y) (by positivity))
      _ = (2 * π)⁻¹ / (x * y) * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
          have hpi : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
          have hexp_mul : Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) =
              Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (√(2 * π) * x)⁻¹ * Real.exp (-x ^ 2 / 2) *
                ((√(2 * π) * y)⁻¹ * Real.exp (-y ^ 2 / 2))
              = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * (x * y)⁻¹ *
                  (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by
                rw [mul_inv, mul_inv, mul_inv]; ring
            _ = (2 * π)⁻¹ / (x * y) * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
                rw [hpi, hexp_mul]
                ring
      _ ≤ bivariateTailConst δ / (x * y) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + |ρ|))) :=
          mul_le_mul (div_le_div_of_nonneg_right hC0_le (by positivity)) hexp_le
            (Real.exp_nonneg _) (by positivity)
  · -- Positive correlation: reduce to `x ≤ y` by coordinate symmetry.
    push Not at hρ0
    have hρδ : ρ ≤ δ := by rwa [abs_of_pos hρ0] at hρ
    rw [abs_of_pos hρ0]
    rcases le_total x y with hxy | hyx
    · exact bivariateStdNormal_Ioi_le_of_pos_le hδ0 hδ1 hρ0 hρδ hx hxy
    · have hswap : (bivariateStdNormal ρ).real (Ioi x ×ˢ Ioi y) =
          (bivariateStdNormal ρ).real (Ioi y ×ˢ Ioi x) := by
        conv_lhs => rw [← bivariateStdGaussian_map_swap ρ]
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply measurable_swap (measurableSet_Ioi.prod measurableSet_Ioi)]
        congr 2
        ext p
        simp [and_comm]
      rw [hswap]
      simpa [mul_comm, add_comm] using
        bivariateStdNormal_Ioi_le_of_pos_le hδ0 hδ1 hρ0 hρδ hy hyx

end BivariatePlackett

/-! ### 2. Multivariate Stein's Identity and Smooth Gaussian Interpolation -/

section SmoothGaussianInterpolation

private lemma continuous_finsetSum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

/-- First-order coordinate partial derivative of `F : (ι → ℝ) → ℝ` along coordinate `i`. -/
def partial₁ {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ F (Function.update x i t)) (x i)

/-- Definitional unfolding of `partial₁`. -/
@[simp]
theorem partial₁_def {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) :
    partial₁ F i x = deriv (fun t : ℝ ↦ F (Function.update x i t)) (x i) := by rfl

/-- Second-order coordinate partial derivative of `F : (ι → ℝ) → ℝ` along coordinates `i` and
`j`. -/
def partial₂ {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (i j : ι) (x : ι → ℝ) : ℝ :=
  partial₁ (partial₁ F j) i x

/-- Definitional unfolding of `partial₂`. -/
@[simp]
theorem partial₂_def {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) (i j : ι) (x : ι → ℝ) :
    partial₂ F i j x = partial₁ (partial₁ F j) i x := by rfl

private lemma hasFDerivAt_pi_of_coords {ι : Type*} {z : ℝ → ι → ℝ} {z' : ι → ℝ}
    {t : ℝ} (hz : ∀ k : ι, HasDerivAt (fun s ↦ z s k) (z' k) t) :
    HasFDerivAt z (ContinuousLinearMap.toSpanSingleton ℝ z') t := by
  have hpi : HasFDerivAt z
      (ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ (z' k)) t :=
    hasFDerivAt_pi.mpr fun k ↦ (hz k).hasFDerivAt
  convert hpi using 1
  ext k
  simp

private lemma hasFDerivAt_update {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι)
    (t : ℝ) : HasFDerivAt (fun s : ℝ ↦ Function.update x i s)
      (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ))) t := by
  refine hasFDerivAt_pi_of_coords fun k ↦ ?_
  by_cases hki : k = i
  · subst hki
    simp only [Function.update_self, Pi.single_eq_same]
    exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasDerivAt
  · simpa [Function.update_of_ne hki, Pi.single_eq_of_ne hki] using hasDerivAt_const t (x k)

private lemma partial₁_eq_fderiv_single {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : DifferentiableAt ℝ F x) (i : ι) :
    partial₁ F i x = fderiv ℝ F x (Pi.single i 1) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [partial₁_def]
  have hFx : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hF.hasFDerivAt
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) (x i) := by
    simpa using (hasFDerivAt_update x i (x i)).hasDerivAt
  exact (hFx.comp_hasDerivAt (x i) hupd).deriv

private lemma contDiff_partial₁ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {n : ℕ} (hF : ContDiff ℝ (n + 1 : ℕ) F) (i : ι) :
    ContDiff ℝ n (partial₁ F i) := by
  have hdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have heq : partial₁ F i = fun x ↦ fderiv ℝ F x (Pi.single i 1) :=
    funext fun x ↦ partial₁_eq_fderiv_single (hdiff x) i
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
    (hF.fderiv_right (m := (n : ℕ∞)) (by norm_cast))

private lemma continuous_partial₁_of_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (i : ι) : Continuous (partial₁ F i) :=
  (contDiff_partial₁ (n := 0) (by simpa using hF) i).continuous

private lemma contDiff_one_partial₁_of_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (i : ι) : ContDiff ℝ 1 (partial₁ F i) :=
  contDiff_partial₁ (n := 1) (by simpa using hF) i

private lemma continuous_partial₂_of_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (i j : ι) : Continuous (partial₂ F i j) := by
  have heq : partial₂ F i j = partial₁ (partial₁ F j) i := funext fun _ ↦ partial₂_def F i j _
  rw [heq]
  exact continuous_partial₁_of_one (contDiff_one_partial₁_of_two hF j) i

private lemma hasDerivAt_comp_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {z : ℝ → ι → ℝ} {z' : ι → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (z t))
    (hz : ∀ k : ι, HasDerivAt (fun s ↦ z s k) (z' k) t) :
    HasDerivAt (fun s ↦ F (z s)) (∑ k : ι, partial₁ F k (z t) * z' k) t := by
  have hcomp : HasDerivAt (fun s ↦ F (z s)) (fderiv ℝ F (z t) z') t := by
    simpa [Function.comp_def] using (hF.hasFDerivAt.comp t (hasFDerivAt_pi_of_coords hz)).hasDerivAt
  refine hcomp.congr_deriv ?_
  have hz'_sum : z' = ∑ k : ι, z' k • Pi.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz'_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, partial₁_eq_fderiv_single hF k, mul_comm]

private lemma integrable_abs_eval_pi_stdGaussian {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ |y i|) (multivariateGaussian 0 S) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmap : multivariateGaussian 0 S =
      μ.map (fun g : ι → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 g)) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, integrable_map_measure
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι ↦ |y i|).aestronglyMeasurable
    (by fun_prop)]
  have hbound : Integrable (fun g : ι → ℝ ↦ ∑ m : ι, |CFC.sqrt S i m| * |g m|) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦
      (integrable_abs_eval_pi_stdGaussian m).const_mul |CFC.sqrt S i m|
  refine hbound.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_abs, ← ContinuousLinearMap.coe_coe,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma integral_eval_mul_eq_integral_deriv_pi_stdGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) {f g : (ι → ℝ) → ℝ} {M B : ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bdd : ∀ x, |f x| ≤ M) (hg_bdd : ∀ x, |g x| ≤ B)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ f (Function.update x a s))
      (g (Function.update x a t)) t) :
    ∫ x, x a * f x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, g x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  have hmp : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) a
  have hLHS : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * f (Function.update q.1 a q.2)) (μ.prod γ) :=
    (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_snd (μ := μ)).const_mul M).mono'
      (continuous_snd.mul (hf_cont.comp
        (continuous_fst.update a continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))
  have hRHS : Integrable (fun q : (ι → ℝ) × ℝ ↦ g (Function.update q.1 a q.2)) (μ.prod γ) :=
    (integrable_const B).mono'
      (hg_cont.comp (continuous_fst.update a continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  have hxf_cont : Continuous (fun x : ι → ℝ ↦ x a * f x) := (continuous_apply a).mul hf_cont
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hxf_cont.aestronglyMeasurable,
    integral_map hmp.measurable.aemeasurable hg_cont.aestronglyMeasurable]
  simp only [Function.update_self]
  rw [integral_prod _ hLHS, integral_prod _ hRHS]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hder_eq : deriv (fun s : ℝ ↦ f (Function.update x a s)) =
      fun t ↦ g (Function.update x a t) := funext fun t ↦ (hderiv x t).deriv
  have hslice_xf : Integrable (fun t : ℝ ↦ t * f (Function.update x a t)) γ :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M).mono'
      (continuous_id.mul (hf_cont.comp
        (continuous_const.update a continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))
  have hslice_g : Integrable (deriv (fun s : ℝ ↦ f (Function.update x a s))) γ := by
    rw [hder_eq]
    exact (integrable_const B).mono'
      (hg_cont.comp (continuous_const.update a continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ f (Function.update x a s)) (fun t ↦ (hderiv x t).differentiableAt)
    hslice_xf hslice_g, hder_eq]

/-- **Multivariate Stein's identity**: for any positive semidefinite (possibly singular) covariance
matrix `S : Matrix ι ι ℝ` and any `C¹` function `G : (ι → ℝ) → ℝ` with bounded value and bounded
first partial derivatives,
`∫ y, y i * G y ∂(multivariateGaussian 0 S) = ∑ j, S i j * ∫ y, partial₁ G j y ∂(...)`. -/
theorem integral_mul_eq_sum_integral_partial₁_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_bdd : ∃ M₀, ∀ x, |G x| ≤ M₀)
    (hG₁_bdd : ∃ M₁, ∀ j x, |partial₁ G j x| ≤ M₁)
    (i : ι) :
    ∫ y, y i * G (fun k ↦ y k) ∂(multivariateGaussian 0 S) =
      ∑ j : ι, S i j * ∫ y, partial₁ G j (fun k ↦ y k) ∂(multivariateGaussian 0 S) := by
  obtain ⟨M₀, hM₀⟩ := hG_bdd
  obtain ⟨M₁, hM₁⟩ := hG₁_bdd
  let A : Matrix ι ι ℝ := CFC.sqrt S
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let φ : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 g)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_apply (g : ι → ℝ) (k : ι) : φ g k = ∑ m : ι, A k m * g m := by
    change (Matrix.toEuclideanLin A (WithLp.toLp 2 g)) k = ∑ m : ι, A k m * g m
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hmap : multivariateGaussian 0 S = μ.map φ := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hG_cont : Continuous (fun y : EuclideanSpace ℝ ι ↦ G (fun k ↦ y k)) :=
    hG.continuous.comp (continuous_pi fun k ↦ PiLp.continuous_apply 2 _ k)
  have hG₁_cont (j : ι) : Continuous (fun y : EuclideanSpace ℝ ι ↦ partial₁ G j (fun k ↦ y k)) :=
    (continuous_partial₁_of_one hG j).comp (continuous_pi fun k ↦ PiLp.continuous_apply 2 _ k)
  have hLHS_map : ∫ y, y i * G (fun k ↦ y k) ∂(multivariateGaussian 0 S) =
      ∫ g, (∑ m : ι, A i m * g m) * G (fun k ↦ φ g k) ∂μ := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦ y i * G (fun k ↦ y k)) :=
      (PiLp.continuous_apply 2 _ i).mul hG_cont
    rw [hmap, integral_map hφ_cont.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    rw [hφ_apply]
  have hRHS_map (j : ι) : ∫ y, partial₁ G j (fun k ↦ y k) ∂(multivariateGaussian 0 S) =
      ∫ g, partial₁ G j (fun k ↦ φ g k) ∂μ := by
    rw [hmap, integral_map hφ_cont.aemeasurable (hG₁_cont j).aestronglyMeasurable]
  have hterm_int (m : ι) : Integrable (fun g : ι → ℝ ↦ A i m * (g m * G (fun k ↦ φ g k))) μ := by
    have h1 : Integrable (fun g : ι → ℝ ↦ g m * G (fun k ↦ φ g k)) μ :=
      ((integrable_abs_eval_pi_stdGaussian m).const_mul M₀).mono'
        ((continuous_apply m).mul (hG_cont.comp hφ_cont)).aestronglyMeasurable
        (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M₀]
          exact mul_le_mul_of_nonneg_left (hM₀ _) (abs_nonneg _))
    exact h1.const_mul (A i m)
  have hIBP (m : ι) : ∫ g, g m * G (fun k ↦ φ g k) ∂μ =
      ∑ j : ι, A j m * ∫ g, partial₁ G j (fun k ↦ φ g k) ∂μ := by
    have hder : ∀ g t, HasDerivAt (fun s ↦ G (fun k ↦ φ (Function.update g m s) k))
        (∑ j : ι, partial₁ G j (fun k ↦ φ (Function.update g m t) k) * A j m) t := by
      intro g t
      refine hasDerivAt_comp_pi (hG.differentiable one_ne_zero _) fun k ↦ ?_
      have hdecomp (s : ℝ) : φ (Function.update g m s) k =
          A k m * s + ∑ m' ∈ Finset.univ.erase m, A k m' * g m' := by
        rw [hφ_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun m' hm' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')])
      simp_rw [hdecomp]
      simpa using ((hasDerivAt_id t).const_mul (A k m)).add_const
        (∑ m' ∈ Finset.univ.erase m, A k m' * g m')
    have hstep : ∫ g, g m * G (fun k ↦ φ g k) ∂μ =
        ∫ g, (∑ j : ι, partial₁ G j (fun k ↦ φ g k) * A j m) ∂μ :=
      integral_eval_mul_eq_integral_deriv_pi_stdGaussian m
        (f := fun g ↦ G (fun k ↦ φ g k))
        (g := fun g ↦ ∑ j : ι, partial₁ G j (fun k ↦ φ g k) * A j m)
        (M := M₀) (B := ∑ j : ι, M₁ * |A j m|)
        (hG_cont.comp hφ_cont)
        (continuous_finsetSum_univ fun j ↦ ((hG₁_cont j).comp hφ_cont).mul continuous_const)
        (fun g ↦ hM₀ _)
        (fun g ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM₁ j _) (abs_nonneg _))
        hder
    have hterm_j (j : ι) :
        Integrable (fun g : ι → ℝ ↦ partial₁ G j (fun k ↦ φ g k) * A j m) μ :=
      ((integrable_const M₁).mono' ((hG₁_cont j).comp hφ_cont).aestronglyMeasurable
        (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact hM₁ j _)).mul_const (A j m)
    rw [hstep, integral_finsetSum Finset.univ fun j _ ↦ hterm_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, mul_comm]
  have hAA : ∀ j : ι, ∑ m : ι, A i m * A j m = S i j := fun j ↦ by
    simpa [A, Matrix.mul_apply, Matrix.transpose_apply] using
      congr_fun (congr_fun hS.sqrt_mul_transpose_sqrt i) j
  rw [hLHS_map]
  simp_rw [hRHS_map, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun m _ ↦ hterm_int m]
  calc ∑ m : ι, ∫ g, A i m * (g m * G (fun k ↦ φ g k)) ∂μ
      = ∑ m : ι, A i m * (∑ j : ι, A j m * ∫ g, partial₁ G j (fun k ↦ φ g k) ∂μ) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul, hIBP m]
    _ = ∑ m : ι, ∑ j : ι, (A i m * A j m) * ∫ g, partial₁ G j (fun k ↦ φ g k) ∂μ :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : ι, ∑ m : ι, (A i m * A j m) * ∫ g, partial₁ G j (fun k ↦ φ g k) ∂μ := Finset.sum_comm
    _ = ∑ j : ι, S i j * ∫ g, partial₁ G j (fun k ↦ φ g k) ∂μ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hAA j]

private lemma partial₁_comp_affine {ι : Type*} [Finite ι] [DecidableEq ι]
    {G : (ι → ℝ) → ℝ} (hG : Differentiable ℝ G) (a : ℝ) (c : ι → ℝ) (j : ι) (u : ι → ℝ) :
    partial₁ (fun w ↦ G (fun k ↦ a * w k + c k)) j u =
      a * partial₁ G j (fun k ↦ a * u k + c k) := by
  have : Fintype ι := Fintype.ofFinite ι
  let v : ι → ℝ := fun k ↦ a * u k + c k
  have heq : (fun s : ℝ ↦ G (fun k ↦ a * Function.update u j s k + c k)) =
      fun s : ℝ ↦ G (Function.update v j (a * s + c j)) := by
    ext s; congr 1; ext k; by_cases hkj : k = j <;> simp [v, hkj]
  have houter : HasDerivAt (fun r : ℝ ↦ G (Function.update v j r)) (partial₁ G j v)
      (a * u j + c j) := by
    have hG' : HasFDerivAt G (fderiv ℝ G v) (Function.update v j (a * u j + c j)) := by
      simpa [v, Function.update_eq_self] using (hG v).hasFDerivAt
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update v j s) (Pi.single j (1 : ℝ))
        (a * u j + c j) := by
      simpa using (hasFDerivAt_update v j (a * u j + c j)).hasDerivAt
    rw [partial₁_eq_fderiv_single (hG v) j]
    exact hG'.comp_hasDerivAt (a * u j + c j) hupd
  have hinner : HasDerivAt (fun s : ℝ ↦ a * s + c j) a (u j) := by
    simpa using ((hasDerivAt_id (u j)).const_mul a).add_const (c j)
  rw [partial₁_def, heq]
  have hcomp : HasDerivAt (fun s : ℝ ↦ G (Function.update v j (a * s + c j)))
      (partial₁ G j v * a) (u j) := by
    simpa [Function.comp_def] using houter.comp (u j) hinner
  simpa [mul_comm] using hcomp.deriv

private lemma integral_mul_partial₁_comp_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {M₁ M₂ : ℝ} (hM₁ : ∀ i x, |partial₁ F i x| ≤ M₁) (hM₂ : ∀ i j x, |partial₂ F i j x| ≤ M₂)
    {a : ℝ} (ha : 0 ≤ a) (c : ι → ℝ) (i : ι) :
    ∫ y, y i * partial₁ F i (fun k ↦ a * y k + c k) ∂(multivariateGaussian 0 S) =
      a * ∑ j : ι, S i j * ∫ y, partial₂ F j i (fun k ↦ a * y k + c k)
        ∂(multivariateGaussian 0 S) := by
  let G : (ι → ℝ) → ℝ := fun u ↦ partial₁ F i (fun k ↦ a * u k + c k)
  have haff : ContDiff ℝ 1 (fun u : ι → ℝ ↦ fun k ↦ a * u k + c k) :=
    contDiff_pi.mpr fun k ↦
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) k)).add contDiff_const
  have hG_cd : ContDiff ℝ 1 G := (contDiff_one_partial₁_of_two hF i).comp haff
  have hG_p1 (j : ι) (u : ι → ℝ) :
      partial₁ G j u = a * partial₂ F j i (fun k ↦ a * u k + c k) := by
    simpa [G, partial₂_def] using
      partial₁_comp_affine ((contDiff_one_partial₁_of_two hF i).differentiable one_ne_zero)
        a c j u
  have hst := integral_mul_eq_sum_integral_partial₁_multivariateGaussian hS hG_cd
    ⟨M₁, fun u ↦ hM₁ i _⟩
    ⟨a * M₂, fun j u ↦ by
      rw [hG_p1, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (hM₂ j i _) ha⟩ i
  simp_rw [hG_p1, integral_const_mul] at hst
  rw [Finset.mul_sum]
  exact hst.trans (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- **Differential smooth Gaussian interpolation**: for two positive semidefinite covariance
matrices `S₁, S₀ : Matrix ι ι ℝ` and any `C²` function `F : (ι → ℝ) → ℝ` with bounded value,
gradient, and Hessian, the interpolating expectation
`h ↦ E[F(√h Y + √(1 - h) Z)]` (with independent `Y ~ N(0, S₁)` and `Z ~ N(0, S₀)`) is
differentiable at every `h ∈ (0, 1)` with derivative
`(1 / 2) * ∑ i, ∑ j, (S₁ i j - S₀ i j) * E[partial₂ F i j (√h Y + √(1 - h) Z)]`. -/
theorem gaussian_interpolation_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₀ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_bdd : ∃ M₀, ∀ x, |F x| ≤ M₀)
    (hF₁_bdd : ∃ M₁, ∀ i x, |partial₁ F i x| ≤ M₁)
    (hF₂_bdd : ∃ M₂, ∀ i j x, |partial₂ F i j x| ≤ M₂)
    {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        F (fun i ↦ √t * p.1 i + √(1 - t) * p.2 i)
        ∂((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀)))
      ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (S₁ i j - S₀ i j) *
        ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          partial₂ F i j (fun k ↦ √h * p.1 k + √(1 - h) * p.2 k)
          ∂((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀))) h := by
  obtain ⟨M₀, hM₀⟩ := hF_bdd
  obtain ⟨M₁, hM₁⟩ := hF₁_bdd
  obtain ⟨M₂, hM₂⟩ := hF₂_bdd
  let M₀' : ℝ := max M₀ 0
  let M₁' : ℝ := max M₁ 0
  let M₂' : ℝ := max M₂ 0
  have hM₀'_nn : 0 ≤ M₀' := le_max_right _ _
  have hM₁'_nn : 0 ≤ M₁' := le_max_right _ _
  have hM₂'_nn : 0 ≤ M₂' := le_max_right _ _
  have hM₀' : ∀ x, |F x| ≤ M₀' := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  have hM₁' : ∀ i x, |partial₁ F i x| ≤ M₁' := fun i x ↦ (hM₁ i x).trans (le_max_left _ _)
  have hM₂' : ∀ i j x, |partial₂ F i j x| ≤ M₂' := fun i j x ↦ (hM₂ i j x).trans (le_max_left _ _)
  let μ₁ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S₁
  let μ₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S₀
  let μ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := μ₁.prod μ₀
  let X : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → (ι → ℝ) :=
    fun t p k ↦ √t * p.1 k + √(1 - t) * p.2 k
  let Φ' : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun t p ↦ ∑ i : ι, partial₁ F i (X t p) * ((2 * √t)⁻¹ * p.1 i - (2 * √(1 - t))⁻¹ * p.2 i)
  have hh0 : 0 < h := hh.1
  have hh1 : 0 < 1 - h := sub_pos.mpr hh.2
  let ε : ℝ := min h (1 - h) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hball_lb : ∀ t ∈ Metric.ball h ε, h / 2 ≤ t := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have : ε ≤ h / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    linarith [abs_sub_le_iff.mp ht.le]
  have hball_ub : ∀ t ∈ Metric.ball h ε, (1 - h) / 2 ≤ 1 - t := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have : ε ≤ (1 - h) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    linarith [abs_sub_le_iff.mp ht.le]
  have hX_cont (t : ℝ) : Continuous (X t) :=
    continuous_pi fun k ↦
      (continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_fst)).add
        (continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_snd))
  let bound : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦
    ∑ i : ι, M₁' * ((2 * √(h / 2))⁻¹ * |p.1 i| + (2 * √((1 - h) / 2))⁻¹ * |p.2 i|)
  have hbound_int : Integrable bound μ := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have h1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ |p.1 i|) μ :=
      (integrable_abs_coord_multivariateGaussian S₁ i).comp_fst (ν := μ₀)
    have h2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ |p.2 i|) μ :=
      (integrable_abs_coord_multivariateGaussian S₀ i).comp_snd (μ := μ₁)
    exact ((h1.const_mul _).add (h2.const_mul _)).const_mul M₁'
  have hF_meas : ∀ᶠ t in 𝓝 h, AEStronglyMeasurable (fun p ↦ F (X t p)) μ :=
    Filter.Eventually.of_forall fun t ↦ (hF.continuous.comp (hX_cont t)).aestronglyMeasurable
  have hF_int : Integrable (fun p ↦ F (X h p)) μ :=
    (integrable_const M₀').mono' (hF.continuous.comp (hX_cont h)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hM₀' _)
  have hΦ'_meas : AEStronglyMeasurable (Φ' h) μ := by
    have hcont : Continuous (Φ' h) :=
      continuous_finsetSum_univ fun i ↦
        ((continuous_partial₁_of_one (hF.of_le one_le_two) i).comp (hX_cont h)).mul
          ((continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).sub
            (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_snd)))
    exact hcont.aestronglyMeasurable
  have hΦ'_bound : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball h ε, ‖Φ' t p‖ ≤ bound p := by
    refine ae_of_all _ fun p t ht ↦ ?_
    have ht0 : h / 2 ≤ t := hball_lb t ht
    have h1t : (1 - h) / 2 ≤ 1 - t := hball_ub t ht
    have hc1 : (2 * √t)⁻¹ ≤ (2 * √(h / 2))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht0) two_pos.le)
    have hc2 : (2 * √(1 - t))⁻¹ ≤ (2 * √((1 - h) / 2))⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1t) two_pos.le)
    dsimp only [Φ', bound]
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have hinner : |(2 * √t)⁻¹ * p.1 i - (2 * √(1 - t))⁻¹ * p.2 i| ≤
        (2 * √(h / 2))⁻¹ * |p.1 i| + (2 * √((1 - h) / 2))⁻¹ * |p.2 i| := by
      have ha1 : |(2 * √t)⁻¹| = (2 * √t)⁻¹ := abs_of_nonneg (by positivity)
      have ha2 : |(2 * √(1 - t))⁻¹| = (2 * √(1 - t))⁻¹ := abs_of_nonneg (by positivity)
      calc |(2 * √t)⁻¹ * p.1 i - (2 * √(1 - t))⁻¹ * p.2 i|
          ≤ |(2 * √t)⁻¹ * p.1 i| + |(2 * √(1 - t))⁻¹ * p.2 i| := abs_sub _ _
        _ = (2 * √t)⁻¹ * |p.1 i| + (2 * √(1 - t))⁻¹ * |p.2 i| := by
            rw [abs_mul, abs_mul, ha1, ha2]
        _ ≤ (2 * √(h / 2))⁻¹ * |p.1 i| + (2 * √((1 - h) / 2))⁻¹ * |p.2 i| := by gcongr
    exact mul_le_mul (hM₁' i _) hinner (abs_nonneg _) hM₁'_nn
  have hΦ_deriv : ∀ᵐ p ∂μ, ∀ t ∈ Metric.ball h ε,
      HasDerivAt (fun s ↦ F (X s p)) (Φ' t p) t := by
    refine ae_of_all _ fun p t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (hball_lb t ht)
    have h1t_pos : 0 < 1 - t := lt_of_lt_of_le (by positivity) (hball_ub t ht)
    refine hasDerivAt_comp_pi (hF.differentiable (by decide) _) fun k ↦ ?_
    have hs1 : HasDerivAt (fun s : ℝ ↦ √s * p.1 k) ((2 * √t)⁻¹ * p.1 k) t := by
      convert (Real.hasDerivAt_sqrt ht_pos.ne').mul_const (p.1 k) using 1
      ring
    have hs2 : HasDerivAt (fun s : ℝ ↦ √(1 - s) * p.2 k) (-(2 * √(1 - t))⁻¹ * p.2 k) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hrt : HasDerivAt (fun s : ℝ ↦ √(1 - s)) (1 / (2 * √(1 - t)) * (-1)) t :=
        (Real.hasDerivAt_sqrt h1t_pos.ne').comp t hlin
      convert hrt.mul_const (p.2 k) using 1
      ring
    convert hs1.add hs2 using 1
    ring
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds h hε)
    hF_meas hF_int hΦ'_meas hΦ'_bound hbound_int hΦ_deriv).2
  refine hdiff.congr_deriv ?_
  have hpart_int₁ (i : ι) :
      Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p.1 i * partial₁ F i (X h p)) μ :=
    (((integrable_abs_coord_multivariateGaussian S₁ i).comp_fst (ν := μ₀)).const_mul M₁').mono'
      (((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul
        ((continuous_partial₁_of_one (hF.of_le one_le_two) i).comp
          (hX_cont h))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁']
        exact mul_le_mul_of_nonneg_left (hM₁' i _) (abs_nonneg _))
  have hpart_int₂ (i : ι) :
      Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p.2 i * partial₁ F i (X h p)) μ :=
    (((integrable_abs_coord_multivariateGaussian S₀ i).comp_snd (μ := μ₁)).const_mul M₁').mono'
      (((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul
        ((continuous_partial₁_of_one (hF.of_le one_le_two) i).comp
          (hX_cont h))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁']
        exact mul_le_mul_of_nonneg_left (hM₁' i _) (abs_nonneg _))
  have hpart2_int (i j : ι) :
      Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ partial₂ F i j (X h p)) μ :=
    (integrable_const M₂').mono'
      ((continuous_partial₂_of_two hF i j).comp (hX_cont h)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hM₂' i j _)
  have hstein₁ (i : ι) :
      ∫ p, p.1 i * partial₁ F i (X h p) ∂μ =
        √h * ∑ j : ι, S₁ i j * ∫ p, partial₂ F j i (X h p) ∂μ := by
    rw [integral_prod_symm _ (hpart_int₁ i)]
    have hslice (z : EuclideanSpace ℝ ι) :
        ∫ y, y i * partial₁ F i (X h (y, z)) ∂μ₁ =
          √h * ∑ j : ι, S₁ i j * ∫ y, partial₂ F j i (X h (y, z)) ∂μ₁ :=
      integral_mul_partial₁_comp_affine hS₁ hF hM₁' hM₂' (Real.sqrt_nonneg h)
        (fun k ↦ √(1 - h) * z k) i
    simp_rw [hslice]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      ((hpart2_int j i).integral_prod_right).const_mul (S₁ i j)]
    refine congrArg (√h * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [integral_const_mul, ← integral_prod_symm _ (hpart2_int j i)]
  have hstein₂ (i : ι) :
      ∫ p, p.2 i * partial₁ F i (X h p) ∂μ =
        √(1 - h) * ∑ j : ι, S₀ i j * ∫ p, partial₂ F j i (X h p) ∂μ := by
    rw [integral_prod _ (hpart_int₂ i)]
    have hslice (y : EuclideanSpace ℝ ι) :
        ∫ z, z i * partial₁ F i (X h (y, z)) ∂μ₀ =
          √(1 - h) * ∑ j : ι, S₀ i j * ∫ z, partial₂ F j i (X h (y, z)) ∂μ₀ := by
      have hcomm : ∀ z : EuclideanSpace ℝ ι,
          X h (y, z) = fun k ↦ √(1 - h) * z k + √h * y k := fun z ↦ by
        ext k; dsimp [X]; ring
      simp_rw [hcomm]
      exact integral_mul_partial₁_comp_affine hS₀ hF hM₁' hM₂' (Real.sqrt_nonneg (1 - h))
        (fun k ↦ √h * y k) i
    simp_rw [hslice]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      ((hpart2_int j i).integral_prod_left).const_mul (S₀ i j)]
    refine congrArg (√(1 - h) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [integral_const_mul, ← integral_prod _ (hpart2_int j i)]
  have hterm_rw (i : ι) :
      ∫ p, partial₁ F i (X h p) * ((2 * √h)⁻¹ * p.1 i - (2 * √(1 - h))⁻¹ * p.2 i) ∂μ =
        (1 / 2 : ℝ) * ∑ j : ι, (S₁ i j - S₀ i j) * ∫ p, partial₂ F j i (X h p) ∂μ := by
    have hsplit : (fun p ↦ partial₁ F i (X h p) *
        ((2 * √h)⁻¹ * p.1 i - (2 * √(1 - h))⁻¹ * p.2 i)) =
        fun p ↦ (2 * √h)⁻¹ * (p.1 i * partial₁ F i (X h p)) -
          (2 * √(1 - h))⁻¹ * (p.2 i * partial₁ F i (X h p)) := by
      ext p; ring
    rw [hsplit, integral_sub ((hpart_int₁ i).const_mul _) ((hpart_int₂ i).const_mul _),
      integral_const_mul, integral_const_mul, hstein₁ i, hstein₂ i]
    have hsh : √h ≠ 0 := (Real.sqrt_pos.mpr hh0).ne'
    have hs1h : √(1 - h) ≠ 0 := (Real.sqrt_pos.mpr hh1).ne'
    have hc1 : (2 * √h)⁻¹ * √h = 1 / 2 := by field_simp [hsh]
    have hc2 : (2 * √(1 - h))⁻¹ * √(1 - h) = 1 / 2 := by field_simp [hs1h]
    rw [← mul_assoc, hc1, ← mul_assoc, hc2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp [Φ']
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    have hsplit : (fun p ↦ partial₁ F i (X h p) *
        ((2 * √h)⁻¹ * p.1 i - (2 * √(1 - h))⁻¹ * p.2 i)) =
        fun p ↦ (2 * √h)⁻¹ * (p.1 i * partial₁ F i (X h p)) -
          (2 * √(1 - h))⁻¹ * (p.2 i * partial₁ F i (X h p)) := by ext p; ring
    rw [hsplit]
    exact ((hpart_int₁ i).const_mul _).sub ((hpart_int₂ i).const_mul _)]
  simp_rw [hterm_rw]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hS₁_symm : S₁ j i = S₁ i j := by
    have := congr_fun (congr_fun hS₁.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hS₀_symm : S₀ j i = S₀ i j := by
    have := congr_fun (congr_fun hS₀.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hS₁_symm, hS₀_symm]

/-- **Integrated smooth Gaussian interpolation**: for two positive semidefinite covariance matrices
`S₁, S₀ : Matrix ι ι ℝ` and any `C²` function `F : (ι → ℝ) → ℝ` with bounded value, gradient, and
Hessian,
`E[F(Y)] - E[F(Z)] = (1 / 2) * ∫ h in 0..1, ∑ i, ∑ j, (S₁ i j - S₀ i j) * E[∂²_{ij} F(X_h)]`
where `X_h = √h Y + √(1 - h) Z` for independent `Y ~ N(0, S₁)` and `Z ~ N(0, S₀)`. -/
theorem gaussian_interpolation_sub_eq_integral
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₀ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef)
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_bdd : ∃ M₀, ∀ x, |F x| ≤ M₀)
    (hF₁_bdd : ∃ M₁, ∀ i x, |partial₁ F i x| ≤ M₁)
    (hF₂_bdd : ∃ M₂, ∀ i j x, |partial₂ F i j x| ≤ M₂) :
    (∫ y, F (fun i ↦ y i) ∂(multivariateGaussian 0 S₁)) -
      (∫ z, F (fun i ↦ z i) ∂(multivariateGaussian 0 S₀)) =
      (1 / 2 : ℝ) * ∫ h in (0 : ℝ)..1, ∑ i : ι, ∑ j : ι, (S₁ i j - S₀ i j) *
        ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          partial₂ F i j (fun k ↦ √h * p.1 k + √(1 - h) * p.2 k)
          ∂((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀)) := by
  obtain ⟨M₀, hM₀⟩ := hF_bdd
  obtain ⟨M₂, hM₂⟩ := hF₂_bdd
  let M₀' : ℝ := max M₀ 0
  let M₂' : ℝ := max M₂ 0
  let μ₁ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S₁
  let μ₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S₀
  let μ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := μ₁.prod μ₀
  let X : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → (ι → ℝ) :=
    fun t p k ↦ √t * p.1 k + √(1 - t) * p.2 k
  let Φ : ℝ → ℝ := fun t ↦ ∫ p, F (X t p) ∂μ
  let Ψ : ℝ → ℝ := fun t ↦
    ∑ i : ι, ∑ j : ι, (S₁ i j - S₀ i j) * ∫ p, partial₂ F i j (X t p) ∂μ
  have hX_cont_p (t : ℝ) : Continuous (X t) :=
    continuous_pi fun k ↦
      (continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_fst)).add
        (continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_snd))
  have hX_cont_t (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : Continuous (fun t : ℝ ↦ X t p) :=
    continuous_pi fun k ↦
      ((Real.continuous_sqrt).mul continuous_const).add
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    refine (continuous_of_dominated (bound := fun _ ↦ M₀')
      (fun t ↦ (hF.continuous.comp (hX_cont_p t)).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hM₀ _).trans (le_max_left _ _))
      (integrable_const M₀')
      (ae_of_all _ fun p ↦ hF.continuous.comp (hX_cont_t p))).continuousOn
  have hΨ_cont : Continuous Ψ := by
    refine continuous_finsetSum_univ fun i ↦
      continuous_finsetSum_univ fun j ↦ continuous_const.mul ?_
    exact continuous_of_dominated (bound := fun _ ↦ M₂')
      (fun t ↦ ((continuous_partial₂_of_two hF i j).comp (hX_cont_p t)).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hM₂ i j _).trans (le_max_left _ _))
      (integrable_const M₂')
      (ae_of_all _ fun p ↦ (continuous_partial₂_of_two hF i j).comp (hX_cont_t p))
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ ((1 / 2 : ℝ) * Ψ t) t := fun t ht ↦
    gaussian_interpolation_hasDerivAt hS₁ hS₀ hF ⟨M₀, hM₀⟩ hF₁_bdd ⟨M₂, hM₂⟩ ht
  have hint : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * Ψ t) volume 0 1 :=
    (continuous_const.mul hΨ_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hΦ_cont hderiv hint
  have hΦ1 : Φ 1 = ∫ y, F (fun i ↦ y i) ∂μ₁ := by
    have hX1 : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, X 1 p = fun i ↦ p.1 i := by
      intro p; ext i; simp [X]
    dsimp [Φ]
    simp_rw [hX1]
    have hcont1 : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        F (fun i ↦ p.1 i)) :=
      hF.continuous.comp
        (continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ k).comp continuous_fst)
    have hint1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        F (fun i ↦ p.1 i)) μ :=
      (integrable_const M₀').mono' hcont1.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact (hM₀ _).trans (le_max_left _ _))
    rw [integral_prod _ hint1]
    simp [integral_const]
  have hΦ0 : Φ 0 = ∫ z, F (fun i ↦ z i) ∂μ₀ := by
    have hX0 : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, X 0 p = fun i ↦ p.2 i := by
      intro p; ext i; simp [X]
    dsimp [Φ]
    simp_rw [hX0]
    have hcont0 : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        F (fun i ↦ p.2 i)) :=
      hF.continuous.comp
        (continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ k).comp continuous_snd)
    have hint0 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        F (fun i ↦ p.2 i)) μ :=
      (integrable_const M₀').mono' hcont0.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact (hM₀ _).trans (le_max_left _ _))
    rw [integral_prod_symm _ hint0]
    simp [integral_const]
  rw [intervalIntegral.integral_const_mul, hΦ1, hΦ0] at hftc
  exact hftc.symm

end SmoothGaussianInterpolation

end ProbabilityTheory

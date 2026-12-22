module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Berman's Normal Comparison Inequality

This module proves Berman's (1964) quantitative normal comparison inequality under standard Lean
axioms. For centered unit-variance Gaussian vectors or finite-index Gaussian processes `U` and `V`
with covariance matrices `Σ^U` and `Σ^V`, the difference between their joint orthant probabilities
at a common threshold `u : ℝ` is bounded explicitly in terms of the off-diagonal covariance
differences `|Σ^V_{ij} - Σ^U_{ij}|` and the correlation envelope
`ρmax_{ij} = max(|Σ^U_{ij}|, |Σ^V_{ij}|)`.

## Main declarations

- `ProbabilityTheory.berman_comparison_pi_gaussianReal`: Berman's normal comparison inequality for
  unit-variance linear images of standard i.i.d. Gaussian vectors on product spaces.
- `ProbabilityTheory.berman_comparison_hasGaussianLaw`: Berman's normal comparison inequality for
  centered unit-variance Gaussian random vectors (`HasGaussianLaw`).
- `ProbabilityTheory.berman_comparison_measure`: Berman's normal comparison inequality for
  centered unit-variance finite-index Gaussian processes (`IsGaussianProcess`) on closed orthants
  `{ω | ∀ i, U i ω ≤ u}`.
- `ProbabilityTheory.berman_comparison_exists_ge`: complementary exceedance form on
  `{ω | ∃ i, u ≤ U i ω}`.
- `ProbabilityTheory.berman_comparison_exists_ge_of_block_indep`: uniform block-independence
  comparison bound when covariances agree on a relation `sameBlock` and off-block correlations of
  `U` are uniformly bounded by `δ < 1` while `V` has vanishing off-block covariances.
- `ProbabilityTheory.berman_comparison_witness_fin_two`: non-degenerate two-dimensional witness on
  `Fin 2` comparing `I₂` against `[[1, 1/2], [1/2, 1]]` at `u = 0`.
- `ProbabilityTheory.berman_comparison_eq_of_cov_eq`: sharpness when `U` and `V` share identical
  covariances (both sides vanish).

## References

* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exact bivariate Gaussian smoothing integral -/

section BivariateSmoothing

private lemma integral_exp_neg_quad {a b c : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-(a * x ^ 2 + b * x + c)) =
      Real.sqrt (Real.pi / a) * Real.exp (b ^ 2 / (4 * a) - c) := by
  have hrew (x : ℝ) : Real.exp (-(a * x ^ 2 + b * x + c)) =
      Real.exp (b ^ 2 / (4 * a) - c) * Real.exp (-a * (x + b / (2 * a)) ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_add_right_eq_self (fun y : ℝ ↦ Real.exp (-a * y ^ 2)),
    integral_gaussian a, mul_comm]

private lemma gaussianPDFReal_zero_one_le (u : ℝ) :
    gaussianPDFReal 0 1 u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

private lemma integrable_bivariate_pdf_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [TopologicalSpace α] [OpensMeasurableSpace α]
    {f₁ f₂ : α → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    Integrable (fun x ↦ (ε⁻¹ * gaussianPDFReal 0 1 ((f₁ x - u) / ε)) *
      (ε⁻¹ * gaussianPDFReal 0 1 ((f₂ x - u) / ε))) μ := by
  have hcont : Continuous fun x ↦ (ε⁻¹ * gaussianPDFReal 0 1 ((f₁ x - u) / ε)) *
      (ε⁻¹ * gaussianPDFReal 0 1 ((f₂ x - u) / ε)) :=
    (continuous_const.mul (continuous_gaussianPDFReal_zero_one.comp
      ((hf₁.sub continuous_const).div_const ε))).mul
    (continuous_const.mul (continuous_gaussianPDFReal_zero_one.comp
      ((hf₂.sub continuous_const).div_const ε)))
  refine (integrable_const ((ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h1 := mul_nonneg (inv_nonneg.mpr hε.le) (gaussianPDFReal_nonneg 0 1 ((f₁ x - u) / ε))
  have h2 := mul_nonneg (inv_nonneg.mpr hε.le) (gaussianPDFReal_nonneg 0 1 ((f₂ x - u) / ε))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2), sq]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le _) (inv_nonneg.mpr hε.le))
    (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le _) (inv_nonneg.mpr hε.le)) h2
    (mul_nonneg (inv_nonneg.mpr hε.le) (inv_nonneg.mpr (Real.sqrt_nonneg _)))

/-- Exact bivariate Gaussian smoothing identity for `(ξ₁, ρ ξ₁ + √(1 - ρ²) ξ₂)`. -/
private lemma integral_bivariate_smoothing_std {ρ ε : ℝ} (hρ : |ρ| < 1) (hε : 0 < ε) (u : ℝ) :
    let γ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let s : ℝ := Real.sqrt (1 - ρ ^ 2)
    ∫ p : ℝ × ℝ,
      (ε⁻¹ * gaussianPDFReal 0 1 ((p.1 - u) / ε)) *
        (ε⁻¹ * gaussianPDFReal 0 1 ((ρ * p.1 + s * p.2 - u) / ε)) ∂γ =
      (2 * Real.pi * Real.sqrt ((1 + ε ^ 2) ^ 2 - ρ ^ 2))⁻¹ *
        Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρ)) := by
  intro γ s
  have hρ2_lt : ρ ^ 2 < 1 := by
    have := mul_self_lt_mul_self (abs_nonneg ρ) hρ
    rw [← sq, sq_abs, one_mul] at this; exact this
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_pos.mpr hρ2_lt).le
  have hse_pos : 0 < s ^ 2 + ε ^ 2 := by positivity
  have hdet_pos : 0 < (1 + ε ^ 2) ^ 2 - ρ ^ 2 := by nlinarith [hρ2_lt, sq_pos_of_pos hε]
  have h1ρ_pos : 0 < 1 + ε ^ 2 + ρ := by have := abs_lt.mp hρ; nlinarith [sq_pos_of_pos hε]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsq2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2pi_pos.le]
  set f : ℝ × ℝ → ℝ := fun p ↦
    (ε⁻¹ * gaussianPDFReal 0 1 ((p.1 - u) / ε)) *
      (ε⁻¹ * gaussianPDFReal 0 1 ((ρ * p.1 + s * p.2 - u) / ε))
  have hf_int : Integrable f γ :=
    integrable_bivariate_pdf_comp continuous_fst
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)) hε u
  rw [show (∫ p, f p ∂γ) = ∫ x, (∫ y, f (x, y) ∂gaussianReal 0 1) ∂gaussianReal 0 1 from
    integral_prod f hf_int]
  have hinner (x : ℝ) :
      ∫ y, (ε⁻¹ * gaussianPDFReal 0 1 ((ρ * x + s * y - u) / ε)) ∂gaussianReal 0 1 =
        (Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)))⁻¹ *
          Real.exp (-(ρ * x - u) ^ 2 / (2 * (s ^ 2 + ε ^ 2))) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    set a₁ : ℝ := (s ^ 2 + ε ^ 2) / (2 * ε ^ 2)
    set b₁ : ℝ := s * (ρ * x - u) / ε ^ 2
    set c₁ : ℝ := (ρ * x - u) ^ 2 / (2 * ε ^ 2)
    have hrew (y : ℝ) :
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
          (ε⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((ρ * x + s * y - u) / ε) ^ 2 / 2))) =
          ((2 * Real.pi)⁻¹ * ε⁻¹) * Real.exp (-(a₁ * y ^ 2 + b₁ * y + c₁)) := by
      have hexp : Real.exp (-y ^ 2 / 2) * Real.exp (-((ρ * x + s * y - u) / ε) ^ 2 / 2) =
          Real.exp (-(a₁ * y ^ 2 + b₁ * y + c₁)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [a₁, b₁, c₁]; field_simp [hε.ne']; ring
      rw [← hexp, ← hsq2pi]; ring
    simp_rw [hrew]; rw [integral_const_mul, integral_exp_neg_quad (by positivity : 0 < a₁)]
    have hexp_eq : b₁ ^ 2 / (4 * a₁) - c₁ = -(ρ * x - u) ^ 2 / (2 * (s ^ 2 + ε ^ 2)) := by
      dsimp only [a₁, b₁, c₁]; field_simp [hε.ne', hse_pos.ne']; ring
    have hcoeff : (2 * Real.pi)⁻¹ * ε⁻¹ * Real.sqrt (Real.pi / a₁) =
        (Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)))⁻¹ := by
      dsimp only [a₁]
      rw [div_div_eq_mul_div, show Real.pi * (2 * ε ^ 2) = (2 * Real.pi) * ε ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul h2pi_pos.le, Real.sqrt_sq hε.le,
        Real.sqrt_mul h2pi_pos.le, mul_inv]
      have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
      have hne2 : Real.sqrt (s ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hse_pos).ne'
      field_simp [hε.ne', h2pi_pos.ne', hne1, hne2]; nlinarith [Real.sq_sqrt h2pi_pos.le]
    rw [hexp_eq, ← mul_assoc, hcoeff]
  simp_rw [show ∀ x, ∫ y, f (x, y) ∂gaussianReal 0 1 =
      (ε⁻¹ * gaussianPDFReal 0 1 ((x - u) / ε)) *
        ((Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)))⁻¹ *
          Real.exp (-(ρ * x - u) ^ 2 / (2 * (s ^ 2 + ε ^ 2)))) from
    fun x ↦ by dsimp only [f]; rw [integral_const_mul, hinner x]]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hdet_eq : (1 + ε ^ 2) * (s ^ 2 + ε ^ 2) + ρ ^ 2 * ε ^ 2 = (1 + ε ^ 2) ^ 2 - ρ ^ 2 := by
    rw [hs_sq]; ring
  set a₂ : ℝ := ((1 + ε ^ 2) ^ 2 - ρ ^ 2) / (2 * ε ^ 2 * (s ^ 2 + ε ^ 2))
  set b₂ : ℝ := -u * (s ^ 2 + ε ^ 2 + ρ * ε ^ 2) / (ε ^ 2 * (s ^ 2 + ε ^ 2))
  set c₂ : ℝ := u ^ 2 * (s ^ 2 + 2 * ε ^ 2) / (2 * ε ^ 2 * (s ^ 2 + ε ^ 2))
  have hrew2 (x : ℝ) :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
        (ε⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - u) / ε) ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)))⁻¹ *
            Real.exp (-(ρ * x - u) ^ 2 / (2 * (s ^ 2 + ε ^ 2))))) =
        ((2 * Real.pi)⁻¹ * ε⁻¹ * (Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)))⁻¹) *
          Real.exp (-(a₂ * x ^ 2 + b₂ * x + c₂)) := by
    have hexp :
        Real.exp (-x ^ 2 / 2) * Real.exp (-((x - u) / ε) ^ 2 / 2) *
          Real.exp (-(ρ * x - u) ^ 2 / (2 * (s ^ 2 + ε ^ 2))) =
          Real.exp (-(a₂ * x ^ 2 + b₂ * x + c₂)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp only [a₂, b₂, c₂]; field_simp [hε.ne', hse_pos.ne']; rw [← hdet_eq]; ring
    rw [← hexp, ← hsq2pi]; ring
  simp_rw [hrew2]; rw [integral_const_mul, integral_exp_neg_quad (by positivity : 0 < a₂)]
  have hexp_eq2 : b₂ ^ 2 / (4 * a₂) - c₂ = -u ^ 2 / (1 + ε ^ 2 + ρ) := by
    dsimp only [a₂, b₂, c₂]
    field_simp [hε.ne', hse_pos.ne', hdet_pos.ne', h1ρ_pos.ne']
    have hnum_id :
        (s ^ 2 + ε ^ 2 + ρ * ε ^ 2) ^ 2 - ((1 + ε ^ 2) ^ 2 - ρ ^ 2) * (s ^ 2 + 2 * ε ^ 2) =
        -2 * ε ^ 2 * (s ^ 2 + ε ^ 2) * (1 + ε ^ 2 - ρ) := by rw [hs_sq]; ring
    have hprod_id : (1 + ε ^ 2 - ρ) * (1 + ε ^ 2 + ρ) = (1 + ε ^ 2) ^ 2 - ρ ^ 2 := by ring
    linear_combination 4 * u ^ 2 * (1 + ε ^ 2 + ρ) * hnum_id -
      8 * u ^ 2 * ε ^ 2 * (s ^ 2 + ε ^ 2) * hprod_id
  have hcoeff2 :
      (2 * Real.pi)⁻¹ * ε⁻¹ * (Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)))⁻¹ *
        Real.sqrt (Real.pi / a₂) =
        (2 * Real.pi * Real.sqrt ((1 + ε ^ 2) ^ 2 - ρ ^ 2))⁻¹ := by
    rw [show Real.sqrt (Real.pi / a₂) =
        Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)) * ε / Real.sqrt ((1 + ε ^ 2) ^ 2 - ρ ^ 2) by
      dsimp only [a₂]
      rw [div_div_eq_mul_div,
        show Real.pi * (2 * ε ^ 2 * (s ^ 2 + ε ^ 2)) =
          (2 * Real.pi * (s ^ 2 + ε ^ 2)) * ε ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]]
    have hne1 : Real.sqrt (2 * Real.pi * (s ^ 2 + ε ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : Real.sqrt ((1 + ε ^ 2) ^ 2 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
    field_simp [h2pi_pos.ne', hε.ne', hne1, hne2]
  rw [hexp_eq2, ← mul_assoc, hcoeff2]

/-- Two-dimensional law identification: `(∑ k, v k * g k, ∑ k, w k * g k)` under `N(0, 1)^ι` has
the same law as `(ξ₁, ρ ξ₁ + √(1 - ρ²) ξ₂)` under `N(0, 1) × N(0, 1)`. -/
private lemma map_pair_linear_pi_gaussianReal {ι : Type*} [Fintype ι]
    (v w : ι → ℝ) (hv : ∑ k : ι, v k ^ 2 = 1) (hw : ∑ k : ι, w k ^ 2 = 1) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let ρ : ℝ := ∑ k : ι, v k * w k
    let s : ℝ := Real.sqrt (1 - ρ ^ 2)
    μ.map (fun g : ι → ℝ ↦ (∑ k : ι, v k * g k, ∑ k : ι, w k * g k)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + s * p.2)) := by
  classical
  intro μ ρ s
  have hρ_le : ρ ^ 2 ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    rw [hv, hw, mul_one] at hcs; exact hcs
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hρ_le)
  let L₁ : (ι → ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.prod
      (∑ k : ι, v k • ContinuousLinearMap.proj (R := ℝ) k)
      (∑ k : ι, w k • ContinuousLinearMap.proj (R := ℝ) k)
  let L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL₁_eq : (L₁ : (ι → ℝ) → ℝ × ℝ) = fun g ↦ (∑ k : ι, v k * g k, ∑ k : ι, w k * g k) := by
    ext g <;> simp [L₁, smul_eq_mul]
  have hL₂_eq : (L₂ : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (p.1, ρ * p.1 + s * p.2) := by
    ext p <;> simp [L₂, smul_eq_mul]
  rw [← hL₁_eq, ← hL₂_eq]
  apply Measure.ext_of_charFunDual; ext L
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  have hL_apply (x y : ℝ) : L (x, y) = t₁ * x + t₂ * y := by
    have hdecomp : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [charFunDual_map, charFunDual_map, charFunDual_pi, charFunDual_prod]
  simp only [charFunDual_eq_charFun_map_one]
  have hcf_comp (f : ℝ →L[ℝ] ℝ × ℝ) (c : ℝ) (hf : ∀ x, L (f x) = c * x) :
      charFun ((gaussianReal 0 1).map (L.comp f)) 1 = Complex.exp (-((c : ℂ) ^ 2 / 2)) := by
    rw [show (gaussianReal 0 1).map (L.comp f) = (gaussianReal 0 1).map (fun x : ℝ ↦ c * x) by
      congr 1; funext x; exact hf x, charFun_map_mul, mul_one, charFun_gaussianReal]; simp
  have hL₁_k (k : ι) :
      charFun ((gaussianReal 0 1).map
          ((L.comp L₁).comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) k))) 1 =
        Complex.exp (-(((t₁ * v k + t₂ * w k : ℝ) : ℂ) ^ 2 / 2)) := by
    simpa only [ContinuousLinearMap.comp_assoc] using
      hcf_comp (L₁.comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) k)) (t₁ * v k + t₂ * w k)
        fun x ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
            hL₁_eq, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, hL_apply]; ring
  have hL₂_1 :
      charFun ((gaussianReal 0 1).map ((L.comp L₂).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) 1 =
        Complex.exp (-(((t₁ + ρ * t₂ : ℝ) : ℂ) ^ 2 / 2)) := by
    simpa only [ContinuousLinearMap.comp_assoc] using
      hcf_comp (L₂.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) (t₁ + ρ * t₂) fun x ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hL₂_eq,
          mul_zero, add_zero, hL_apply]; ring
  have hL₂_2 :
      charFun ((gaussianReal 0 1).map ((L.comp L₂).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1 =
        Complex.exp (-(((s * t₂ : ℝ) : ℂ) ^ 2 / 2)) := by
    simpa only [ContinuousLinearMap.comp_assoc] using
      hcf_comp (L₂.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) (s * t₂) fun x ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hL₂_eq,
          mul_zero, zero_add, hL_apply]; ring
  simp_rw [hL₁_k, hL₂_1, hL₂_2]; rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
  have hsumL : ∑ k : ι, (t₁ * v k + t₂ * w k) ^ 2 = t₁ ^ 2 + 2 * ρ * t₁ * t₂ + t₂ ^ 2 := by
    have h1 : ∑ k : ι, (t₁ * v k + t₂ * w k) ^ 2 =
        t₁ ^ 2 * (∑ k : ι, v k ^ 2) + 2 * t₁ * t₂ * (∑ k : ι, v k * w k) +
          t₂ ^ 2 * (∑ k : ι, w k ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hv, hw]; dsimp only [ρ]; ring
  have hsumR : (t₁ + ρ * t₂) ^ 2 + (s * t₂) ^ 2 = t₁ ^ 2 + 2 * ρ * t₁ * t₂ + t₂ ^ 2 := by
    linear_combination t₂ ^ 2 * hs_sq
  have hLHS : ∑ k : ι, -(((t₁ * v k + t₂ * w k : ℝ) : ℂ) ^ 2 / 2) =
      -(((∑ k : ι, (t₁ * v k + t₂ * w k) ^ 2 : ℝ) : ℂ) / 2) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]; push_cast; rfl
  have hRHS : -(((t₁ + ρ * t₂ : ℝ) : ℂ) ^ 2 / 2) + -(((s * t₂ : ℝ) : ℂ) ^ 2 / 2) =
      -((((t₁ + ρ * t₂) ^ 2 + (s * t₂) ^ 2 : ℝ) : ℂ) / 2) := by push_cast; ring
  rw [hLHS, hRHS, hsumL, hsumR]

/-- Exact bivariate Gaussian smoothing expectation for an interpolated linear combination
`Z_i(θ) = cos θ * X_i + sin θ * Y_i` of two independent unit-variance Gaussian vectors. -/
private lemma integral_bivariate_smoothing_interp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (v₁ w₁ : ι₁ → ℝ) (v₂ w₂ : ι₂ → ℝ)
    (hv₁ : ∑ a : ι₁, v₁ a ^ 2 = 1) (hw₁ : ∑ a : ι₁, w₁ a ^ 2 = 1)
    (hv₂ : ∑ b : ι₂, v₂ b ^ 2 = 1) (hw₂ : ∑ b : ι₂, w₂ b ^ 2 = 1)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (u : ℝ)
    (hρ : |Real.cos θ ^ 2 * (∑ a : ι₁, v₁ a * w₁ a) +
      Real.sin θ ^ 2 * (∑ b : ι₂, v₂ b * w₂ b)| < 1) :
    let μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
    let μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
    let Z₁ : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ :=
      fun p ↦ Real.cos θ * (∑ a : ι₁, v₁ a * p.1 a) + Real.sin θ * (∑ b : ι₂, v₂ b * p.2 b)
    let Z₂ : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ :=
      fun p ↦ Real.cos θ * (∑ a : ι₁, w₁ a * p.1 a) + Real.sin θ * (∑ b : ι₂, w₂ b * p.2 b)
    let ρ : ℝ := Real.cos θ ^ 2 * (∑ a : ι₁, v₁ a * w₁ a) +
      Real.sin θ ^ 2 * (∑ b : ι₂, v₂ b * w₂ b)
    ∫ p, (ε⁻¹ * gaussianPDFReal 0 1 ((Z₁ p - u) / ε)) *
      (ε⁻¹ * gaussianPDFReal 0 1 ((Z₂ p - u) / ε)) ∂(μ₁.prod μ₂) =
      (2 * Real.pi * Real.sqrt ((1 + ε ^ 2) ^ 2 - ρ ^ 2))⁻¹ *
        Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρ)) := by
  intro μ₁ μ₂ Z₁ Z₂ ρ
  let e : (ι₁ ⊕ ι₂ → ℝ) ≃ᵐ (ι₁ → ℝ) × (ι₂ → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ ℝ)
  let μsum : Measure (ι₁ ⊕ ι₂ → ℝ) := Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1
  let V : ι₁ ⊕ ι₂ → ℝ := Sum.elim (fun a ↦ Real.cos θ * v₁ a) (fun b ↦ Real.sin θ * v₂ b)
  let W : ι₁ ⊕ ι₂ → ℝ := Sum.elim (fun a ↦ Real.cos θ * w₁ a) (fun b ↦ Real.sin θ * w₂ b)
  have hV_sq : ∑ k : ι₁ ⊕ ι₂, V k ^ 2 = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [V, Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum, hv₁, hv₂, mul_one]
    exact Real.cos_sq_add_sin_sq θ
  have hW_sq : ∑ k : ι₁ ⊕ ι₂, W k ^ 2 = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [W, Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum, hw₁, hw₂, mul_one]
    exact Real.cos_sq_add_sin_sq θ
  have hVW_ip : ∑ k : ι₁ ⊕ ι₂, V k * W k = ρ := by
    rw [Fintype.sum_sum_type]; simp only [V, W, Sum.elim_inl, Sum.elim_inr, ρ, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  let g : ℝ × ℝ → ℝ := fun q ↦
    (ε⁻¹ * gaussianPDFReal 0 1 ((q.1 - u) / ε)) * (ε⁻¹ * gaussianPDFReal 0 1 ((q.2 - u) / ε))
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_gaussianPDFReal_zero_one.comp
      ((continuous_fst.sub continuous_const).div_const ε))).mul
    (continuous_const.mul (continuous_gaussianPDFReal_zero_one.comp
      ((continuous_snd.sub continuous_const).div_const ε)))
  have hZ_e (x : ι₁ ⊕ ι₂ → ℝ) :
      (Z₁ (e x), Z₂ (e x)) = (∑ k : ι₁ ⊕ ι₂, V k * x k, ∑ k : ι₁ ⊕ ι₂, W k * x k) := by
    change (Z₁ (fun a ↦ x (Sum.inl a), fun b ↦ x (Sum.inr b)),
      Z₂ (fun a ↦ x (Sum.inl a), fun b ↦ x (Sum.inr b))) = _
    ext <;> simp only [Z₁, Z₂, Fintype.sum_sum_type, V, W, Sum.elim_inl, Sum.elim_inr,
      Finset.mul_sum] <;>
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hmap := map_pair_linear_pi_gaussianReal V W hV_sq hW_sq
  simp only [hVW_ip] at hmap
  calc ∫ p, g (Z₁ p, Z₂ p) ∂(μ₁.prod μ₂)
      = ∫ x, g (Z₁ (e x), Z₂ (e x)) ∂μsum :=
        ((measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1)).integral_comp'
          (g := fun p ↦ g (Z₁ p, Z₂ p))).symm
    _ = ∫ x, g (∑ k : ι₁ ⊕ ι₂, V k * x k, ∑ k : ι₁ ⊕ ι₂, W k * x k) ∂μsum := by simp_rw [hZ_e]
    _ = ∫ q, g q ∂(μsum.map fun x ↦ (∑ k : ι₁ ⊕ ι₂, V k * x k, ∑ k : ι₁ ⊕ ι₂, W k * x k)) :=
        (integral_map (by fun_prop) hg_cont.aestronglyMeasurable).symm
    _ = ∫ q, g q ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) := by rw [hmap]
    _ = ∫ p : ℝ × ℝ, g (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        integral_map (by fun_prop) hg_cont.aestronglyMeasurable
    _ = (2 * Real.pi * Real.sqrt ((1 + ε ^ 2) ^ 2 - ρ ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρ)) := integral_bivariate_smoothing_std hρ hε u

end BivariateSmoothing

/-! ### 2. Smooth interpolation and Berman comparison on product Gaussian spaces -/

section ProductBerman

private def bcStep (ε x : ℝ) : ℝ := gaussianQ (x / ε)

private def bcStepDeriv (ε x : ℝ) : ℝ := -(ε⁻¹ * gaussianPDFReal 0 1 (x / ε))

private def bcStepDeriv₂ (ε x : ℝ) : ℝ := (x / ε ^ 3) * gaussianPDFReal 0 1 (x / ε)

private lemma bcStep_nonneg (ε x : ℝ) : 0 ≤ bcStep ε x := (gaussianQ_pos (x / ε)).le

private lemma bcStep_le_one (ε x : ℝ) : bcStep ε x ≤ 1 := (gaussianQ_lt_one (x / ε)).le

private lemma abs_bcStepDeriv_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |bcStepDeriv ε x| ≤ ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [bcStepDeriv, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hε),
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (x / ε))]
  exact mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le (x / ε)) (inv_nonneg.mpr hε.le)

private lemma abs_bcStepDeriv₂_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |bcStepDeriv₂ ε x| ≤ (ε ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [bcStepDeriv₂, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (x / ε))]
  have hrew : |x / ε ^ 3| = (ε ^ 2)⁻¹ * |x / ε| := by
    rw [abs_div, abs_div, abs_of_pos (pow_pos hε 3), abs_of_pos hε]; field_simp [hε.ne']
  have habs_pdf (u : ℝ) : |u| * gaussianPDFReal 0 1 u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hu : |u| ≤ Real.exp (u ^ 2 / 2) :=
      (show |u| ≤ u ^ 2 / 2 + 1 by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]).trans
        (Real.add_one_le_exp _)
    have hmul : |u| * Real.exp (-u ^ 2 / 2) ≤ 1 := by
      rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
        (mul_inv_cancel₀ (Real.exp_pos _).ne')
    rw [← mul_assoc, mul_comm |u|, mul_assoc]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hmul
  rw [hrew, mul_assoc]
  exact mul_le_mul_of_nonneg_left (habs_pdf (x / ε)) (inv_nonneg.mpr (sq_nonneg ε))

private def bcProd {I : Type*} [Fintype I] (ε u : ℝ) (z : I → ℝ) : ℝ :=
  ∏ i : I, bcStep ε (z i - u)

private def bcProdDeriv {I : Type*} [Fintype I] [DecidableEq I]
    (ε u : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  bcStepDeriv ε (z i - u) * ∏ k ∈ Finset.univ.erase i, bcStep ε (z k - u)

private def bcProdDeriv₂ {I : Type*} [Fintype I] [DecidableEq I]
    (ε u : ℝ) (z : I → ℝ) (i j : I) : ℝ :=
  if i = j then
    bcStepDeriv₂ ε (z i - u) * ∏ k ∈ Finset.univ.erase i, bcStep ε (z k - u)
  else
    bcStepDeriv ε (z i - u) * bcStepDeriv ε (z j - u) *
      ∏ k ∈ (Finset.univ.erase i).erase j, bcStep ε (z k - u)

private def bcProdBound₂ (ε : ℝ) : ℝ :=
  max ((ε ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ((ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2)

private lemma prod_bcStep_nonneg {I : Type*} (s : Finset I) (ε u : ℝ) (z : I → ℝ) :
    0 ≤ ∏ k ∈ s, bcStep ε (z k - u) :=
  Finset.prod_nonneg fun k _ ↦ bcStep_nonneg ε (z k - u)

private lemma prod_bcStep_le_one {I : Type*} (s : Finset I) (ε u : ℝ) (z : I → ℝ) :
    ∏ k ∈ s, bcStep ε (z k - u) ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ bcStep_nonneg ε (z k - u)) (fun k _ ↦ bcStep_le_one ε (z k - u))

private lemma abs_bcProdDeriv_le {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) (z : I → ℝ) (i : I) :
    |bcProdDeriv ε u z i| ≤ ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [bcProdDeriv, abs_mul, abs_of_nonneg (prod_bcStep_nonneg _ ε u z)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (prod_bcStep_le_one _ ε u z)).trans
    (abs_bcStepDeriv_le hε _)

private lemma abs_bcProdDeriv₂_le {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) (z : I → ℝ) (i j : I) :
    |bcProdDeriv₂ ε u z i j| ≤ bcProdBound₂ ε := by
  rw [bcProdDeriv₂]
  split_ifs with hij
  · rw [abs_mul, abs_of_nonneg (prod_bcStep_nonneg _ ε u z)]
    exact ((mul_le_of_le_one_right (abs_nonneg _) (prod_bcStep_le_one _ ε u z)).trans
      (abs_bcStepDeriv₂_le hε _)).trans (le_max_left _ _)
  · rw [abs_mul, abs_mul, abs_of_nonneg (prod_bcStep_nonneg _ ε u z)]
    have hprod : |bcStepDeriv ε (z i - u)| * |bcStepDeriv ε (z j - u)| ≤
        (ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 := by
      rw [sq]
      exact mul_le_mul (abs_bcStepDeriv_le hε _) (abs_bcStepDeriv_le hε _) (abs_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hε.le) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (prod_bcStep_le_one _ ε u z)).trans hprod).trans (le_max_right _ _)

private lemma abs_bcProdDeriv₂_le_pair {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) (z : I → ℝ) {i j : I} (hij : i ≠ j) :
    |bcProdDeriv₂ ε u z i j| ≤
      (ε⁻¹ * gaussianPDFReal 0 1 ((z i - u) / ε)) *
        (ε⁻¹ * gaussianPDFReal 0 1 ((z j - u) / ε)) := by
  simp only [bcProdDeriv₂, hij, ↓reduceIte, bcStepDeriv, neg_mul_neg]
  have h1 : 0 ≤ (ε⁻¹ * gaussianPDFReal 0 1 ((z i - u) / ε)) *
      (ε⁻¹ * gaussianPDFReal 0 1 ((z j - u) / ε)) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (gaussianPDFReal_nonneg 0 1 _))
      (mul_nonneg (inv_nonneg.mpr hε.le) (gaussianPDFReal_nonneg 0 1 _))
  rw [abs_of_nonneg (mul_nonneg h1 (prod_bcStep_nonneg _ ε u z))]
  exact mul_le_of_le_one_right h1 (prod_bcStep_le_one _ ε u z)

private lemma hasDerivAt_bcProd {I : Type*} [Fintype I] [DecidableEq I]
    (ε u : ℝ) {z : ℝ → I → ℝ} {z' : I → ℝ} {t₀ : ℝ}
    (hz : ∀ i : I, HasDerivAt (fun t ↦ z t i) (z' i) t₀) :
    HasDerivAt (fun t ↦ bcProd ε u (z t))
      (∑ i : I, bcProdDeriv ε u (z t₀) i * z' i) t₀ := by
  dsimp only [bcProd]
  have hstep (x : ℝ) : HasDerivAt (bcStep ε) (bcStepDeriv ε x) x :=
    ((hasDerivAt_gaussianQ (x / ε)).comp x ((hasDerivAt_id x).div_const ε)).congr_deriv
      (by dsimp only [bcStepDeriv]; rw [one_div]; ring)
  have hfac (i : I) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t ↦ bcStep ε (z t i - u)) (bcStepDeriv ε (z t₀ i - u) * z' i) t₀ :=
    HasDerivAt.comp (h₂ := bcStep ε) t₀ (hstep (z t₀ i - u)) ((hz i).sub_const u)
  convert HasDerivAt.fun_finsetProd hfac using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [bcProdDeriv, smul_eq_mul]; ring

private lemma hasDerivAt_bcProdDeriv {I : Type*} [Fintype I] [DecidableEq I]
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) {z : ℝ → I → ℝ} {z' : I → ℝ} {t₀ : ℝ}
    (hz : ∀ i : I, HasDerivAt (fun t ↦ z t i) (z' i) t₀) (i : I) :
    HasDerivAt (fun t ↦ bcProdDeriv ε u (z t) i)
      (∑ j : I, bcProdDeriv₂ ε u (z t₀) i j * z' j) t₀ := by
  dsimp only [bcProdDeriv]
  have hstep (x : ℝ) : HasDerivAt (bcStep ε) (bcStepDeriv ε x) x :=
    ((hasDerivAt_gaussianQ (x / ε)).comp x ((hasDerivAt_id x).div_const ε)).congr_deriv
      (by dsimp only [bcStepDeriv]; rw [one_div]; ring)
  have hstepD (x : ℝ) : HasDerivAt (bcStepDeriv ε) (bcStepDeriv₂ ε x) x := by
    have h2 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (x / ε)).comp x
      ((hasDerivAt_id x).div_const ε)
    exact ((h2.const_mul ε⁻¹).neg).congr_deriv (by
      dsimp only [bcStepDeriv₂]; simp only [NNReal.coe_one, sub_zero, div_one, one_div]
      field_simp [hε.ne'])
  have h1 : HasDerivAt (fun t ↦ bcStepDeriv ε (z t i - u))
      (bcStepDeriv₂ ε (z t₀ i - u) * z' i) t₀ :=
    HasDerivAt.comp (h₂ := bcStepDeriv ε) t₀
      (hstepD (z t₀ i - u)) ((hz i).sub_const u)
  have h2 : HasDerivAt (fun t ↦ ∏ k ∈ Finset.univ.erase i, bcStep ε (z t k - u))
      (∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, bcStep ε (z t₀ k - u)) •
          (bcStepDeriv ε (z t₀ j - u) * z' j)) t₀ :=
    HasDerivAt.fun_finsetProd fun j _ ↦
      HasDerivAt.comp (h₂ := bcStep ε) t₀ (hstep (z t₀ j - u)) ((hz j).sub_const u)
  convert h1.fun_mul h2 using 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp only [bcProdDeriv₂, ↓reduceIte]; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [bcProdDeriv₂, hij, ↓reduceIte, smul_eq_mul]; ring

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp_of_integrable
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by rw [abs_mul]))

private lemma continuous_bcProd {I α : Type*} [Fintype I] [TopologicalSpace α]
    (ε u : ℝ) {f : α → I → ℝ} (hf : ∀ i, Continuous (fun x ↦ f x i)) :
    Continuous (fun x ↦ bcProd ε u (f x)) :=
  continuous_finsetProd Finset.univ fun i _ ↦
    (continuous_gaussianQ.comp (continuous_id.div_const ε)).comp ((hf i).sub continuous_const)

private lemma continuous_bcProdDeriv {I α : Type*} [Fintype I] [DecidableEq I]
    [TopologicalSpace α] (ε u : ℝ) {f : α → I → ℝ}
    (hf : ∀ i, Continuous (fun x ↦ f x i)) (i : I) :
    Continuous (fun x ↦ bcProdDeriv ε u (f x) i) :=
  (((continuous_const.mul
      (continuous_gaussianPDFReal_zero_one.comp (continuous_id.div_const ε))).neg).comp
    ((hf i).sub continuous_const)).mul
    (continuous_finsetProd (Finset.univ.erase i) fun k _ ↦
      (continuous_gaussianQ.comp (continuous_id.div_const ε)).comp ((hf k).sub continuous_const))

private lemma continuous_bcProdDeriv₂ {I α : Type*} [Fintype I] [DecidableEq I]
    [TopologicalSpace α] (ε u : ℝ) {f : α → I → ℝ}
    (hf : ∀ i, Continuous (fun x ↦ f x i)) (i j : I) :
    Continuous (fun x ↦ bcProdDeriv₂ ε u (f x) i j) := by
  have hc0 : Continuous (bcStep ε) := continuous_gaussianQ.comp (continuous_id.div_const ε)
  have hc1 : Continuous (bcStepDeriv ε) :=
    (continuous_const.mul
      (continuous_gaussianPDFReal_zero_one.comp (continuous_id.div_const ε))).neg
  have hc2 : Continuous (bcStepDeriv₂ ε) :=
    (continuous_id.div_const (ε ^ 3)).mul
      (continuous_gaussianPDFReal_zero_one.comp (continuous_id.div_const ε))
  by_cases hij : i = j
  · subst hij
    rw [show (fun x ↦ bcProdDeriv₂ ε u (f x) i i) = fun x ↦
        bcStepDeriv₂ ε (f x i - u) * ∏ k ∈ Finset.univ.erase i, bcStep ε (f x k - u) from
      funext fun _ ↦ by simp [bcProdDeriv₂]]
    exact (hc2.comp ((hf i).sub continuous_const)).mul
      (continuous_finsetProd _ fun k _ ↦ hc0.comp ((hf k).sub continuous_const))
  · rw [show (fun x ↦ bcProdDeriv₂ ε u (f x) i j) = fun x ↦
        bcStepDeriv ε (f x i - u) * bcStepDeriv ε (f x j - u) *
          ∏ k ∈ (Finset.univ.erase i).erase j, bcStep ε (f x k - u) from
      funext fun _ ↦ by simp [bcProdDeriv₂, hij]]
    exact ((hc1.comp ((hf i).sub continuous_const)).mul
      (hc1.comp ((hf j).sub continuous_const))).mul
      (continuous_finsetProd _ fun k _ ↦ hc0.comp ((hf k).sub continuous_const))

private lemma integral_bcProd_ibp_factor {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) (C : I → ι → ℝ) (y : I → ℝ) (s : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let W : (ι → ℝ) → I → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    ∫ g, (∑ i : I, ∑ a : ι, C i a * (g a * bcProdDeriv ε u (W g) i)) ∂μ =
      ∫ g, s * ∑ i : I, ∑ j : I,
        (∑ a : ι, C i a * C j a) * bcProdDeriv₂ ε u (W g) i j ∂μ := by
  classical
  intro μ W
  have hW_cont (j : I) : Continuous (fun g : ι → ℝ ↦ W g j) := by dsimp [W]; fun_prop
  have hD_cont (i : I) : Continuous (fun g : ι → ℝ ↦ bcProdDeriv ε u (W g) i) :=
    continuous_bcProdDeriv ε u hW_cont i
  have hD2_cont (i j : I) : Continuous (fun g : ι → ℝ ↦ bcProdDeriv₂ ε u (W g) i j) :=
    continuous_bcProdDeriv₂ ε u hW_cont i j
  have hLHS_int (i : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i a * (g a * bcProdDeriv ε u (W g) i)) μ :=
    (((integrable_abs_eval_pi_gaussianReal a).const_mul
        (ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)).mono'
      ((continuous_apply a).mul (hD_cont i)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, mul_comm (ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)]
        exact mul_le_mul_of_nonneg_left (abs_bcProdDeriv_le hε _ _ _) (abs_nonneg _))).const_mul _
  have hRHS_int (i j : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ bcProdDeriv₂ ε u (W g) i j * (s * C j a)) μ :=
    (integrable_const (bcProdBound₂ ε * |s * C j a|)).mono'
      ((hD2_cont i j).mul continuous_const).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_bcProdDeriv₂_le hε _ _ _ _) (abs_nonneg _))
  have hIBP (i : I) (a : ι) :
      ∫ g, g a * bcProdDeriv ε u (W g) i ∂μ =
        ∫ g, ∑ j : I, bcProdDeriv₂ ε u (W g) i j * (s * C j a) ∂μ := by
    refine TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
      (B := ∑ j : I, bcProdBound₂ ε * |s * C j a|)
      (hD_cont i)
      (continuous_finsetSum Finset.univ fun j _ ↦ (hD2_cont i j).mul continuous_const)
      (fun g ↦ abs_bcProdDeriv_le hε _ _ _)
      (fun g ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_bcProdDeriv₂_le hε _ _ _ _) (abs_nonneg _)))
      (fun g t ↦ hasDerivAt_bcProdDeriv hε u (fun j ↦ ?_) i)
    have hdecomp (v : ℝ) : ∑ a' : ι, C j a' * Function.update g a v a' =
        C j a * v + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
    have hsum : HasDerivAt (fun v ↦ ∑ a' : ι, C j a' * Function.update g a v a') (C j a) t := by
      simp_rw [hdecomp]
      simpa using ((hasDerivAt_id t).const_mul (C j a)).add_const
        (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
    exact (hsum.const_mul s).add_const (y j)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hLHS_int i a]
  calc ∑ i : I, ∫ g, ∑ a : ι, C i a * (g a * bcProdDeriv ε u (W g) i) ∂μ
      = ∑ i : I, ∑ a : ι,
          ∫ g, C i a * ∑ j : I, bcProdDeriv₂ ε u (W g) i j * (s * C j a) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hLHS_int i a]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [integral_const_mul, hIBP i a, ← integral_const_mul]
    _ = ∫ g, ∑ i : I, ∑ a : ι,
          C i a * ∑ j : I, bcProdDeriv₂ ε u (W g) i j * (s * C j a) ∂μ := by
        have hterm (i : I) (a : ι) : Integrable (fun g ↦
            C i a * ∑ j : I, bcProdDeriv₂ ε u (W g) i j * (s * C j a)) μ :=
          (integrable_finsetSum Finset.univ fun j _ ↦ hRHS_int i j a).const_mul _
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hterm i a]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ hterm i a).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring)

/-- Quantitative smooth comparison inequality for `bcProd ε u` along the trigonometric Gaussian
interpolation. -/
private lemma abs_integral_bcProd_sub_le {I ι₁ ι₂ : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvarA : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = 1)
    (hvarB : ∀ i : I, ∑ b : ι₂, B i b ^ 2 = 1)
    (hsep : ∀ i j : I, i ≠ j →
      (∑ a : ι₁, A i a * A j a) ≠ (∑ b : ι₂, B i b * B j b) →
      max |∑ a : ι₁, A i a * A j a| |∑ b : ι₂, B i b * B j b| < 1)
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |∫ g, bcProd ε u (fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) -
      ∫ h, bcProd ε u (fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)| ≤
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |(∑ b : ι₂, B i b * B j b) - (∑ a : ι₁, A i a * A j a)| *
          (Real.sqrt (1 - (max |∑ a : ι₁, A i a * A j a| |∑ b : ι₂, B i b * B j b|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + ε ^ 2 +
            max |∑ a : ι₁, A i a * A j a| |∑ b : ι₂, B i b * B j b|)) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let covU : I → I → ℝ := fun i j ↦ ∑ a : ι₁, A i a * A j a
  let covV : I → I → ℝ := fun i j ↦ ∑ b : ι₂, B i b * B j b
  let ρmax : I → I → ℝ := fun i j ↦ max |covU i j| |covV i j|
  let X : I → (ι₁ → ℝ) → ℝ := fun i g ↦ ∑ a : ι₁, A i a * g a
  let Y : I → (ι₂ → ℝ) → ℝ := fun i h ↦ ∑ b : ι₂, B i b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → ℝ :=
    fun θ p i ↦ Real.cos θ * X i p.1 + Real.sin θ * Y i p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, bcProd ε u (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ Z θ p i) := by dsimp [Z, X, Y]; fun_prop
  have hP_cont (θ : ℝ) : Continuous (fun p ↦ bcProd ε u (Z θ p)) :=
    continuous_bcProd ε u (hZ_cont θ)
  have hD_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ bcProdDeriv ε u (Z θ p) i) :=
    continuous_bcProdDeriv ε u (hZ_cont θ) i
  have hD2_cont (θ : ℝ) (i j : I) : Continuous (fun p ↦ bcProdDeriv₂ ε u (Z θ p) i j) :=
    continuous_bcProdDeriv₂ ε u (hZ_cont θ) i j
  have hP_int (θ : ℝ) : Integrable (fun p ↦ bcProd ε u (Z θ p)) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' (hP_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      dsimp only [bcProd]
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_bcStep_nonneg _ ε u _)]
      exact prod_bcStep_le_one _ ε u _)
  let C₁ : ℝ := ε⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
  have hC₁_nonneg : 0 ≤ C₁ :=
    mul_nonneg (inv_nonneg.mpr hε.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      C₁ * ∑ i : I, (|X i p.1| + |Y i p.2|)) (μ₁.prod μ₂) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_abs_linear_pi_gaussianReal (A i)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal (B i)).comp_snd (μ := μ₁))).const_mul C₁
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, bcProdDeriv ε u (Z θ p) i * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (hD_cont θ i).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hP_cont t).aestronglyMeasurable)
      (hP_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_bcProd ε u fun i ↦
        ((Real.hasDerivAt_cos t).mul_const (X i p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i p.2)))).2
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have hcomb : |-Real.sin t * X i p.1 + Real.cos t * Y i p.2| ≤ |X i p.1| + |Y i p.2| :=
      calc _ ≤ |-Real.sin t| * |X i p.1| + |Real.cos t| * |Y i p.2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ 1 * |X i p.1| + 1 * |Y i p.2| := by
            gcongr; · rw [abs_neg]; exact Real.abs_sin_le_one t
            · exact Real.abs_cos_le_one t
        _ = |X i p.1| + |Y i p.2| := by ring
    exact mul_le_mul (abs_bcProdDeriv_le hε _ _ _) hcomb (abs_nonneg _) hC₁_nonneg
  let K : ℝ := (1 / (2 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
    |covV i j - covU i j| * (Real.sqrt (1 - ρmax i j ^ 2))⁻¹ *
      Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρmax i j))
  have hderiv_bound (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
      |deriv φ θ| ≤ K * (Real.sin θ * Real.cos θ) := by
    rw [(hderiv_φ θ).deriv]
    have hquad_int (d : I → I → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          d i j * bcProdDeriv₂ ε u (Z θ p) i j) (μ₁.prod μ₂) := by
      refine (integrable_const (|Real.sin θ * Real.cos θ| *
          ∑ i : I, ∑ j : I, |d i j| * bcProdBound₂ ε)).mono'
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (hD2_cont θ i j))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_bcProdDeriv₂_le hε _ _ _ _) (abs_nonneg _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * bcProdDeriv ε u (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        ((((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)).const_mul C₁).mono'
          (((continuous_apply b).comp continuous_snd).mul (hD_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
            exact mul_le_mul_of_nonneg_left (abs_bcProdDeriv_le hε _ _ _)
              (abs_nonneg _))).const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * bcProdDeriv ε u (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        ((((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)).const_mul C₁).mono'
          (((continuous_apply a).comp continuous_fst).mul (hD_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
            exact mul_le_mul_of_nonneg_left (abs_bcProdDeriv_le hε _ _ _)
              (abs_nonneg _))).const_mul _
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * bcProdDeriv ε u (Z θ p) i)) -
        Real.sin θ * ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * bcProdDeriv ε u (Z θ p) i) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ b : ι₂,
          B i b * (p.2 b * bcProdDeriv ε u (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          covV i j * bcProdDeriv₂ ε u (Z θ p) i j ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul, integral_prod _ (hquad_int covV)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_bcProd_ibp_factor hε u B (fun j ↦ Real.cos θ * X j g) (Real.sin θ)
      have hZeq (h : ι₂ → ℝ) :
          (fun j ↦ Real.sin θ * (∑ b : ι₂, B j b * h b) + Real.cos θ * X j g) = Z θ (g, h) := by
        funext j; simp [Z, Y, add_comm]
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ a : ι₁,
          A i a * (p.1 a * bcProdDeriv ε u (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          covU i j * bcProdDeriv₂ ε u (Z θ p) i j ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hquad_int covU)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_bcProd_ibp_factor hε u A (fun j ↦ Real.sin θ * Y j h) (Real.cos θ)
      have hZeq (g : ι₁ → ℝ) :
          (fun j ↦ Real.cos θ * (∑ a : ι₁, A j a * g a) + Real.sin θ * Y j h) = Z θ (g, h) := rfl
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hD2_int (i j : I) :
        Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ bcProdDeriv₂ ε u (Z θ p) i j) (μ₁.prod μ₂) :=
      (integrable_const (bcProdBound₂ ε)).mono' (hD2_cont θ i j).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact abs_bcProdDeriv₂_le hε _ _ _ _)
    have hF'_int_eq :
        ∫ p, F' θ p ∂(μ₁.prod μ₂) =
          Real.sin θ * Real.cos θ * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
            (covV i j - covU i j) * ∫ p, bcProdDeriv₂ ε u (Z θ p) i j ∂(μ₁.prod μ₂) := by
      simp_rw [hF'_eq]
      rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
        integral_const_mul, integral_const_mul, hY_part, hX_part,
        ← integral_sub (hquad_int covV) (hquad_int covU)]
      have hsub_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
          Real.sin θ * Real.cos θ * (∑ i : I, ∑ j : I, covV i j * bcProdDeriv₂ ε u (Z θ p) i j) -
            Real.sin θ * Real.cos θ *
              (∑ i : I, ∑ j : I, covU i j * bcProdDeriv₂ ε u (Z θ p) i j) =
          Real.sin θ * Real.cos θ * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
            (covV i j - covU i j) * bcProdDeriv₂ ε u (Z θ p) i j := by
        rw [← mul_sub]; congr 1; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hdiag : covV i i * bcProdDeriv₂ ε u (Z θ p) i i -
            covU i i * bcProdDeriv₂ ε u (Z θ p) i i = 0 := by
          have h1 : covU i i = 1 := by simpa only [covU, sq] using hvarA i
          have h2 : covV i i = 1 := by simpa only [covV, sq] using hvarB i
          rw [h1, h2, sub_self]
        rw [hdiag, zero_add]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hsub_eq]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hD2_int i j).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hD2_int i j).const_mul _]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    rw [hF'_int_eq]
    have hsc : 0 ≤ Real.sin θ * Real.cos θ := mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [abs_mul, abs_of_nonneg hsc, mul_comm K]
    refine mul_le_mul_of_nonneg_left ?_ hsc
    dsimp only [K]; rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    by_cases hdiff : covU i j = covV i j
    · rw [hdiff, sub_self, zero_mul, abs_zero, zero_mul, zero_mul, mul_zero]
    · have hρmax_lt : ρmax i j < 1 := hsep i j hij hdiff
      set ρθ : ℝ := Real.cos θ ^ 2 * covU i j + Real.sin θ ^ 2 * covV i j
      have hρθ_le : |ρθ| ≤ ρmax i j := by
        calc |ρθ| ≤ |Real.cos θ ^ 2 * covU i j| + |Real.sin θ ^ 2 * covV i j| := abs_add_le _ _
          _ = Real.cos θ ^ 2 * |covU i j| + Real.sin θ ^ 2 * |covV i j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ)),
                abs_of_nonneg (sq_nonneg (Real.sin θ))]
          _ ≤ Real.cos θ ^ 2 * ρmax i j + Real.sin θ ^ 2 * ρmax i j := by
              gcongr; · exact le_max_left _ _
              · exact le_max_right _ _
          _ = ρmax i j := by linear_combination ρmax i j * Real.cos_sq_add_sin_sq θ
      have hρθ_lt : |ρθ| < 1 := hρθ_le.trans_lt hρmax_lt
      have hpair_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          (ε⁻¹ * gaussianPDFReal 0 1 ((Z θ p i - u) / ε)) *
            (ε⁻¹ * gaussianPDFReal 0 1 ((Z θ p j - u) / ε))) (μ₁.prod μ₂) :=
        integrable_bivariate_pdf_comp (hZ_cont θ i) (hZ_cont θ j) hε u
      have hpair_eq := integral_bivariate_smoothing_interp (A i) (A j) (B i) (B j)
        (hvarA i) (hvarA j) (hvarB i) (hvarB j) θ hε u hρθ_lt
      have hD2_bound :
          |∫ p, bcProdDeriv₂ ε u (Z θ p) i j ∂(μ₁.prod μ₂)| ≤
            (2 * Real.pi)⁻¹ * (Real.sqrt (1 - ρmax i j ^ 2))⁻¹ *
              Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρmax i j)) := by
        refine (abs_integral_le_integral_abs.trans
          (integral_mono (hD2_int i j).abs hpair_int fun p ↦
            abs_bcProdDeriv₂_le_pair hε u (Z θ p) hij)).trans ?_
        rw [hpair_eq, mul_inv]
        have hρmax_nn : 0 ≤ ρmax i j := (abs_nonneg _).trans (le_max_left _ _)
        have hsq_le : ρθ ^ 2 ≤ ρmax i j ^ 2 := by
          have := mul_self_le_mul_self (abs_nonneg ρθ) hρθ_le
          rwa [← sq, ← sq, sq_abs] at this
        have h1m_pos : 0 < 1 - ρmax i j ^ 2 := by
          have := mul_self_lt_mul_self hρmax_nn hρmax_lt
          linarith [show ρmax i j * ρmax i j = ρmax i j ^ 2 by ring]
        have hinv_le : (Real.sqrt ((1 + ε ^ 2) ^ 2 - ρθ ^ 2))⁻¹ ≤
            (Real.sqrt (1 - ρmax i j ^ 2))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr h1m_pos) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε]))
        have h1ρθ_pos : 0 < 1 + ε ^ 2 + ρθ := by
          have := (abs_lt.mp hρθ_lt).1; nlinarith [sq_pos_of_pos hε]
        have hexp_le : Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρθ)) ≤
            Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρmax i j)) := by
          apply Real.exp_le_exp.mpr
          have hdiv : u ^ 2 / (1 + ε ^ 2 + ρmax i j) ≤ u ^ 2 / (1 + ε ^ 2 + ρθ) :=
            div_le_div_of_nonneg_left (sq_nonneg u) h1ρθ_pos
              (by linarith [(le_abs_self ρθ).trans hρθ_le])
          linarith [neg_div (1 + ε ^ 2 + ρθ) (u ^ 2), neg_div (1 + ε ^ 2 + ρmax i j) (u ^ 2)]
        have h2pi_inv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
        gcongr
      rw [abs_mul, one_div]
      calc |covV i j - covU i j| * |∫ p, bcProdDeriv₂ ε u (Z θ p) i j ∂(μ₁.prod μ₂)|
          ≤ |covV i j - covU i j| * ((2 * Real.pi)⁻¹ * (Real.sqrt (1 - ρmax i j ^ 2))⁻¹ *
              Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρmax i j))) :=
            mul_le_mul_of_nonneg_left hD2_bound (abs_nonneg _)
        _ = (2 * Real.pi)⁻¹ * (|covV i j - covU i j| * (Real.sqrt (1 - ρmax i j ^ 2))⁻¹ *
              Real.exp (-u ^ 2 / (1 + ε ^ 2 + ρmax i j))) := by ring
  let G : ℝ → ℝ := fun θ ↦ (K / 2) * Real.sin θ ^ 2
  have hG_deriv (θ : ℝ) : HasDerivAt G (K * (Real.sin θ * Real.cos θ)) θ :=
    (((Real.hasDerivAt_sin θ).pow 2).const_mul (K / 2)).congr_deriv (by simp; ring)
  have hbound_side (s : ℝ) (hs : s = 1 ∨ s = -1) : s * (φ (Real.pi / 2) - φ 0) ≤ K / 2 := by
    have hD (θ : ℝ) := (hG_deriv θ).fun_sub ((hderiv_φ θ).const_mul s)
    have hmono : MonotoneOn (fun θ ↦ G θ - s * φ θ) (Set.Icc 0 (Real.pi / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
        (fun θ _ ↦ (hD θ).continuousAt.continuousWithinAt)
        (fun θ _ ↦ (hD θ).differentiableAt.differentiableWithinAt)
        fun θ hθ ↦ by
          rw [(hD θ).deriv, ← (hderiv_φ θ).deriv]
          have hb := abs_le.mp (hderiv_bound θ (interior_subset hθ))
          rcases hs with rfl | rfl <;> linarith
    have hle := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
    simp only [G, Real.sin_zero, zero_pow two_ne_zero, mul_zero, Real.sin_pi_div_two, one_pow,
      mul_one] at hle
    linarith
  have habs_φ : |φ 0 - φ (Real.pi / 2)| ≤ K / 2 := by
    rw [abs_sub_comm]
    exact abs_le.mpr ⟨by linarith [hbound_side (-1) (Or.inr rfl)],
      by linarith [hbound_side 1 (Or.inl rfl)]⟩
  have hφ0 : φ 0 = ∫ g, bcProd ε u (fun i ↦ X i g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hP_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, bcProd ε u (fun i ↦ Y i h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hP_int (Real.pi / 2))]; simp [integral_const]
  rw [hφ0, hφpi] at habs_φ
  refine habs_φ.trans_eq ?_; dsimp only [K, covU, covV, ρmax]; ring

private def bcStepLim (u : ℝ) : ℝ := if u < 0 then 1 else if u = 0 then 1 / 2 else 0

private lemma bcStepLim_nonneg (u : ℝ) : 0 ≤ bcStepLim u := by
  dsimp only [bcStepLim]; split_ifs <;> norm_num

private lemma bcStepLim_le_one (u : ℝ) : bcStepLim u ≤ 1 := by
  dsimp only [bcStepLim]; split_ifs <;> norm_num

private lemma tendsto_integral_bcProd_inv_succ {I ι : Type*} [Fintype I] [Fintype ι]
    (C : I → ι → ℝ) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ g, bcProd (((n : ℝ) + 1)⁻¹) u (fun i ↦ ∑ a : ι, C i a * g a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) atTop
      (𝓝 (∫ g, (∏ i : I, bcStepLim ((∑ a : ι, C i a * g a) - u))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1))) := by
  have hstep (x : ℝ) :
      Tendsto (fun n : ℕ ↦ bcStep (((n : ℝ) + 1)⁻¹) x) atTop (𝓝 (bcStepLim x)) := by
    have hrew (n : ℕ) : bcStep (((n : ℝ) + 1)⁻¹) x = gaussianQ (((n : ℝ) + 1) * x) := by
      simp only [bcStep, div_inv_eq_mul, mul_comm]
    simp_rw [hrew]
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [bcStepLim, hx, ↓reduceIte]
      exact tendsto_gaussianQ_atBot.comp (hnat.atTop_mul_const_of_neg hx)
    · simp only [bcStepLim, lt_irrefl, ↓reduceIte, mul_zero, gaussianQ_zero]
      exact tendsto_const_nhds
    · simp only [bcStepLim, not_lt.mpr hx.le, hx.ne', ↓reduceIte]
      exact tendsto_gaussianQ_atTop.comp (hnat.atTop_mul_const hx)
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun _ ↦ (continuous_bcProd _ u fun _ ↦ by fun_prop).aestronglyMeasurable)
    (integrable_const 1)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      dsimp only [bcProd]
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_bcStep_nonneg _ _ _ _)]
      exact prod_bcStep_le_one _ _ _ _)
    (ae_of_all _ fun g ↦ tendsto_finsetProd Finset.univ fun i _ ↦ hstep _)

private lemma measureReal_forall_lt_eq_forall_le_pi {I ι : Type*} [Finite I] [Fintype ι]
    (C : I → ι → ℝ) (hvar : ∀ i : I, ∑ a : ι, C i a ^ 2 = 1) (u : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    μ.real {g | ∀ i : I, ∑ a : ι, C i a * g a < u} =
      μ.real {g | ∀ i : I, ∑ a : ι, C i a * g a ≤ u} := by
  intro μ
  refine measureReal_congr ?_
  have hzero (i : I) : μ {g | ∑ a : ι, C i a * g a = u} = 0 := by
    have hmap : μ.map (fun g : ι → ℝ ↦ ∑ a : ι, C i a * g a) = gaussianReal 0 1 := by
      have hpair := map_pair_linear_pi_gaussianReal (C i) (C i) (hvar i) (hvar i)
      have h1 := congrArg (Measure.map Prod.fst) hpair
      rw [Measure.map_map measurable_fst (by fun_prop),
        Measure.map_map measurable_fst (by fun_prop)] at h1
      change μ.map (fun g ↦ ∑ a : ι, C i a * g a) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst at h1
      simpa [Measure.map_fst_prod] using h1
    have hpre : {g : ι → ℝ | ∑ a : ι, C i a * g a = u} =
        (fun g : ι → ℝ ↦ ∑ a : ι, C i a * g a) ⁻¹' ({u} : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton u), hmap]
    exact (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton u
  have hae : ∀ᵐ g ∂μ, ∀ i : I, ∑ a : ι, C i a * g a ≠ u := by
    rw [ae_iff]
    refine measure_mono_null (fun g hg ↦ ?_) (measure_iUnion_null hzero)
    push Not at hg; obtain ⟨i, hi⟩ := hg; exact mem_iUnion.mpr ⟨i, hi⟩
  filter_upwards [hae] with g hg
  exact forall_congr' fun i ↦ lt_iff_le_and_ne.trans (and_iff_left (hg i))

private lemma integral_bcStepLim_eq_measureReal_le {I ι : Type*} [Fintype I] [Fintype ι]
    (C : I → ι → ℝ) (hvar : ∀ i : I, ∑ a : ι, C i a ^ 2 = 1) (u : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    ∫ g, (∏ i : I, bcStepLim ((∑ a : ι, C i a * g a) - u)) ∂μ =
      μ.real {g | ∀ i : I, ∑ a : ι, C i a * g a ≤ u} := by
  intro μ
  have hmeas : Measurable bcStepLim :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const)
  have hint : Integrable (fun g : ι → ℝ ↦ ∏ i : I, bcStepLim ((∑ a : ι, C i a * g a) - u)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Finset.measurable_prod Finset.univ fun i _ ↦
        hmeas.comp ((by fun_prop : Continuous fun g : ι → ℝ ↦
          ∑ a : ι, C i a * g a).measurable.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ bcStepLim_nonneg _)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ bcStepLim_nonneg _) (fun _ _ ↦ bcStepLim_le_one _))
  have hs₁ : MeasurableSet {g : ι → ℝ | ∀ i : I, ∑ a : ι, C i a * g a < u} := by
    rw [show {g : ι → ℝ | ∀ i : I, ∑ a : ι, C i a * g a < u} =
      ⋂ i : I, {g | ∑ a : ι, C i a * g a < u} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hs₂ : MeasurableSet {g : ι → ℝ | ∀ i : I, ∑ a : ι, C i a * g a ≤ u} := by
    rw [show {g : ι → ℝ | ∀ i : I, ∑ a : ι, C i a * g a ≤ u} =
      ⋂ i : I, {g | ∑ a : ι, C i a * g a ≤ u} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hlow : μ.real {g | ∀ i : I, ∑ a : ι, C i a * g a < u} ≤
      ∫ g, (∏ i : I, bcStepLim ((∑ a : ι, C i a * g a) - u)) ∂μ := by
    rw [← integral_indicator_one hs₁]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hs₁) hint fun g ↦ ?_
    by_cases hg : ∀ i : I, ∑ a : ι, C i a * g a < u
    · rw [Set.indicator_of_mem hg, Finset.prod_eq_one fun i _ ↦ by
        simp only [bcStepLim, sub_neg.mpr (hg i), ↓reduceIte]]; rfl
    · rw [Set.indicator_of_notMem hg]; exact Finset.prod_nonneg fun _ _ ↦ bcStepLim_nonneg _
  have hhigh : ∫ g, (∏ i : I, bcStepLim ((∑ a : ι, C i a * g a) - u)) ∂μ ≤
      μ.real {g | ∀ i : I, ∑ a : ι, C i a * g a ≤ u} := by
    rw [← integral_indicator_one hs₂]
    refine integral_mono hint ((integrable_const (1 : ℝ)).indicator hs₂) fun g ↦ ?_
    by_cases hg : ∀ i : I, ∑ a : ι, C i a * g a ≤ u
    · rw [Set.indicator_of_mem hg]
      exact Finset.prod_le_one₀ (fun _ _ ↦ bcStepLim_nonneg _) (fun _ _ ↦ bcStepLim_le_one _)
    · rw [Set.indicator_of_notMem hg]; push Not at hg; obtain ⟨i₀, hi₀⟩ := hg
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        have hpos : 0 < (∑ a : ι, C i₀ a * g a) - u := sub_pos.mpr hi₀
        simp only [bcStepLim, not_lt.mpr hpos.le, hpos.ne', ↓reduceIte])]
  rw [measureReal_forall_lt_eq_forall_le_pi C hvar u] at hlow; exact le_antisymm hhigh hlow

/-- **Berman's normal comparison inequality for linear images of standard Gaussians.**
Let `A : I → ι₁ → ℝ` and `B : I → ι₂ → ℝ` have unit row squared norms (`∑ a, A i a ^ 2 = 1`,
`∑ b, B i b ^ 2 = 1`), with covariance entries `ΣU i j = ∑ a, A i a * A j a` and
`ΣV i j = ∑ b, B i b * B j b`, and correlation envelope `ρmax i j = max |ΣU i j| |ΣV i j|`.
Assume `ρmax i j < 1` whenever `i ≠ j` and `ΣU i j ≠ ΣV i j`. Then for every common threshold
`u : ℝ`, the orthant probabilities differ by at most
`(1 / (4 * π)) * ∑ i, ∑ j ≠ i, |ΣV i j - ΣU i j| * (√(1 - ρmax i j ^ 2))⁻¹ *`
`exp(-u² / (1 + ρmax i j))`. -/
theorem berman_comparison_pi_gaussianReal {I ι₁ ι₂ : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvarA : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = 1)
    (hvarB : ∀ i : I, ∑ b : ι₂, B i b ^ 2 = 1)
    (hsep : ∀ i j : I, i ≠ j →
      (∑ a : ι₁, A i a * A j a) ≠ (∑ b : ι₂, B i b * B j b) →
      max |∑ a : ι₁, A i a * A j a| |∑ b : ι₂, B i b * B j b| < 1)
    (u : ℝ) :
    |(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | ∀ i : I, ∑ a : ι₁, A i a * g a ≤ u} -
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | ∀ i : I, ∑ b : ι₂, B i b * h b ≤ u}| ≤
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |(∑ b : ι₂, B i b * B j b) - (∑ a : ι₁, A i a * A j a)| *
          (Real.sqrt (1 - (max |∑ a : ι₁, A i a * A j a| |∑ b : ι₂, B i b * B j b|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 +
            max |∑ a : ι₁, A i a * A j a| |∑ b : ι₂, B i b * B j b|)) := by
  let covU : I → I → ℝ := fun i j ↦ ∑ a : ι₁, A i a * A j a
  let covV : I → I → ℝ := fun i j ↦ ∑ b : ι₂, B i b * B j b
  let ρmax : I → I → ℝ := fun i j ↦ max |covU i j| |covV i j|
  have hRHS_lim :
      Tendsto (fun n : ℕ ↦
        (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
          |covV i j - covU i j| * (Real.sqrt (1 - ρmax i j ^ 2))⁻¹ *
            Real.exp (-u ^ 2 / (1 + (((n : ℝ) + 1)⁻¹) ^ 2 + ρmax i j))) atTop
        (𝓝 ((1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
          |covV i j - covU i j| * (Real.sqrt (1 - ρmax i j ^ 2))⁻¹ *
            Real.exp (-u ^ 2 / (1 + ρmax i j)))) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_)
    have hε0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
    have hden : Tendsto (fun n : ℕ ↦ 1 + (((n : ℝ) + 1)⁻¹) ^ 2 + ρmax i j) atTop
        (𝓝 (1 + ρmax i j)) := by
      simpa using (tendsto_const_nhds.add hε0).add tendsto_const_nhds
    have h1ρ_pos : 0 < 1 + ρmax i j := by
      linarith [(abs_nonneg (covU i j)).trans (le_max_left _ (|covV i j|))]
    exact ((tendsto_const_nhds (x := -u ^ 2)).div hden h1ρ_pos.ne').rexp
  have hLHS_lim :=
    ((tendsto_integral_bcProd_inv_succ A u).sub (tendsto_integral_bcProd_inv_succ B u)).abs
  have hL_bound := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall fun n ↦
    abs_integral_bcProd_sub_le A B hvarA hvarB hsep (inv_pos.mpr (by positivity)) u)
  rwa [integral_bcStepLim_eq_measureReal_le A hvarA u,
    integral_bcStepLim_eq_measureReal_le B hvarB u] at hL_bound

end ProductBerman

/-! ### 3. General finite-dimensional Gaussian vectors, processes, and block independence -/

section GeneralBerman

private lemma nullMeasurableSet_preimage_aemeasurable {Ω α : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] {P : Measure Ω}
    {f : Ω → α} (hf : AEMeasurable f P) {s : Set α} (hs : MeasurableSet s) :
    NullMeasurableSet (f ⁻¹' s) P := by
  refine NullMeasurableSet.congr (hf.measurable_mk hs).nullMeasurableSet ?_
  filter_upwards [hf.ae_eq_mk] with ω hω; simp [hω]

private lemma exists_sqrt_map_eq_of_hasGaussianLaw {I Ω : Type*} [Fintype I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → I → ℝ}
    (hU : HasGaussianLaw U P) (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) :
    ∃ A : I → I → ℝ,
      (∀ i j : I, ∑ a : I, A i a * A j a = cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]) ∧
      P.map U = (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
        (fun g i ↦ ∑ a : I, A i a * g a) := by
  classical
  let S : Matrix I I ℝ := Matrix.of fun i j ↦ cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hU_memLp (i : I) : MemLp (fun ω ↦ U ω i) 2 P :=
    (hU.eval (X := fun i ω ↦ U ω i) i).memLp_two
  have hU_toLp : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (U ω)) P :=
    hU.toLp_pi (X := fun i ω ↦ U ω i) 2
  have : IsGaussian (P.map (fun ω ↦ WithLp.toLp 2 (U ω))) := hU_toLp.isGaussian_map
  have hS_herm : S.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.of_apply]
    exact covariance_comm _ _
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun x ↦ ?_
    have hcov_eq := covarianceBilin_apply_pi hU_memLp (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    have hnn := covarianceBilin_self_nonneg (μ := P.map (fun ω ↦ WithLp.toLp 2 (U ω)))
      (WithLp.toLp 2 x)
    rw [hcov_eq] at hnn; refine hnn.trans_eq ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, S, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmap_lp : P.map (fun ω ↦ WithLp.toLp 2 (U ω)) = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · rw [integral_id_multivariateGaussian',
        integral_map hU_toLp.aemeasurable aestronglyMeasurable_id]
      ext i
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hU_toLp.integrable
      simpa using hproj.symm.trans (hU_mean i)
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j ↦ ?_
      simp only [ContinuousLinearMap.toBilinForm_apply, OrthonormalBasis.coe_toBasis]
      rw [covarianceBilin_apply_basisFun hU_memLp i j,
        covarianceBilin_multivariateGaussian hS_psd]
      simp [S]
  have hmg : multivariateGaussian (0 : EuclideanSpace ℝ I) S =
      (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
        (fun g ↦ WithLp.toLp 2 fun i ↦ ∑ a : I, (CFC.sqrt S) i a * g a) := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext g i; simp [Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  refine ⟨fun i a ↦ (CFC.sqrt S) i a, fun i j ↦ ?_, ?_⟩
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, S] using
      congrFun (congrFun hS_psd.sqrt_mul_transpose_sqrt i) j
  · have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := by fun_prop
    have hcomp : Measure.map WithLp.ofLp (P.map (fun ω ↦ WithLp.toLp 2 (U ω))) = P.map U := by
      rw [Measure.map_congr hU_toLp.aemeasurable.ae_eq_mk,
        Measure.map_map hofLp_meas hU_toLp.aemeasurable.measurable_mk]
      exact Measure.map_congr (hU_toLp.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω])
    have h1 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ))
      (hmap_lp.trans hmg)
    rw [hcomp, Measure.map_map hofLp_meas (by fun_prop)] at h1; exact h1

private lemma hasGaussianLaw_of_isGaussianProcess {I Ω : Type*} [Finite I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : I → Ω → ℝ}
    (hU : IsGaussianProcess U P) : HasGaussianLaw (fun ω i ↦ U i ω) P := by
  have := Fintype.ofFinite I
  let e : (↥(Finset.univ : Finset I) → ℝ) ≃L[ℝ] (I → ℝ) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩, invFun := fun f i ↦ f i.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦
        continuous_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset I))
      continuous_invFun := continuous_pi fun i ↦ continuous_apply i.val }
  exact (hU.hasGaussianLaw Finset.univ).map_equiv_fun e

private lemma measurableSet_forall_le_const {I : Type*} [Finite I] (u : ℝ) :
    MeasurableSet {z : I → ℝ | ∀ i : I, z i ≤ u} := by
  rw [show {z : I → ℝ | ∀ i : I, z i ≤ u} = ⋂ i : I, {z : I → ℝ | z i ≤ u} by ext; simp]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (continuous_apply i) continuous_const).measurableSet

private lemma measurableSet_forall_lt_const {I : Type*} [Finite I] (u : ℝ) :
    MeasurableSet {z : I → ℝ | ∀ i : I, z i < u} := by
  rw [show {z : I → ℝ | ∀ i : I, z i < u} = ⋂ i : I, {z : I → ℝ | z i < u} by ext; simp]
  exact MeasurableSet.iInter fun i ↦
    (isOpen_lt (continuous_apply i) continuous_const).measurableSet

private lemma measureReal_map_eq_pi {I Ω : Type*} [Fintype I]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → I → ℝ} {A : I → I → ℝ}
    (hU : AEMeasurable U P)
    (hmap : P.map U = (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
      (fun g i ↦ ∑ a : I, A i a * g a))
    {s : Set (I → ℝ)} (hs : MeasurableSet s) :
    P.real (U ⁻¹' s) =
      (Measure.pi fun _ : I ↦ gaussianReal 0 1).real
        ((fun g i ↦ ∑ a : I, A i a * g a) ⁻¹' s) := by
  rw [Measure.real, Measure.real,
    ← Measure.map_apply_of_aemeasurable hU hs, ← Measure.map_apply (by fun_prop) hs, hmap]

private lemma measureReal_forall_lt_eq_forall_le_hasGaussianLaw {I Ω : Type*} [Finite I]
    {mΩ : MeasurableSpace Ω} {R : Measure Ω} {W : Ω → I → ℝ}
    (hWg : HasGaussianLaw W R) (hW_mean : ∀ i : I, ∫ ω, W ω i ∂R = 0)
    (hvarW : ∀ i : I, cov[fun ω ↦ W ω i, fun ω ↦ W ω i; R] = 1) (u : ℝ) :
    R.real {ω | ∀ i : I, W ω i < u} = R.real {ω | ∀ i : I, W ω i ≤ u} := by
  have := Fintype.ofFinite I
  obtain ⟨C, hC_cov, hmap⟩ := exists_sqrt_map_eq_of_hasGaussianLaw hWg hW_mean
  have hvarC (i : I) : ∑ a : I, C i a ^ 2 = 1 := by simp only [sq, hC_cov i i, hvarW i]
  change R.real (W ⁻¹' {z | ∀ i : I, z i < u}) = R.real (W ⁻¹' {z | ∀ i : I, z i ≤ u})
  rw [measureReal_map_eq_pi hWg.aemeasurable hmap (measurableSet_forall_lt_const u),
    measureReal_map_eq_pi hWg.aemeasurable hmap (measurableSet_forall_le_const u)]
  exact measureReal_forall_lt_eq_forall_le_pi C hvarC u

/-- **Berman's normal comparison inequality for centered unit-variance Gaussian random vectors
(`HasGaussianLaw`).** -/
theorem berman_comparison_hasGaussianLaw {I Ω₁ Ω₂ : Type*} [Fintype I] [DecidableEq I]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : Ω₁ → I → ℝ} {V : Ω₂ → I → ℝ}
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V Q)
    (hU_mean : ∀ i : I, ∫ ω, U ω i ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V ω i ∂Q = 0)
    (hvarU : ∀ i : I, cov[fun ω ↦ U ω i, fun ω ↦ U ω i; P] = 1)
    (hvarV : ∀ i : I, cov[fun ω ↦ V ω i, fun ω ↦ V ω i; Q] = 1)
    (hsep : ∀ i j : I, i ≠ j →
      cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P] ≠ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q] →
      max |cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]|
        |cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q]| < 1)
    (u : ℝ) :
    |P.real {ω | ∀ i : I, U ω i ≤ u} - Q.real {ω | ∀ i : I, V ω i ≤ u}| ≤
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q] - cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]| *
          (Real.sqrt (1 - (max |cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]|
            |cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q]|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + max |cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P]|
            |cov[fun ω ↦ V ω i, fun ω ↦ V ω j; Q]|)) := by
  obtain ⟨A, hA_cov, hmapU⟩ := exists_sqrt_map_eq_of_hasGaussianLaw hU hU_mean
  obtain ⟨B, hB_cov, hmapV⟩ := exists_sqrt_map_eq_of_hasGaussianLaw hV hV_mean
  have hvarA (i : I) : ∑ a : I, A i a ^ 2 = 1 := by simp only [sq, hA_cov i i, hvarU i]
  have hvarB (i : I) : ∑ b : I, B i b ^ 2 = 1 := by simp only [sq, hB_cov i i, hvarV i]
  have hsepAB : ∀ i j : I, i ≠ j →
      (∑ a : I, A i a * A j a) ≠ (∑ b : I, B i b * B j b) →
      max |∑ a : I, A i a * A j a| |∑ b : I, B i b * B j b| < 1 := by
    intro i j hij hne; rw [hA_cov i j, hB_cov i j] at hne ⊢; exact hsep i j hij hne
  have hs := measurableSet_forall_le_const (I := I) u
  have hP : P.real {ω | ∀ i : I, U ω i ≤ u} = _ := measureReal_map_eq_pi hU.aemeasurable hmapU hs
  have hQ : Q.real {ω | ∀ i : I, V ω i ≤ u} = _ := measureReal_map_eq_pi hV.aemeasurable hmapV hs
  rw [hP, hQ]
  simpa only [hA_cov, hB_cov, Set.preimage_ofPred_eq] using
    berman_comparison_pi_gaussianReal A B hvarA hvarB hsepAB u

/-- **Berman's normal comparison inequality for centered unit-variance finite-index Gaussian
processes (`{ω | ∀ i, U i ω ≤ u}`).** -/
theorem berman_comparison_measure {I Ω₁ Ω₂ : Type*} [Fintype I] [DecidableEq I]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvarU : ∀ i : I, cov[U i, U i; P] = 1)
    (hvarV : ∀ i : I, cov[V i, V i; Q] = 1)
    (hsep : ∀ i j : I, i ≠ j → cov[U i, U j; P] ≠ cov[V i, V j; Q] →
      max |cov[U i, U j; P]| |cov[V i, V j; Q]| < 1)
    (u : ℝ) :
    |P.real {ω | ∀ i : I, U i ω ≤ u} - Q.real {ω | ∀ i : I, V i ω ≤ u}| ≤
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |cov[V i, V j; Q] - cov[U i, U j; P]| *
          (Real.sqrt (1 - (max |cov[U i, U j; P]| |cov[V i, V j; Q]|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + max |cov[U i, U j; P]| |cov[V i, V j; Q]|)) :=
  berman_comparison_hasGaussianLaw
    (hasGaussianLaw_of_isGaussianProcess hU) (hasGaussianLaw_of_isGaussianProcess hV)
    hU_mean hV_mean hvarU hvarV hsep u

/-- **Berman's normal comparison inequality for exceedance events (`{ω | ∃ i, u ≤ U i ω}`).** -/
theorem berman_comparison_exists_ge {I Ω₁ Ω₂ : Type*} [Fintype I] [DecidableEq I]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvarU : ∀ i : I, cov[U i, U i; P] = 1)
    (hvarV : ∀ i : I, cov[V i, V i; Q] = 1)
    (hsep : ∀ i j : I, i ≠ j → cov[U i, U j; P] ≠ cov[V i, V j; Q] →
      max |cov[U i, U j; P]| |cov[V i, V j; Q]| < 1)
    (u : ℝ) :
    |P.real {ω | ∃ i : I, u ≤ U i ω} - Q.real {ω | ∃ i : I, u ≤ V i ω}| ≤
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |cov[V i, V j; Q] - cov[U i, U j; P]| *
          (Real.sqrt (1 - (max |cov[U i, U j; P]| |cov[V i, V j; Q]|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + max |cov[U i, U j; P]| |cov[V i, V j; Q]|)) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hV.isProbabilityMeasure
  have hUg := hasGaussianLaw_of_isGaussianProcess hU
  have hVg := hasGaussianLaw_of_isGaussianProcess hV
  have hnmU : NullMeasurableSet {ω | ∀ i : I, U i ω < u} P :=
    nullMeasurableSet_preimage_aemeasurable hUg.aemeasurable (measurableSet_forall_lt_const u)
  have hnmV : NullMeasurableSet {ω | ∀ i : I, V i ω < u} Q :=
    nullMeasurableSet_preimage_aemeasurable hVg.aemeasurable (measurableSet_forall_lt_const u)
  have h1 : {ω | ∃ i : I, u ≤ U i ω} = {ω | ∀ i : I, U i ω < u}ᶜ := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
  have h2 : {ω | ∃ i : I, u ≤ V i ω} = {ω | ∀ i : I, V i ω < u}ᶜ := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
  rw [h1, h2, probReal_compl_eq_one_sub₀ hnmU, probReal_compl_eq_one_sub₀ hnmV,
    measureReal_forall_lt_eq_forall_le_hasGaussianLaw hUg hU_mean hvarU u,
    measureReal_forall_lt_eq_forall_le_hasGaussianLaw hVg hV_mean hvarV u,
    show (1 - P.real {ω | ∀ i : I, U i ω ≤ u}) - (1 - Q.real {ω | ∀ i : I, V i ω ≤ u}) =
      -(P.real {ω | ∀ i : I, U i ω ≤ u} - Q.real {ω | ∀ i : I, V i ω ≤ u}) by ring,
    abs_neg]
  exact berman_comparison_measure hU hV hU_mean hV_mean hvarU hvarV hsep u

/-- **Uniform block-independence Berman comparison corollary.**
If `U` and `V` are centered unit-variance finite-index Gaussian processes whose covariances agree
on a relation `sameBlock`, while off-block pairs satisfy `cov[V i, V j; Q] = 0` and
`|cov[U i, U j; P]| ≤ δ` with `0 ≤ δ < 1`, then for every threshold `u : ℝ`,
`|P(∃ i, u ≤ U i) - Q(∃ i, u ≤ V i)|` is bounded by
`(1 / (4 * π)) * |I|² * δ * (√(1 - δ²))⁻¹ * exp(-u² / (1 + δ))`. -/
theorem berman_comparison_exists_ge_of_block_indep {I Ω₁ Ω₂ : Type*} [Fintype I]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}
    (sameBlock : I → I → Prop) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_lt : δ < 1)
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvarU : ∀ i : I, cov[U i, U i; P] = 1)
    (hvarV : ∀ i : I, cov[V i, V i; Q] = 1)
    (hsame : ∀ i j : I, sameBlock i j → cov[U i, U j; P] = cov[V i, V j; Q])
    (hdiffV : ∀ i j : I, ¬ sameBlock i j → cov[V i, V j; Q] = 0)
    (hdiffU : ∀ i j : I, ¬ sameBlock i j → |cov[U i, U j; P]| ≤ δ)
    (u : ℝ) :
    |P.real {ω | ∃ i : I, u ≤ U i ω} - Q.real {ω | ∃ i : I, u ≤ V i ω}| ≤
      (1 / (4 * Real.pi)) * ((Fintype.card I : ℝ) ^ 2) *
        δ * (Real.sqrt (1 - δ ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + δ)) := by
  classical
  have hsep : ∀ i j : I, i ≠ j → cov[U i, U j; P] ≠ cov[V i, V j; Q] →
      max |cov[U i, U j; P]| |cov[V i, V j; Q]| < 1 := by
    intro i j _ hne
    have hns : ¬ sameBlock i j := fun hs ↦ hne (hsame i j hs)
    rw [hdiffV i j hns, abs_zero, max_eq_left (abs_nonneg _)]
    exact (hdiffU i j hns).trans_lt hδ_lt
  refine (berman_comparison_exists_ge hU hV hU_mean hV_mean hvarU hvarV hsep u).trans ?_
  set M : ℝ := δ * (Real.sqrt (1 - δ ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + δ))
  have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith [mul_self_lt_mul_self hδ_nonneg hδ_lt]
  have hM_nonneg : 0 ≤ M := by positivity
  have hterm (i j : I) :
      |cov[V i, V j; Q] - cov[U i, U j; P]| *
        (Real.sqrt (1 - (max |cov[U i, U j; P]| |cov[V i, V j; Q]|) ^ 2))⁻¹ *
        Real.exp (-u ^ 2 / (1 + max |cov[U i, U j; P]| |cov[V i, V j; Q]|)) ≤ M := by
    by_cases hs : sameBlock i j
    · rw [hsame i j hs, sub_self, abs_zero, zero_mul, zero_mul]; exact hM_nonneg
    · rw [hdiffV i j hs, zero_sub, abs_neg, abs_zero, max_eq_left (abs_nonneg _)]
      set r : ℝ := |cov[U i, U j; P]|
      have hr_le : r ≤ δ := hdiffU i j hs
      have hr_sq : r ^ 2 ≤ δ ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hr_le
      have hinv_le : (Real.sqrt (1 - r ^ 2))⁻¹ ≤ (Real.sqrt (1 - δ ^ 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr h1δ_pos) (Real.sqrt_le_sqrt (by linarith))
      have hexp_le : Real.exp (-u ^ 2 / (1 + r)) ≤ Real.exp (-u ^ 2 / (1 + δ)) := by
        apply Real.exp_le_exp.mpr
        have hdiv : u ^ 2 / (1 + δ) ≤ u ^ 2 / (1 + r) :=
          div_le_div_of_nonneg_left (sq_nonneg u) (by linarith [abs_nonneg (cov[U i, U j; P])])
            (by linarith)
        linarith [neg_div (1 + r) (u ^ 2), neg_div (1 + δ) (u ^ 2)]
      dsimp only [M]; gcongr
  calc (1 / (4 * Real.pi)) * _ ≤ (1 / (4 * Real.pi)) * (∑ i : I, ∑ _j ∈ Finset.univ.erase i, M) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j) (by positivity)
    _ ≤ (1 / (4 * Real.pi)) * (∑ _i : I, ∑ _j : I, M) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun _ _ _ ↦ hM_nonneg) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]; ring

end GeneralBerman

/-! ### 4. Witnesses and identical-covariance sharpness -/

section Witnesses

/-- **Non-degenerate two-dimensional Berman comparison witness.**
On `Fin 2`, standard independent Gaussians `U = (g₀, g₁)` (covariance `I₂`) and correlated
unit-variance Gaussians `V = (h₀, (1/2) h₀ + (√3 / 2) h₁)` (covariance `[[1, 1/2], [1/2, 1]]`)
at threshold `u = 0` satisfy all hypotheses of `berman_comparison_pi_gaussianReal`, yielding the
explicit bound `|P(∀ i, U_i ≤ 0) - P(∀ i, V_i ≤ 0)| ≤ (2 * π * √3)⁻¹`. -/
theorem berman_comparison_witness_fin_two :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let A : Fin 2 → Fin 2 → ℝ := fun i a ↦ if i = a then 1 else 0
    let B : Fin 2 → Fin 2 → ℝ := fun i b ↦
      if i = 0 then (if b = 0 then 1 else 0)
      else (if b = 0 then (1 / 2 : ℝ) else Real.sqrt 3 / 2)
    (∀ i : Fin 2, ∑ a : Fin 2, A i a ^ 2 = 1) ∧
      (∀ i : Fin 2, ∑ b : Fin 2, B i b ^ 2 = 1) ∧
      (∀ i j : Fin 2, i ≠ j →
        (∑ a : Fin 2, A i a * A j a) ≠ (∑ b : Fin 2, B i b * B j b) →
        max |∑ a : Fin 2, A i a * A j a| |∑ b : Fin 2, B i b * B j b| < 1) ∧
      |μ.real {g | ∀ i : Fin 2, ∑ a : Fin 2, A i a * g a ≤ 0} -
        μ.real {h | ∀ i : Fin 2, ∑ b : Fin 2, B i b * h b ≤ 0}| ≤
        (2 * Real.pi * Real.sqrt 3)⁻¹ := by
  intro μ A B
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hvarA : ∀ i : Fin 2, ∑ a : Fin 2, A i a ^ 2 = 1 := by intro i; fin_cases i <;> simp [A]
  have hvarB : ∀ i : Fin 2, ∑ b : Fin 2, B i b ^ 2 = 1 := by
    intro i; fin_cases i; · simp [B]
    · simp only [Fin.sum_univ_two, B, Fin.isValue]; norm_num; nlinarith
  have hA01 : ∑ a : Fin 2, A 0 a * A 1 a = 0 := by simp [A]
  have hA10 : ∑ a : Fin 2, A 1 a * A 0 a = 0 := by simp [A]
  have hB01 : ∑ b : Fin 2, B 0 b * B 1 b = 1 / 2 := by simp [B]
  have hB10 : ∑ b : Fin 2, B 1 b * B 0 b = 1 / 2 := by simp [B]
  have hsep : ∀ i j : Fin 2, i ≠ j →
      (∑ a : Fin 2, A i a * A j a) ≠ (∑ b : Fin 2, B i b * B j b) →
      max |∑ a : Fin 2, A i a * A j a| |∑ b : Fin 2, B i b * B j b| < 1 := by
    intro i j hij _; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change max |∑ a : Fin 2, A 0 a * A 1 a| |∑ b : Fin 2, B 0 b * B 1 b| < 1
      rw [hA01, hB01]; norm_num
    · change max |∑ a : Fin 2, A 1 a * A 0 a| |∑ b : Fin 2, B 1 b * B 0 b| < 1
      rw [hA10, hB10]; norm_num
    · exact absurd rfl hij
  have hcmp := berman_comparison_pi_gaussianReal A B hvarA hvarB hsep 0
  refine ⟨hvarA, hvarB, hsep, hcmp.trans_eq ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num), h4]
  have hsum :
      ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
        |(∑ b : Fin 2, B i b * B j b) - (∑ a : Fin 2, A i a * A j a)| *
          (Real.sqrt (1 - (max |∑ a : Fin 2, A i a * A j a|
            |∑ b : Fin 2, B i b * B j b|) ^ 2))⁻¹ *
          Real.exp (-(0 : ℝ) ^ 2 / (1 +
            max |∑ a : Fin 2, A i a * A j a| |∑ b : Fin 2, B i b * B j b|)) =
        2 * (Real.sqrt 3)⁻¹ := by
    rw [Fin.sum_univ_two, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton, hA01, hA10, hB01, hB10]
    norm_num [hsqrt, h4]; ring
  rw [hsum]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi, hs3]; norm_num

/-- **Sharpness for identical covariance matrices.** When centered unit-variance finite-index
Gaussian processes `U` and `V` have identical covariances, both sides of Berman's comparison
inequality vanish identically, so `P(∀ i, U i ≤ u) = Q(∀ i, V i ≤ u)`. -/
theorem berman_comparison_eq_of_cov_eq {I Ω₁ Ω₂ : Type*} [Fintype I] [DecidableEq I]
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω₁} {Q : Measure Ω₂} {U : I → Ω₁ → ℝ} {V : I → Ω₂ → ℝ}
    (hU : IsGaussianProcess U P) (hV : IsGaussianProcess V Q)
    (hU_mean : ∀ i : I, ∫ ω, U i ω ∂P = 0) (hV_mean : ∀ i : I, ∫ ω, V i ω ∂Q = 0)
    (hvarU : ∀ i : I, cov[U i, U i; P] = 1)
    (hcov : ∀ i j : I, cov[U i, U j; P] = cov[V i, V j; Q])
    (u : ℝ) :
    P.real {ω | ∀ i : I, U i ω ≤ u} = Q.real {ω | ∀ i : I, V i ω ≤ u} ∧
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |cov[V i, V j; Q] - cov[U i, U j; P]| *
          (Real.sqrt (1 - (max |cov[U i, U j; P]| |cov[V i, V j; Q]|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + max |cov[U i, U j; P]| |cov[V i, V j; Q]|)) = 0 := by
  have hvarV : ∀ i : I, cov[V i, V i; Q] = 1 := fun i ↦ (hcov i i).symm.trans (hvarU i)
  have hsep : ∀ i j : I, i ≠ j → cov[U i, U j; P] ≠ cov[V i, V j; Q] →
      max |cov[U i, U j; P]| |cov[V i, V j; Q]| < 1 := fun i j _ hne ↦ absurd (hcov i j) hne
  have hrhs :
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |cov[V i, V j; Q] - cov[U i, U j; P]| *
          (Real.sqrt (1 - (max |cov[U i, U j; P]| |cov[V i, V j; Q]|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + max |cov[U i, U j; P]| |cov[V i, V j; Q]|)) = 0 := by
    rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hcov i j, sub_self, abs_zero, zero_mul, zero_mul], mul_zero]
  have hcmp := berman_comparison_measure hU hV hU_mean hV_mean hvarU hvarV hsep u
  rw [hrhs] at hcmp; exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hcmp), hrhs⟩

end Witnesses

end ProbabilityTheory

end

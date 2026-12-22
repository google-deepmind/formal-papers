module

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.DataProcessing
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Finite-Product Tensorization and Gaussian Rényi Divergences

This module proves finite-product additivity of extended-order Rényi divergences across arbitrary
finite families of probability spaces, establishes the Van Erven–Harremoës closed-form Hellinger
integral and Rényi divergence dichotomy for nondegenerate univariate Gaussian measures
(`ProbabilityTheory.gaussianReal`) together with standard-deviation and equal-variance
specializations, derives the equal-covariance and isotropic Mahalanobis formulas for multivariate
Gaussian measures (`ProbabilityTheory.multivariateGaussian`), and provides concrete order-$2$
variance-threshold sharpness witnesses.

## Main declarations

* `InformationTheory.renyiDiv_pi`: finite-product additivity
  $D_\alpha\bigl(\bigotimes_{i \in \iota} \mu_i \big\Vert \bigotimes_{i \in \iota} \nu_i\bigr) =
  \sum_{i \in \iota} D_\alpha(\mu_i \Vert \nu_i)$ for $\alpha \ne 0$.
* `InformationTheory.hellingerIntegral_gaussianReal_of_pos`,
  `InformationTheory.hellingerIntegral_gaussianReal_of_nonpos`: closed-form Hellinger integral and
  variance-threshold divergence for nondegenerate univariate Gaussian measures across $\alpha > 0$.
* `InformationTheory.renyiDiv_gaussianReal_of_pos`,
  `InformationTheory.renyiDiv_gaussianReal_of_nonpos`: closed-form Rényi divergence and
  supercritical variance-threshold divergence for nondegenerate univariate Gaussian measures.
* `InformationTheory.renyiDiv_gaussianReal_stdDev_of_pos`,
  `InformationTheory.renyiDiv_gaussianReal_stdDev_of_nonpos`,
  `InformationTheory.renyiDiv_gaussianReal_same_var`: standard-deviation parameterization ($q > 1$)
  and equal-variance identity $D_q(\mathcal{N}(m_1, v) \Vert \mathcal{N}(m_2, v)) =
  \frac{q(m_1 - m_2)^2}{2 v}$ across all $q > 0$.
* `InformationTheory.renyiDiv_multivariateGaussian_same_cov`,
  `InformationTheory.renyiDiv_multivariateGaussian_smul_one`: equal-covariance Mahalanobis formula
  and isotropic specialization for multivariate Gaussian measures across all $q > 0$.
* `InformationTheory.renyiDiv_two_gaussianReal_one_two_and_two_one`: concrete order-$2$ Gaussian
  evaluations $0 < D_2(\mathcal{N}(0, 1) \Vert \mathcal{N}(0, 2)) = \tfrac{1}{2}\log\tfrac{4}{3} <
  \infty$ and $D_2(\mathcal{N}(0, 2) \Vert \mathcal{N}(0, 1)) = \infty$.

## References

* Anay Aggarwal, *Resolution of a Conjecture on Shifted R'enyi Divergence*, arXiv:2608.07842
  (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Finite-product tensorization of Rényi divergence -/

section FiniteProduct

/-- **Finite-product additivity of extended-order Rényi divergence**: for any finite index type
`ι`, measurable spaces `X i`, probability measures `μ i` and `ν i` on `X i`, and nonzero order
`α ≠ 0`, the Rényi divergence between the product measures `Measure.pi μ` and `Measure.pi ν`
equals the coordinate sum `∑ i, renyiDiv α (μ i) (ν i)`. -/
theorem renyiDiv_pi.{u, v} {ι : Type u} [Fintype ι] {X : ι → Type v}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α (Measure.pi μ) (Measure.pi ν) = ∑ i, renyiDiv α (μ i) (ν i) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (β : Type u) [Fintype β] ↦ ∀ {Y : β → Type v} [∀ i, MeasurableSpace (Y i)]
      (μ' ν' : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ' i)]
      [∀ i, IsProbabilityMeasure (ν' i)],
      renyiDiv α (Measure.pi μ') (Measure.pi ν') = ∑ i : β, renyiDiv α (μ' i) (ν' i))
    ?_ ?_ ?_ ι μ ν
  · intro β γ _ e ih Y _ μ' ν' _ _
    let _ : Fintype β := Fintype.ofEquiv γ e.symm
    let e_meas : (∀ j, Y (e j)) ≃ᵐ (∀ i, Y i) := MeasurableEquiv.piCongrLeft Y e
    have hμ := Measure.pi_map_piCongrLeft e μ'
    have hν := Measure.pi_map_piCongrLeft e ν'
    rw [← hμ, ← hν, renyiDiv_map_measurableEquiv α e_meas, ih (fun j ↦ μ' (e j)) (fun j ↦ ν' (e j))]
    exact e.sum_comp (fun i ↦ renyiDiv α (μ' i) (ν' i))
  · intro Y _ μ' ν' _ _
    have heq : Measure.pi μ' = Measure.pi ν' := Measure.ext fun s _ ↦ by
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
        rw [hs, measure_univ, measure_univ]
    rw [(renyiDiv_eq_zero_iff hα).mpr heq, Finset.univ_eq_empty, Finset.sum_empty]
  · intro β _ ih Y _ μ' ν' _ _
    let e_meas := (MeasurableEquiv.piOptionEquivProd Y).symm
    have hμ := Measure.pi_map_piOptionEquivProd μ'
    have hν := Measure.pi_map_piOptionEquivProd ν'
    rw [← hμ, ← hν, renyiDiv_map_measurableEquiv α e_meas, renyiDiv_prod,
      ih (fun i ↦ μ' (some i)) (fun i ↦ ν' (some i)), Fintype.sum_option, add_comm]

end FiniteProduct

/-! ### Univariate Gaussian Hellinger integral and Rényi divergence -/

section UnivariateGaussian

private lemma hellingerIntegral_gaussianReal_eq_lintegral (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ∫⁻ x : ℝ, ENNReal.ofReal
        (gaussianPDFReal m₁ v₁ x ^ α * gaussianPDFReal m₂ v₂ x ^ (1 - α)) := by
  have hac := gaussianReal_absolutelyContinuous_gaussianReal m₁ m₂ hv₁ hv₂
  have hac₂ : (volume : Measure ℝ) ≪ gaussianReal m₂ v₂ :=
    gaussianReal_absolutelyContinuous' m₂ hv₂
  have hdiv : (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[volume]
      fun x ↦ (gaussianReal m₁ v₁).rnDeriv volume x /
        (gaussianReal m₂ v₂).rnDeriv volume x :=
    hac₂.ae_le (Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous m₁ hv₁)
      (gaussianReal_absolutelyContinuous m₂ hv₂))
  rw [hellingerIntegral_of_pos_of_ac hα hac]
  conv_lhs =>
    arg 1
    rw [gaussianReal_of_var_ne_zero m₂ hv₂]
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF m₂ v₂).aemeasurable
    ((Measure.measurable_rnDeriv _ _).pow_const α).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hdiv, rnDeriv_gaussianReal m₁ v₁, rnDeriv_gaussianReal m₂ v₂] with x hx h₁ h₂
  have hp₁ : 0 < gaussianPDFReal m₁ v₁ x := gaussianPDFReal_pos m₁ v₁ x hv₁
  have hp₂ : 0 < gaussianPDFReal m₂ v₂ x := gaussianPDFReal_pos m₂ v₂ x hv₂
  rw [Pi.mul_apply, hx, h₁, h₂, gaussianPDF_def, gaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_div_of_pos hp₂,
    ENNReal.ofReal_rpow_of_pos (div_pos hp₁ hp₂),
    ← ENNReal.ofReal_mul hp₂.le]
  congr 1
  rw [Real.div_rpow hp₁.le hp₂.le, div_eq_mul_inv, ← Real.rpow_neg hp₂.le]
  calc gaussianPDFReal m₂ v₂ x * (gaussianPDFReal m₁ v₁ x ^ α * gaussianPDFReal m₂ v₂ x ^ (-α))
      = gaussianPDFReal m₁ v₁ x ^ α *
          (gaussianPDFReal m₂ v₂ x ^ (-α) * gaussianPDFReal m₂ v₂ x) := by ring
    _ = gaussianPDFReal m₁ v₁ x ^ α * gaussianPDFReal m₂ v₂ x ^ (1 - α) := by
          rw [← Real.rpow_add_one hp₂.ne', show -α + 1 = 1 - α by ring]

private lemma gaussianPDFReal_rpow_mul_rpow (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (α x : ℝ) :
    gaussianPDFReal m₁ v₁ x ^ α * gaussianPDFReal m₂ v₂ x ^ (1 - α) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (v₁ : ℝ) ^ (-α / 2) * (v₂ : ℝ) ^ ((α - 1) / 2) *
        Real.exp (-(α * (x - m₁) ^ 2 / (2 * v₁)) - (1 - α) * (x - m₂) ^ 2 / (2 * v₂)) := by
  have hv₁' : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [gaussianPDFReal, gaussianPDFReal,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul,
    show (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) * α = -(α * (x - m₁) ^ 2 / (2 * v₁)) by ring,
    show (-(x - m₂) ^ 2 / (2 * (v₂ : ℝ))) * (1 - α) = -((1 - α) * (x - m₂) ^ 2 / (2 * v₂)) by ring,
    show -(α * (x - m₁) ^ 2 / (2 * (v₁ : ℝ))) - (1 - α) * (x - m₂) ^ 2 / (2 * v₂) =
      -(α * (x - m₁) ^ 2 / (2 * v₁)) + -((1 - α) * (x - m₂) ^ 2 / (2 * v₂)) by ring,
    Real.exp_add]
  have hc₁ : ((Real.sqrt (2 * Real.pi * v₁))⁻¹) ^ α =
      (Real.sqrt (2 * Real.pi)) ^ (-α) * (v₁ : ℝ) ^ (-α / 2) := by
    rw [Real.sqrt_mul h2pi.le, mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      Real.sqrt_eq_rpow (v₁ : ℝ), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul hv₁'.le]
    congr 2
    ring
  have hc₂ : ((Real.sqrt (2 * Real.pi * v₂))⁻¹) ^ (1 - α) =
      (Real.sqrt (2 * Real.pi)) ^ (α - 1) * (v₂ : ℝ) ^ ((α - 1) / 2) := by
    rw [Real.sqrt_mul h2pi.le, mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show -(1 - α) = α - 1 by ring,
      Real.sqrt_eq_rpow (v₂ : ℝ), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul hv₂'.le]
    congr 2
    ring
  have hc_pi : (Real.sqrt (2 * Real.pi)) ^ (-α) * (Real.sqrt (2 * Real.pi)) ^ (α - 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← Real.rpow_add (Real.sqrt_pos.mpr h2pi), show -α + (α - 1) = -1 by ring,
      Real.rpow_neg_one]
  rw [hc₁, hc₂]
  calc ((Real.sqrt (2 * Real.pi)) ^ (-α) * (v₁ : ℝ) ^ (-α / 2) *
        Real.exp (-(α * (x - m₁) ^ 2 / (2 * v₁)))) *
        ((Real.sqrt (2 * Real.pi)) ^ (α - 1) * (v₂ : ℝ) ^ ((α - 1) / 2) *
          Real.exp (-((1 - α) * (x - m₂) ^ 2 / (2 * v₂))))
      = ((Real.sqrt (2 * Real.pi)) ^ (-α) * (Real.sqrt (2 * Real.pi)) ^ (α - 1)) *
          (v₁ : ℝ) ^ (-α / 2) * (v₂ : ℝ) ^ ((α - 1) / 2) *
          (Real.exp (-(α * (x - m₁) ^ 2 / (2 * v₁))) *
            Real.exp (-((1 - α) * (x - m₂) ^ 2 / (2 * v₂)))) := by ring
    _ = _ := by rw [hc_pi]

/-- **Closed-form Hellinger integral of univariate Gaussians ($\sigma_\alpha^2 > 0$)**: for nonzero
variances `v₁, v₂ ≠ 0` and real order `α > 0` satisfying `0 < (1 - α) * v₁ + α * v₂`, the Hellinger
integral between `gaussianReal m₁ v₁` and `gaussianReal m₂ v₂` is finite and given by the Van
Erven–Harremoës Gaussian formula. -/
theorem hellingerIntegral_gaussianReal_of_pos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : 0 < α)
    (hσ : 0 < (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) :
    hellingerIntegral α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal (((v₁ : ℝ) ^ ((1 - α) / 2) * (v₂ : ℝ) ^ (α / 2) /
          Real.sqrt ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ))) *
        Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 /
          (2 * ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ))))) := by
  have hv₁' : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  set s := (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)
  set mα := (α * (v₂ : ℝ) * m₁ + (1 - α) * (v₁ : ℝ) * m₂) / s
  set b := s / (2 * (v₁ : ℝ) * (v₂ : ℝ))
  have hb : 0 < b := by positivity
  set c := (Real.sqrt (2 * Real.pi))⁻¹ * (v₁ : ℝ) ^ (-α / 2) * (v₂ : ℝ) ^ ((α - 1) / 2) *
    Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * s))
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ x : ℝ,
      gaussianPDFReal m₁ v₁ x ^ α * gaussianPDFReal m₂ v₂ x ^ (1 - α) =
        c * Real.exp (-b * (x - mα) ^ 2) := fun x ↦ by
    rw [gaussianPDFReal_rpow_mul_rpow m₁ m₂ hv₁ hv₂ α x]
    have hq : -(α * (x - m₁) ^ 2 / (2 * (v₁ : ℝ))) - (1 - α) * (x - m₂) ^ 2 / (2 * (v₂ : ℝ)) =
        α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * s) + (-b * (x - mα) ^ 2) := by
      dsimp only [b, mα]
      have hs_eq : (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ) = s := rfl
      field_simp [hv₁'.ne', hv₂'.ne', hσ.ne']
      linear_combination -(x ^ 2 * s + (-2 * α * (v₂ : ℝ) * m₁ - 2 * (1 - α) * (v₁ : ℝ) * m₂) * x +
        (α * (v₂ : ℝ) * m₁ ^ 2 + (1 - α) * (v₁ : ℝ) * m₂ ^ 2)) * hs_eq
    rw [hq, Real.exp_add]
    dsimp only [c]
    ring
  have hint_gauss : Integrable (fun x : ℝ ↦ Real.exp (-b * (x - mα) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right mα
  have hint : Integrable (fun x : ℝ ↦ c * Real.exp (-b * (x - mα) ^ 2)) :=
    hint_gauss.const_mul c
  rw [hellingerIntegral_gaussianReal_eq_lintegral m₁ m₂ hv₁ hv₂ hα,
    lintegral_congr fun x ↦ by rw [hpt x],
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ by positivity),
    integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) mα,
    integral_gaussian b]
  congr 1
  have hrad : Real.pi / b = 2 * Real.pi * (v₁ : ℝ) * (v₂ : ℝ) / s := by
    dsimp only [b]
    field_simp [hv₁'.ne', hv₂'.ne', hσ.ne']
  have hsqrt : Real.sqrt (Real.pi / b) =
      Real.sqrt (2 * Real.pi) * (v₁ : ℝ) ^ (1 / 2 : ℝ) * (v₂ : ℝ) ^ (1 / 2 : ℝ) /
        Real.sqrt s := by
    rw [hrad, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow (v₁ : ℝ), Real.sqrt_eq_rpow (v₂ : ℝ)]
  have hv₁_pow : (v₁ : ℝ) ^ (-α / 2) * (v₁ : ℝ) ^ (1 / 2 : ℝ) = (v₁ : ℝ) ^ ((1 - α) / 2) := by
    rw [← Real.rpow_add hv₁']
    congr 1
    ring
  have hv₂_pow : (v₂ : ℝ) ^ ((α - 1) / 2) * (v₂ : ℝ) ^ (1 / 2 : ℝ) = (v₂ : ℝ) ^ (α / 2) := by
    rw [← Real.rpow_add hv₂']
    congr 1
    ring
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hsqrt]
  dsimp only [c]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (v₁ : ℝ) ^ (-α / 2) * (v₂ : ℝ) ^ ((α - 1) / 2) *
        Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * s)) *
        (Real.sqrt (2 * Real.pi) * (v₁ : ℝ) ^ (1 / 2 : ℝ) * (v₂ : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt s)
      = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
          (((v₁ : ℝ) ^ (-α / 2) * (v₁ : ℝ) ^ (1 / 2 : ℝ)) *
            ((v₂ : ℝ) ^ ((α - 1) / 2) * (v₂ : ℝ) ^ (1 / 2 : ℝ)) / Real.sqrt s) *
          Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * s)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h2pi_ne, one_mul, hv₁_pow, hv₂_pow]

/-- **Infinite Hellinger integral of univariate Gaussians at or beyond the variance threshold
($\sigma_\alpha^2 \le 0$)**: for nonzero variances `v₁, v₂ ≠ 0` and `α > 0` satisfying
`(1 - α) * v₁ + α * v₂ ≤ 0`, `hellingerIntegral α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ∞`. -/
theorem hellingerIntegral_gaussianReal_of_nonpos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : 0 < α)
    (hσ : (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ) ≤ 0) :
    hellingerIntegral α (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ∞ := by
  have hv₁' : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  set A := -(((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) / (2 * (v₁ : ℝ) * (v₂ : ℝ)))
  set B := (α * (v₂ : ℝ) * m₁ + (1 - α) * (v₁ : ℝ) * m₂) / ((v₁ : ℝ) * (v₂ : ℝ))
  set D := -(α * m₁ ^ 2 / (2 * (v₁ : ℝ))) - (1 - α) * m₂ ^ 2 / (2 * (v₂ : ℝ))
  have hA : 0 ≤ A := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hσ (by positivity))
  set c₀ := (Real.sqrt (2 * Real.pi))⁻¹ * (v₁ : ℝ) ^ (-α / 2) * (v₂ : ℝ) ^ ((α - 1) / 2) *
    Real.exp D
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_ne : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
  have hquad : ∀ x : ℝ,
      -(α * (x - m₁) ^ 2 / (2 * (v₁ : ℝ))) - (1 - α) * (x - m₂) ^ 2 / (2 * (v₂ : ℝ)) =
        A * x ^ 2 + B * x + D := fun x ↦ by
    dsimp only [A, B, D]
    field_simp [hv₁'.ne', hv₂'.ne']
    ring
  rw [hellingerIntegral_gaussianReal_eq_lintegral m₁ m₂ hv₁ hv₂ hα, ← top_le_iff]
  rcases le_or_gt 0 B with hB | hB
  · calc (∞ : ℝ≥0∞)
        = ENNReal.ofReal c₀ * volume (Set.Ici (0 : ℝ)) := by
          rw [Real.volume_Ici, ENNReal.mul_top hc₀_ne]
      _ = ∫⁻ _ in Set.Ici (0 : ℝ), ENNReal.ofReal c₀ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal
            (gaussianPDFReal m₁ v₁ x ^ α * gaussianPDFReal m₂ v₂ x ^ (1 - α)) := by
          refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal_rpow_mul_rpow m₁ m₂ hv₁ hv₂ α x, hquad x]
          have hx₀ : 0 ≤ x := hx
          have hle : D ≤ A * x ^ 2 + B * x + D := by
            have : 0 ≤ A * x ^ 2 + B * x := add_nonneg (mul_nonneg hA (sq_nonneg x))
              (mul_nonneg hB hx₀)
            linarith
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · calc (∞ : ℝ≥0∞)
        = ENNReal.ofReal c₀ * volume (Set.Iic (0 : ℝ)) := by
          rw [Real.volume_Iic, ENNReal.mul_top hc₀_ne]
      _ = ∫⁻ _ in Set.Iic (0 : ℝ), ENNReal.ofReal c₀ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal
            (gaussianPDFReal m₁ v₁ x ^ α * gaussianPDFReal m₂ v₂ x ^ (1 - α)) := by
          refine setLIntegral_mono' measurableSet_Iic fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal_rpow_mul_rpow m₁ m₂ hv₁ hv₂ α x, hquad x]
          have hx₀ : x ≤ 0 := hx
          have hle : D ≤ A * x ^ 2 + B * x + D := by
            have : 0 ≤ A * x ^ 2 + B * x := add_nonneg (mul_nonneg hA (sq_nonneg x))
              (mul_nonneg_of_nonpos_of_nonpos hB.le hx₀)
            linarith
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Closed-form Rényi divergence of univariate Gaussians ($\sigma_\alpha^2 > 0$,
$\alpha \ne 1$)**: for nonzero variances `v₁, v₂ ≠ 0` and real order `α > 0` with `α ≠ 1` and
`0 < (1 - α) * v₁ + α * v₂`, `renyiDiv (ENNReal.ofReal α) (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)`
is given by the Van Erven–Harremoës closed-form formula. -/
theorem renyiDiv_gaussianReal_of_pos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hσ : 0 < (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) :
    renyiDiv (ENNReal.ofReal α) (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal (α * (m₁ - m₂) ^ 2 / (2 * ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ))) +
        (1 - α)⁻¹ * (2⁻¹ * Real.log ((1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)) -
          (1 - α) / 2 * Real.log (v₁ : ℝ) - α / 2 * Real.log (v₂ : ℝ))) := by
  have hv₁' : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  set s := (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ)
  set R := ((v₁ : ℝ) ^ ((1 - α) / 2) * (v₂ : ℝ) ^ (α / 2) / Real.sqrt s) *
    Real.exp (α * (α - 1) * (m₁ - m₂) ^ 2 / (2 * s))
  have hR : 0 < R := by positivity
  have hsub₁ : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
  have hsub₂ : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.symm
  rw [renyiDiv_ofReal hα₀ hα₁, hellingerIntegral_gaussianReal_of_pos m₁ m₂ hv₁ hv₂ hα₀ hσ,
    ENNReal.log_ofReal_of_pos hR, ← EReal.coe_mul, EReal.real_coe_toENNReal]
  congr 1
  dsimp only [R]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hv₁', Real.log_rpow hv₂',
    Real.log_sqrt hσ.le, Real.log_exp]
  field_simp [hsub₁, hsub₂, hσ.ne']
  ring

/-- **Infinite Rényi divergence of univariate Gaussians at or beyond the variance threshold
($\alpha > 1$, $\sigma_\alpha^2 \le 0$)**: for nonzero variances `v₁, v₂ ≠ 0` and supercritical
order `1 < α` satisfying `(1 - α) * v₁ + α * v₂ ≤ 0`,
`renyiDiv (ENNReal.ofReal α) (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ∞`. -/
theorem renyiDiv_gaussianReal_of_nonpos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {α : ℝ} (hα : 1 < α)
    (hσ : (1 - α) * (v₁ : ℝ) + α * (v₂ : ℝ) ≤ 0) :
    renyiDiv (ENNReal.ofReal α) (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ∞ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hpos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hα)
  rw [renyiDiv_ofReal hα₀ hα.ne', hellingerIntegral_gaussianReal_of_nonpos m₁ m₂ hv₁ hv₂ hα₀ hσ,
    ENNReal.log_top, EReal.coe_mul_top_of_pos hpos, EReal.toENNReal_top]

/-- **Standard-deviation parameterization of supercritical univariate Gaussian Rényi divergence
($\sigma_q^2 > 0$)**: for means `μ₁, μ₂`, positive standard deviations `0 < σ₁`, `0 < σ₂`, and
order `1 < q` with `0 < (1 - q) * σ₁ ^ 2 + q * σ₂ ^ 2`, the Rényi divergence between
`gaussianReal μ₁ (Real.toNNReal (σ₁ ^ 2))` and `gaussianReal μ₂ (Real.toNNReal (σ₂ ^ 2))` equals
the closed-form expression in terms of `σ₁` and `σ₂`. -/
theorem renyiDiv_gaussianReal_stdDev_of_pos (μ₁ μ₂ : ℝ) {σ₁ σ₂ q : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hq : 1 < q)
    (hσq : 0 < (1 - q) * σ₁ ^ 2 + q * σ₂ ^ 2) :
    renyiDiv (ENNReal.ofReal q) (gaussianReal μ₁ (Real.toNNReal (σ₁ ^ 2)))
        (gaussianReal μ₂ (Real.toNNReal (σ₂ ^ 2))) =
      ENNReal.ofReal (q * (μ₁ - μ₂) ^ 2 / (2 * ((1 - q) * σ₁ ^ 2 + q * σ₂ ^ 2)) +
        (1 - q)⁻¹ * Real.log (Real.sqrt ((1 - q) * σ₁ ^ 2 + q * σ₂ ^ 2) /
          (σ₁ ^ (1 - q) * σ₂ ^ q))) := by
  have hv₁ : Real.toNNReal (σ₁ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ₁)).ne'
  have hv₂ : Real.toNNReal (σ₂ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ₂)).ne'
  have hc₁ : ((Real.toNNReal (σ₁ ^ 2) : ℝ≥0) : ℝ) = σ₁ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ₁)
  have hc₂ : ((Real.toNNReal (σ₂ ^ 2) : ℝ≥0) : ℝ) = σ₂ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ₂)
  have hσq' : 0 < (1 - q) * ((Real.toNNReal (σ₁ ^ 2) : ℝ≥0) : ℝ) +
      q * ((Real.toNNReal (σ₂ ^ 2) : ℝ≥0) : ℝ) := by rwa [hc₁, hc₂]
  rw [renyiDiv_gaussianReal_of_pos μ₁ μ₂ hv₁ hv₂ (zero_lt_one.trans hq) hq.ne' hσq', hc₁, hc₂]
  congr 1
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_sqrt hσq.le,
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hσ₁, Real.log_rpow hσ₂,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **Standard-deviation parameterization of supercritical univariate Gaussian Rényi divergence
($\sigma_q^2 \le 0$)**: for means `μ₁, μ₂`, positive standard deviations `0 < σ₁`, `0 < σ₂`, and
order `1 < q` with `(1 - q) * σ₁ ^ 2 + q * σ₂ ^ 2 ≤ 0`, the Rényi divergence equals `∞`. -/
theorem renyiDiv_gaussianReal_stdDev_of_nonpos (μ₁ μ₂ : ℝ) {σ₁ σ₂ q : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hq : 1 < q)
    (hσq : (1 - q) * σ₁ ^ 2 + q * σ₂ ^ 2 ≤ 0) :
    renyiDiv (ENNReal.ofReal q) (gaussianReal μ₁ (Real.toNNReal (σ₁ ^ 2)))
        (gaussianReal μ₂ (Real.toNNReal (σ₂ ^ 2))) = ∞ := by
  have hv₁ : Real.toNNReal (σ₁ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ₁)).ne'
  have hv₂ : Real.toNNReal (σ₂ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ₂)).ne'
  have hc₁ : ((Real.toNNReal (σ₁ ^ 2) : ℝ≥0) : ℝ) = σ₁ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ₁)
  have hc₂ : ((Real.toNNReal (σ₂ ^ 2) : ℝ≥0) : ℝ) = σ₂ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ₂)
  exact renyiDiv_gaussianReal_of_nonpos μ₁ μ₂ hv₁ hv₂ hq (by rwa [hc₁, hc₂])

/-- **Equal-variance univariate Gaussian Rényi divergence across all positive orders**: for any
common nonzero variance `v ≠ 0`, means `m₁, m₂ : ℝ`, and positive order `0 < q` (including `q = 1`),
`renyiDiv (ENNReal.ofReal q) (gaussianReal m₁ v) (gaussianReal m₂ v) =
  ENNReal.ofReal (q * (m₁ - m₂) ^ 2 / (2 * v))`. -/
theorem renyiDiv_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ}
    (hq : 0 < q) :
    renyiDiv (ENNReal.ofReal q) (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal (q * (m₁ - m₂) ^ 2 / (2 * (v : ℝ))) := by
  rcases eq_or_ne q 1 with rfl | hq₁
  · rw [ENNReal.ofReal_one, renyiDiv_one, klDiv_gaussianReal_same_var m₁ m₂ hv, one_mul]
  · have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hs : (1 - q) * (v : ℝ) + q * (v : ℝ) = (v : ℝ) := by ring
    have hσ : 0 < (1 - q) * (v : ℝ) + q * (v : ℝ) := hs.symm ▸ hv'
    rw [renyiDiv_gaussianReal_of_pos m₁ m₂ hv hv hq hq₁ hσ, hs]
    congr 1
    ring

end UnivariateGaussian

/-! ### Equal-covariance and isotropic multivariate Gaussian Rényi divergence -/

section MultivariateGaussian

private lemma renyiDiv_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u₁ u₂ : EuclideanSpace ℝ ι) {q : ℝ} (hq : 0 < q) :
    renyiDiv (ENNReal.ofReal q)
        (multivariateGaussian u₁ (1 : Matrix ι ι ℝ))
        (multivariateGaussian u₂ (1 : Matrix ι ι ℝ)) =
      ENNReal.ofReal (q * ‖u₁ - u₂‖ ^ 2 / 2) := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.toMeasurableEquiv
  have he : (e : (ι → ℝ) → EuclideanSpace ℝ ι) = WithLp.toLp 2 := rfl
  rw [multivariateGaussian_one_eq_map_pi u₁, multivariateGaussian_one_eq_map_pi u₂, ← he,
    renyiDiv_map_measurableEquiv _ e,
    renyiDiv_pi _ _ (ENNReal.ofReal_pos.mpr hq).ne']
  have hcoord : ∀ i : ι,
      renyiDiv (ENNReal.ofReal q) (gaussianReal (u₁ i) 1) (gaussianReal (u₂ i) 1) =
        ENNReal.ofReal (q * (u₁ i - u₂ i) ^ 2 / 2) := fun i ↦ by
    simpa using renyiDiv_gaussianReal_same_var (u₁ i) (u₂ i) one_ne_zero hq
  simp_rw [hcoord]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
  congr 1
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Finset.mul_sum, Finset.sum_div]

/-- **Equal-covariance multivariate Gaussian Rényi divergence**: for any finite index type `ι`,
mean vectors `m₁, m₂ : EuclideanSpace ℝ ι`, positive-definite covariance matrix `S : Matrix ι ι ℝ`
(`S.PosDef`), and positive order `0 < q`,
`renyiDiv (ENNReal.ofReal q) (multivariateGaussian m₁ S) (multivariateGaussian m₂ S)` equals
`ENNReal.ofReal (q * ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ / 2)`. -/
theorem renyiDiv_multivariateGaussian_same_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ} (hq : 0 < q) :
    renyiDiv (ENNReal.ofReal q) (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) =
      ENNReal.ofReal (q * ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ / 2) := by
  obtain ⟨C, hC⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  let L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (C : Matrix ι ι ℝ).toEuclideanCLE C.det_ne_zero
  let eL : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := L.toHomeomorph.toMeasurableEquiv
  have hmap : ∀ m : EuclideanSpace ℝ ι,
      (multivariateGaussian (L.symm m) (1 : Matrix ι ι ℝ)).map eL =
        multivariateGaussian m S := fun m ↦ by
    have hfun : (eL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        fun x ↦ (C : Matrix ι ι ℝ).toEuclideanLin x + 0 := by
      ext x i
      simp [eL, L, Matrix.toEuclideanCLE_apply]
    have hLm : (C : Matrix ι ι ℝ).toEuclideanLin (L.symm m) + 0 = m := by
      rw [add_zero, ← Matrix.toEuclideanCLE_apply (C : Matrix ι ι ℝ) C.det_ne_zero]
      exact L.apply_symm_apply m
    rw [hfun, map_affine_multivariateGaussian (L.symm m) Matrix.PosSemidef.one (C : Matrix ι ι ℝ) 0,
      Matrix.mul_one, hC, hLm]
  rw [← hmap m₁, ← hmap m₂, renyiDiv_map_measurableEquiv _ eL,
    renyiDiv_multivariateGaussian_one (L.symm m₁) (L.symm m₂) hq]
  congr 1
  have hnorm : ‖L.symm m₁ - L.symm m₂‖ ^ 2 = ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
    rw [norm_sub_rev, ← map_sub, ← real_inner_self_eq_norm_sq]
    have hsymm : L.symm (m₂ - m₁) = (C : Matrix ι ι ℝ)⁻¹.toEuclideanLin (m₂ - m₁) :=
      Matrix.toEuclideanCLE_symm_apply (C : Matrix ι ι ℝ) C.det_ne_zero (m₂ - m₁)
    have hconj : ((C : Matrix ι ι ℝ)⁻¹).conjTranspose * 1 * (C : Matrix ι ι ℝ)⁻¹ = S⁻¹ := by
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hC]
    rw [hsymm, ← hconj, ← Matrix.inner_toEuclideanLin_toEuclideanLin (C : Matrix ι ι ℝ)⁻¹ 1]
    simp
  rw [hnorm]

/-- **Isotropic multivariate Gaussian Rényi divergence**: for any finite index type `ι`, mean
vectors `m₁, m₂ : EuclideanSpace ℝ ι`, nonzero scale `σ ≠ 0`, and positive order `0 < q`,
`renyiDiv (ENNReal.ofReal q)` between `multivariateGaussian m₁ ((σ ^ 2) • 1)` and
`multivariateGaussian m₂ ((σ ^ 2) • 1)` equals `ENNReal.ofReal (q * ‖m₁ - m₂‖ ^ 2 / (2 * σ ^ 2))`.
-/
theorem renyiDiv_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {σ q : ℝ} (hσ : σ ≠ 0) (hq : 0 < q) :
    renyiDiv (ENNReal.ofReal q)
        (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (q * ‖m₁ - m₂‖ ^ 2 / (2 * σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hσ2
  have hinv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2.ne', Matrix.mul_one, one_smul]
  have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin (m₂ - m₁) = m₂ - m₁ := by simp
  rw [renyiDiv_multivariateGaussian_same_cov m₁ m₂ hpos hq, hinv]
  congr 1
  rw [map_smul, LinearMap.smul_apply, h1, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sub_rev]
  field_simp [hσ2.ne']

end MultivariateGaussian

/-! ### Asymmetry and variance-threshold sharpness witness at order $2$ -/

section Witnesses

/-- Concrete order-$2$ Gaussian evaluations demonstrating asymmetry of Rényi divergence and
sharpness of the supercritical variance threshold `(1 - α) * v₁ + α * v₂ > 0`:
`renyiDiv 2 (gaussianReal 0 1) (gaussianReal 0 2) = ENNReal.ofReal (2⁻¹ * Real.log (4 / 3))` with
`0 < renyiDiv 2 (gaussianReal 0 1) (gaussianReal 0 2) < ∞`, whereas reversing the two laws hits the
critical boundary `(1 - 2) * 2 + 2 * 1 = 0` and gives
`renyiDiv 2 (gaussianReal 0 2) (gaussianReal 0 1) = ∞`. -/
theorem renyiDiv_two_gaussianReal_one_two_and_two_one :
    renyiDiv 2 (gaussianReal 0 1) (gaussianReal 0 2) = ENNReal.ofReal (2⁻¹ * Real.log (4 / 3)) ∧
    0 < renyiDiv 2 (gaussianReal 0 1) (gaussianReal 0 2) ∧
    renyiDiv 2 (gaussianReal 0 1) (gaussianReal 0 2) < ∞ ∧
    renyiDiv 2 (gaussianReal 0 2) (gaussianReal 0 1) = ∞ := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hval : renyiDiv 2 (gaussianReal 0 1) (gaussianReal 0 2) =
      ENNReal.ofReal (2⁻¹ * Real.log (4 / 3)) := by
    rw [h2, renyiDiv_gaussianReal_of_pos 0 0 one_ne_zero two_ne_zero zero_lt_two
      (by norm_num) (by norm_num)]
    congr 1
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow, Nat.cast_ofNat]
    rw [NNReal.coe_one, NNReal.coe_ofNat, Real.log_one,
      show (1 - 2) * (1 : ℝ) + 2 * 2 = 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), hlog4]
    ring
  have hne : gaussianReal 0 1 ≠ gaussianReal 0 2 := by
    rw [ne_eq, gaussianReal_ext_iff]
    norm_num
  refine ⟨hval, pos_iff_ne_zero.mpr (mt (renyiDiv_eq_zero_iff two_ne_zero).mp hne),
    hval ▸ ENNReal.ofReal_lt_top, ?_⟩
  rw [h2]
  exact renyiDiv_gaussianReal_of_nonpos 0 0 two_ne_zero one_ne_zero one_lt_two (by norm_num)

end Witnesses

end InformationTheory

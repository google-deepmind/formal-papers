module

public import PaperLib.Statistics.Bayesian.MeanSquareError
public import PaperLib.Statistics.Bayesian.NaiveBayes
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Diagonal Gaussian Conjugate Posteriors, Conditional Distributions, and Linear Shrinkage

Conjugate Bayesian inference, regular conditional distributions, conditional expectations, and
mean-square error optimality for finite-dimensional additive Gaussian observation models
$Z = X + N$ with independent coordinatewise Gaussian prior $X$ and centered Gaussian noise $N$,
both unconditionally and conditionally given an auxiliary context variable $C$.

## Main declarations

* `ProbabilityTheory.diagonalGaussianPosteriorMean`,
  `ProbabilityTheory.diagonalGaussianPosteriorVar`,
  `ProbabilityTheory.diagonalGaussianPosteriorKernel`,
  `ProbabilityTheory.instIsMarkovKernelDiagonalGaussianPosteriorKernel`: closed-form diagonal
  posterior mean, posterior variance, and posterior Markov kernel on `ι → ℝ`.
* `ProbabilityTheory.diagonalGaussianPDFReal_mul_noise`,
  `ProbabilityTheory.pi_gaussianReal_eq_withDensity_diagonalGaussianPDFReal`,
  `ProbabilityTheory.memLp_id_pi_gaussianReal`, `ProbabilityTheory.integrable_id_pi_gaussianReal`,
  `ProbabilityTheory.integral_id_pi_gaussianReal`,
  `ProbabilityTheory.integral_diagonalGaussianPosteriorKernel`: density factorization, product
  Lebesgue density representation, finite moments, and posterior kernel mean evaluation.
* `ProbabilityTheory.map_add_diagonal_gaussian`,
  `ProbabilityTheory.condDistrib_add_diagonal_gaussian`,
  `ProbabilityTheory.integral_condDistrib_add_diagonal_gaussian`,
  `ProbabilityTheory.condExp_add_diagonal_gaussian`,
  `ProbabilityTheory.condDistrib_pair_add_diagonal_gaussian`,
  `ProbabilityTheory.integral_condDistrib_pair_add_diagonal_gaussian`,
  `ProbabilityTheory.condExp_pair_add_diagonal_gaussian`: marginal law, regular conditional
  distributions, posterior means, and conditional expectations unconditionally and given
  `(C, X + N)`.
* `ProbabilityTheory.integral_norm_sub_diagonalGaussianPosteriorMean_sq_le`,
  `ProbabilityTheory.integral_norm_sub_sq_eq_diagonalGaussianPosteriorMean_iff`,
  `ProbabilityTheory.mmseGiven_add_diagonal_gaussian`,
  `ProbabilityTheory.integral_norm_sub_pair_diagonalGaussianPosteriorMean_sq_le`,
  `ProbabilityTheory.integral_norm_sub_sq_eq_pair_diagonalGaussianPosteriorMean_iff`,
  `ProbabilityTheory.mmseGiven_pair_add_diagonal_gaussian_le`: $L^2$ MMSE optimality
  and uniqueness of linear diagonal Gaussian shrinkage bridged to `ProbabilityTheory.mmseGiven`.
* `ProbabilityTheory.exists_fin_two_diagonalGaussianPosterior_witness`,
  `ProbabilityTheory.exists_bool_context_diagonalGaussianPosterior_witness`,
  `ProbabilityTheory.exists_zero_variance_diagonalGaussian_sharpness_witness`: non-vacuity and
  variance-positivity sharpness witnesses.

## References

* Brieuc Le roux Tardif, *Price Information Is Not Enough: Ordering and Decision Rules in
  Storage Bidding*, arXiv:2608.08377 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Posterior mean, posterior variance, and pointwise density factorization -/

section PosteriorMeanAndVar

variable {ι : Type*}

/-- Coordinatewise conjugate Gaussian posterior mean
$\mu_0(i) + \frac{v_0(i)}{v_0(i) + v_N(i)} (z(i) - \mu_0(i))$. -/
noncomputable def diagonalGaussianPosteriorMean (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0)
    (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ μ₀ i + (v₀ i : ℝ) / ((v₀ i : ℝ) + (vN i : ℝ)) * (z i - μ₀ i)

/-- Unfolding equation for `ProbabilityTheory.diagonalGaussianPosteriorMean`. -/
theorem diagonalGaussianPosteriorMean_def (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) (z : ι → ℝ) :
    diagonalGaussianPosteriorMean μ₀ v₀ vN z =
      fun i ↦ μ₀ i + (v₀ i : ℝ) / ((v₀ i : ℝ) + (vN i : ℝ)) * (z i - μ₀ i) := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.diagonalGaussianPosteriorMean`. -/
@[simp, grind =]
theorem diagonalGaussianPosteriorMean_apply (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) (z : ι → ℝ)
    (i : ι) :
    diagonalGaussianPosteriorMean μ₀ v₀ vN z i =
      μ₀ i + (v₀ i : ℝ) / ((v₀ i : ℝ) + (vN i : ℝ)) * (z i - μ₀ i) := by rfl

/-- Coordinatewise conjugate Gaussian posterior variance $v_0(i) v_N(i) / (v_0(i) + v_N(i))$. -/
noncomputable def diagonalGaussianPosteriorVar (v₀ vN : ι → ℝ≥0) : ι → ℝ≥0 :=
  fun i ↦ (v₀ i * vN i) / (v₀ i + vN i)

/-- Unfolding equation for `ProbabilityTheory.diagonalGaussianPosteriorVar`. -/
theorem diagonalGaussianPosteriorVar_def (v₀ vN : ι → ℝ≥0) :
    diagonalGaussianPosteriorVar v₀ vN = fun i ↦ (v₀ i * vN i) / (v₀ i + vN i) := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.diagonalGaussianPosteriorVar`. -/
@[simp, grind =]
theorem diagonalGaussianPosteriorVar_apply (v₀ vN : ι → ℝ≥0) (i : ι) :
    diagonalGaussianPosteriorVar v₀ vN i = (v₀ i * vN i) / (v₀ i + vN i) := by rfl

/-- The posterior variance is nonzero whenever both prior and noise variances are nonzero. -/
theorem diagonalGaussianPosteriorVar_ne_zero {v₀ vN : ι → ℝ≥0} {i : ι}
    (hv₀ : v₀ i ≠ 0) (hvN : vN i ≠ 0) :
    diagonalGaussianPosteriorVar v₀ vN i ≠ 0 := by
  rw [diagonalGaussianPosteriorVar_apply]
  exact div_ne_zero (mul_ne_zero hv₀ hvN) (add_ne_zero.mpr (Or.inl hv₀))

/-- When the prior variance at coordinate `i` vanishes, the posterior mean equals `μ₀ i`. -/
theorem diagonalGaussianPosteriorMean_zero_priorVar (μ₀ : ι → ℝ) {v₀ : ι → ℝ≥0}
    (vN : ι → ℝ≥0) (z : ι → ℝ) {i : ι} (hv₀ : v₀ i = 0) :
    diagonalGaussianPosteriorMean μ₀ v₀ vN z i = μ₀ i := by
  simp [diagonalGaussianPosteriorMean_apply, hv₀]

/-- When the noise variance at coordinate `i` vanishes and prior variance is positive, the
posterior mean equals the observation `z i`. -/
theorem diagonalGaussianPosteriorMean_zero_noiseVar (μ₀ : ι → ℝ) {v₀ vN : ι → ℝ≥0}
    (z : ι → ℝ) {i : ι} (hv₀ : v₀ i ≠ 0) (hvN : vN i = 0) :
    diagonalGaussianPosteriorMean μ₀ v₀ vN z i = z i := by
  simp [diagonalGaussianPosteriorMean_apply, hvN, div_self (NNReal.coe_ne_zero.mpr hv₀)]

/-- Precision-weighted average formula for `ProbabilityTheory.diagonalGaussianPosteriorMean`. -/
theorem diagonalGaussianPosteriorMean_eq_div (μ₀ : ι → ℝ) {v₀ vN : ι → ℝ≥0} (z : ι → ℝ) {i : ι}
    (hsum : v₀ i ≠ 0 ∨ vN i ≠ 0) :
    diagonalGaussianPosteriorMean μ₀ v₀ vN z i =
      (μ₀ i * (vN i : ℝ) + z i * (v₀ i : ℝ)) / ((v₀ i : ℝ) + (vN i : ℝ)) := by
  have hden : (v₀ i : ℝ) + (vN i : ℝ) ≠ 0 := by
    rcases hsum with h | h
    · exact (add_pos_of_pos_of_nonneg (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h))
      (vN i).val_nonneg).ne'
    · exact (add_pos_of_nonneg_of_pos (v₀ i).val_nonneg (NNReal.coe_pos.mpr
        (pos_iff_ne_zero.mpr h))).ne'
  rw [diagonalGaussianPosteriorMean_apply]
  field_simp [hden]
  ring

/-- Isotropic zero-mean specialization of `ProbabilityTheory.diagonalGaussianPosteriorMean`. -/
theorem diagonalGaussianPosteriorMean_iso_zero_mean (s₀ sN : ℝ≥0) (z : ι → ℝ) :
    diagonalGaussianPosteriorMean 0 (fun _ ↦ s₀) (fun _ ↦ sN) z =
      ((s₀ : ℝ) / ((s₀ : ℝ) + (sN : ℝ))) • z := by
  ext i; simp [diagonalGaussianPosteriorMean_apply]

/-- Isotropic specialization of `ProbabilityTheory.diagonalGaussianPosteriorVar`. -/
theorem diagonalGaussianPosteriorVar_iso (s₀ sN : ℝ≥0) :
    diagonalGaussianPosteriorVar (ι := ι) (fun _ ↦ s₀) (fun _ ↦ sN) =
      fun _ ↦ (s₀ * sN) / (s₀ + sN) := by
  ext i; simp [diagonalGaussianPosteriorVar_apply]

/-- Joint measurability of `ProbabilityTheory.diagonalGaussianPosteriorMean` with respect to
measurable context-dependent prior mean and variance maps. -/
theorem measurable_diagonalGaussianPosteriorMean {γ : Type*} [MeasurableSpace γ]
    {μ₀ : γ → ι → ℝ} {v₀ : γ → ι → ℝ≥0} (vN : ι → ℝ≥0)
    (hμ₀ : Measurable μ₀) (hv₀ : Measurable v₀) :
    Measurable (fun p : γ × (ι → ℝ) ↦
      diagonalGaussianPosteriorMean (μ₀ p.1) (v₀ p.1) vN p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [diagonalGaussianPosteriorMean_apply]
  have hμi : Measurable (fun p : γ × (ι → ℝ) ↦ μ₀ p.1 i) :=
    (measurable_pi_apply i).comp (hμ₀.comp measurable_fst)
  have hvᵢ : Measurable (fun p : γ × (ι → ℝ) ↦ (v₀ p.1 i : ℝ)) :=
    ((measurable_pi_apply i).comp (hv₀.comp measurable_fst)).coe_nnreal_real
  exact hμi.add ((hvᵢ.div (hvᵢ.add measurable_const)).mul
    (((measurable_pi_apply i).comp measurable_snd).sub hμi))

/-- Measurability of `z ↦ diagonalGaussianPosteriorMean μ₀ v₀ vN z`. -/
theorem measurable_diagonalGaussianPosteriorMean_const (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) :
    Measurable (diagonalGaussianPosteriorMean μ₀ v₀ vN) :=
  measurable_pi_iff.mpr fun i ↦ by
    simp only [diagonalGaussianPosteriorMean_apply]
    exact (((measurable_pi_apply i).sub_const _).const_mul _).const_add _

private lemma gaussianPDFReal_mul_noise_scalar (μ₀ : ℝ) {v₀ vN : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hvN : vN ≠ 0) (x z : ℝ) :
    gaussianPDFReal μ₀ v₀ x * gaussianPDFReal 0 vN (z - x) =
      gaussianPDFReal μ₀ (v₀ + vN) z *
        gaussianPDFReal (μ₀ + (v₀ : ℝ) / ((v₀ : ℝ) + (vN : ℝ)) * (z - μ₀))
          ((v₀ * vN) / (v₀ + vN)) x := by
  have hv₀_pos : (0 : ℝ) < v₀ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  have hvN_pos : (0 : ℝ) < vN := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  have hsum_pos : (0 : ℝ) < (v₀ : ℝ) + (vN : ℝ) := add_pos hv₀_pos hvN_pos
  have hpost_pos : (0 : ℝ) < ((v₀ * vN) / (v₀ + vN) : ℝ≥0) := by
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]; positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only; rw [sub_zero]
  have hconst : (√(2 * Real.pi * (v₀ : ℝ)))⁻¹ * (√(2 * Real.pi * (vN : ℝ)))⁻¹ =
      (√(2 * Real.pi * ((v₀ + vN : ℝ≥0) : ℝ)))⁻¹ *
        (√(2 * Real.pi * (((v₀ * vN) / (v₀ + vN) : ℝ≥0) : ℝ)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]; field_simp [hsum_pos.ne']
  have hexp : -(x - μ₀) ^ 2 / (2 * (v₀ : ℝ)) + -(z - x) ^ 2 / (2 * (vN : ℝ)) =
      -(z - μ₀) ^ 2 / (2 * ((v₀ + vN : ℝ≥0) : ℝ)) +
        -(x - (μ₀ + (v₀ : ℝ) / ((v₀ : ℝ) + (vN : ℝ)) * (z - μ₀))) ^ 2 /
          (2 * (((v₀ * vN) / (v₀ + vN) : ℝ≥0) : ℝ)) := by
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]
    field_simp [hv₀_pos.ne', hvN_pos.ne', hsum_pos.ne']; ring
  calc (√(2 * Real.pi * (v₀ : ℝ)))⁻¹ * Real.exp (-(x - μ₀) ^ 2 / (2 * (v₀ : ℝ))) *
        ((√(2 * Real.pi * (vN : ℝ)))⁻¹ * Real.exp (-(z - x) ^ 2 / (2 * (vN : ℝ))))
      = ((√(2 * Real.pi * (v₀ : ℝ)))⁻¹ * (√(2 * Real.pi * (vN : ℝ)))⁻¹) *
          Real.exp (-(x - μ₀) ^ 2 / (2 * (v₀ : ℝ)) + -(z - x) ^ 2 / (2 * (vN : ℝ))) := by
        rw [Real.exp_add]; ring
    _ = ((√(2 * Real.pi * ((v₀ + vN : ℝ≥0) : ℝ)))⁻¹ *
            (√(2 * Real.pi * (((v₀ * vN) / (v₀ + vN) : ℝ≥0) : ℝ)))⁻¹) *
          Real.exp (-(z - μ₀) ^ 2 / (2 * ((v₀ + vN : ℝ≥0) : ℝ)) +
            -(x - (μ₀ + (v₀ : ℝ) / ((v₀ : ℝ) + (vN : ℝ)) * (z - μ₀))) ^ 2 /
              (2 * (((v₀ * vN) / (v₀ + vN) : ℝ≥0) : ℝ))) := by rw [hconst, hexp]
    _ = (√(2 * Real.pi * ((v₀ + vN : ℝ≥0) : ℝ)))⁻¹ *
          Real.exp (-(z - μ₀) ^ 2 / (2 * ((v₀ + vN : ℝ≥0) : ℝ))) *
          ((√(2 * Real.pi * (((v₀ * vN) / (v₀ + vN) : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-(x - (μ₀ + (v₀ : ℝ) / ((v₀ : ℝ) + (vN : ℝ)) * (z - μ₀))) ^ 2 /
              (2 * (((v₀ * vN) / (v₀ + vN) : ℝ≥0) : ℝ)))) := by rw [Real.exp_add]; ring

/-- **Pointwise diagonal Gaussian conjugate density factorization**: multiplying the prior
density `diagonalGaussianPDFReal μ₀ v₀ x` by the additive noise density
`diagonalGaussianPDFReal 0 vN (z - x)` factors into the marginal observation density at `z` and
the conjugate posterior Gaussian density at `x`. -/
theorem diagonalGaussianPDFReal_mul_noise [Fintype ι] (μ₀ : ι → ℝ) {v₀ vN : ι → ℝ≥0}
    (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0) (x z : ι → ℝ) :
    diagonalGaussianPDFReal μ₀ v₀ x * diagonalGaussianPDFReal 0 vN (z - x) =
      diagonalGaussianPDFReal μ₀ (v₀ + vN) z *
        diagonalGaussianPDFReal (diagonalGaussianPosteriorMean μ₀ v₀ vN z)
          (diagonalGaussianPosteriorVar v₀ vN) x := by
  simp only [diagonalGaussianPDFReal_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply,
    diagonalGaussianPosteriorMean_apply, diagonalGaussianPosteriorVar_apply] using
    gaussianPDFReal_mul_noise_scalar (μ₀ i) (hv₀ i) (hvN i) (x i) (z i)

end PosteriorMeanAndVar

/-! ### Posterior Markov kernel, product densities, and moments -/

section KernelAndMoments

private lemma measurable_pi_gaussianReal_comp {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (m : α → ι → ℝ) (v : α → ι → ℝ≥0) (hm : Measurable m) (hv : Measurable v) :
    Measurable (fun a : α ↦ Measure.pi fun i ↦ gaussianReal (m a i) (v a i)) := by
  let ν (i : ι) (a : α) : ProbabilityMeasure ℝ := ⟨gaussianReal (m a i) (v a i), inferInstance⟩
  have hν (i : ι) : Measurable (ν i) := (measurable_gaussianReal.comp
    (((measurable_pi_apply i).comp hm).prodMk ((measurable_pi_apply i).comp hv))).subtype_mk
  have hpi := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν hν
  have heq : (fun a ↦ ((ProbabilityMeasure.pi fun i ↦ ν i a : ProbabilityMeasure (ι → ℝ)) :
      Measure (ι → ℝ))) = fun a ↦ Measure.pi fun i ↦ gaussianReal (m a i) (v a i) := by
    funext a; rw [ProbabilityMeasure.toMeasure_pi]; rfl
  rwa [heq] at hpi

/-- Conjugate diagonal Gaussian posterior Markov kernel sending an observation `z : ι → ℝ` to the
product Gaussian measure with mean `diagonalGaussianPosteriorMean μ₀ v₀ vN z` and variance
`diagonalGaussianPosteriorVar v₀ vN`. -/
noncomputable def diagonalGaussianPosteriorKernel (ι : Type*) [Fintype ι]
    (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) where
  toFun z := Measure.pi fun i ↦
    gaussianReal (diagonalGaussianPosteriorMean μ₀ v₀ vN z i)
      (diagonalGaussianPosteriorVar v₀ vN i)
  measurable' := measurable_pi_gaussianReal_comp
    (diagonalGaussianPosteriorMean μ₀ v₀ vN) (fun _ ↦ diagonalGaussianPosteriorVar v₀ vN)
    (measurable_diagonalGaussianPosteriorMean_const μ₀ v₀ vN) measurable_const

/-- Unfolding equation for `ProbabilityTheory.diagonalGaussianPosteriorKernel`. -/
theorem diagonalGaussianPosteriorKernel_def (ι : Type*) [Fintype ι]
    (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) :
    ⇑(diagonalGaussianPosteriorKernel ι μ₀ v₀ vN) = fun z ↦ Measure.pi fun i ↦
      gaussianReal (diagonalGaussianPosteriorMean μ₀ v₀ vN z i)
        (diagonalGaussianPosteriorVar v₀ vN i) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.diagonalGaussianPosteriorKernel`. -/
@[simp, grind =]
theorem diagonalGaussianPosteriorKernel_apply (ι : Type*) [Fintype ι]
    (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) (z : ι → ℝ) :
    diagonalGaussianPosteriorKernel ι μ₀ v₀ vN z = Measure.pi fun i ↦
      gaussianReal (diagonalGaussianPosteriorMean μ₀ v₀ vN z i)
        (diagonalGaussianPosteriorVar v₀ vN i) := by rfl

variable {ι : Type*} [Fintype ι]

/-- `ProbabilityTheory.diagonalGaussianPosteriorKernel` is a Markov kernel. -/
instance instIsMarkovKernelDiagonalGaussianPosteriorKernel
    (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) :
    IsMarkovKernel (diagonalGaussianPosteriorKernel ι μ₀ v₀ vN) :=
  ⟨fun z ↦ by rw [diagonalGaussianPosteriorKernel_apply]; infer_instance⟩

/-- Lebesgue density representation of a finite product of non-degenerate univariate Gaussian
distributions via `ProbabilityTheory.diagonalGaussianPDFReal`. -/
theorem pi_gaussianReal_eq_withDensity_diagonalGaussianPDFReal (μ : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i ↦ gaussianReal (μ i) (v i)) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (diagonalGaussianPDFReal μ v x)) := by
  have hfam : (fun i ↦ gaussianReal (μ i) (v i)) =
      fun i ↦ (volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (gaussianPDFReal (μ i) (v i) t)) :=
    funext fun i ↦ by rw [gaussianReal_of_var_ne_zero (μ i) (hv i), gaussianPDF_def]
  have hsf (i : ι) : SigmaFinite ((volume : Measure ℝ).withDensity
      (fun t ↦ ENNReal.ofReal (gaussianPDFReal (μ i) (v i) t))) := by
    rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero (μ i) (hv i)]; infer_instance
  rw [hfam, TauCeti.pi_withDensity (fun _ : ι ↦ (volume : Measure ℝ))
    (fun i ↦ (measurable_gaussianPDFReal (μ i) (v i)).ennreal_ofReal), volume_pi]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [diagonalGaussianPDFReal_apply,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg (μ i) (v i) (x i)]

/-- The identity map on `ι → ℝ` belongs to $L^p$ for every finite $p \in \mathbb{R}_{\ge 0}$
under any finite product of univariate Gaussian laws. -/
theorem memLp_id_pi_gaussianReal (μ : ι → ℝ) (v : ι → ℝ≥0) (p : ℝ≥0) :
    MemLp (id : (ι → ℝ) → ι → ℝ) p (Measure.pi fun i ↦ gaussianReal (μ i) (v i)) :=
  memLp_pi_iff.mpr fun i ↦ (memLp_id_gaussianReal (μ := μ i) (v := v i) p).comp_measurePreserving
    (measurePreserving_eval (μ := fun i ↦ gaussianReal (μ i) (v i)) i)

/-- The identity map on `ι → ℝ` is integrable under any finite product of Gaussian laws. -/
theorem integrable_id_pi_gaussianReal (μ : ι → ℝ) (v : ι → ℝ≥0) :
    Integrable (id : (ι → ℝ) → ι → ℝ) (Measure.pi fun i ↦ gaussianReal (μ i) (v i)) :=
  memLp_one_iff_integrable.mp (by simpa using memLp_id_pi_gaussianReal μ v 1)

/-- The expectation of the identity map under `Measure.pi (fun i ↦ gaussianReal (μ i) (v i))`
equals the mean vector `μ`. -/
theorem integral_id_pi_gaussianReal (μ : ι → ℝ) (v : ι → ℝ≥0) :
    ∫ x : ι → ℝ, x ∂(Measure.pi fun i ↦ gaussianReal (μ i) (v i)) = μ := by
  have hint := integrable_id_pi_gaussianReal μ v
  ext i
  change (∫ x : ι → ℝ, id x ∂(Measure.pi fun i ↦ gaussianReal (μ i) (v i))) i = μ i
  rw [MeasureTheory.eval_integral (fun j ↦ hint.eval j) i]
  have hmp := measurePreserving_eval (μ := fun j ↦ gaussianReal (μ j) (v j)) i
  calc ∫ x : ι → ℝ, x i ∂(Measure.pi fun j ↦ gaussianReal (μ j) (v j))
      = ∫ y : ℝ, y ∂Measure.map (Function.eval i)
          (Measure.pi fun j ↦ gaussianReal (μ j) (v j)) :=
        (integral_map (measurable_pi_apply (X := fun _ : ι ↦ ℝ) i).aemeasurable
          (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)).symm
    _ = ∫ y : ℝ, y ∂gaussianReal (μ i) (v i) := by rw [hmp.map_eq]
    _ = μ i := integral_id_gaussianReal

/-- The expectation under `ProbabilityTheory.diagonalGaussianPosteriorKernel` equals
`ProbabilityTheory.diagonalGaussianPosteriorMean` for all variance vectors `v₀, vN`. -/
theorem integral_diagonalGaussianPosteriorKernel (μ₀ : ι → ℝ) (v₀ vN : ι → ℝ≥0) (z : ι → ℝ) :
    ∫ x : ι → ℝ, x ∂(diagonalGaussianPosteriorKernel ι μ₀ v₀ vN z) =
      diagonalGaussianPosteriorMean μ₀ v₀ vN z := by
  rw [diagonalGaussianPosteriorKernel_apply]
  exact integral_id_pi_gaussianReal _ _

private lemma lintegral_lintegral_add_pi_gaussianReal
    (μ₀ : ι → ℝ) {v₀ vN : ι → ℝ≥0} (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    {f : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ x : ι → ℝ, ∫⁻ n : ι → ℝ, f (x + n) x
        ∂(Measure.pi fun i ↦ gaussianReal 0 (vN i))
        ∂(Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i)) =
      ∫⁻ z : ι → ℝ, ∫⁻ x : ι → ℝ, f z x
          ∂(diagonalGaussianPosteriorKernel ι μ₀ v₀ vN z)
          ∂(Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i + vN i)) := by
  have hsum_ne : ∀ i, (v₀ + vN) i ≠ 0 := fun i ↦ add_ne_zero.mpr (Or.inl (hv₀ i))
  have hpost_ne : ∀ i, diagonalGaussianPosteriorVar v₀ vN i ≠ 0 :=
    fun i ↦ diagonalGaussianPosteriorVar_ne_zero (hv₀ i) (hvN i)
  have hprior_wd := pi_gaussianReal_eq_withDensity_diagonalGaussianPDFReal μ₀ hv₀
  have hnoise_wd : Measure.pi (fun i ↦ gaussianReal (0 : ℝ) (vN i)) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (diagonalGaussianPDFReal 0 vN x)) := by
    simpa only [Pi.zero_apply] using
      pi_gaussianReal_eq_withDensity_diagonalGaussianPDFReal (0 : ι → ℝ) hvN
  have hmarg_wd : Measure.pi (fun i ↦ gaussianReal (μ₀ i) (v₀ i + vN i)) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (diagonalGaussianPDFReal μ₀ (v₀ + vN) x)) :=
    pi_gaussianReal_eq_withDensity_diagonalGaussianPDFReal μ₀ hsum_ne
  have hmeas_pdf (m : ι → ℝ) (v : ι → ℝ≥0) :
      Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (diagonalGaussianPDFReal m v x)) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDFReal (m i) (v i)).comp (measurable_pi_apply i)).ennreal_ofReal
  have hleft_meas : Measurable (fun x : ι → ℝ ↦
      ∫⁻ n : ι → ℝ, f (x + n) x ∂(Measure.pi fun i ↦ gaussianReal 0 (vN i))) :=
    (hf.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)).lintegral_prod_right'
  rw [hprior_wd, lintegral_withDensity_eq_lintegral_mul _ (hmeas_pdf μ₀ v₀) hleft_meas]
  dsimp only [Pi.mul_apply]
  have hinner (x : ι → ℝ) :
      ∫⁻ n : ι → ℝ, f (x + n) x ∂(Measure.pi fun i ↦ gaussianReal 0 (vN i)) =
        ∫⁻ z : ι → ℝ, ENNReal.ofReal (diagonalGaussianPDFReal 0 vN (z - x)) * f z x := by
    have hfn : Measurable (fun n : ι → ℝ ↦ f (x + n) x) :=
      hf.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    rw [hnoise_wd, lintegral_withDensity_eq_lintegral_mul _ (hmeas_pdf 0 vN) hfn]
    dsimp only [Pi.mul_apply]
    simpa only [add_sub_cancel_left] using lintegral_add_left_eq_self
      (μ := (volume : Measure (ι → ℝ)))
      (fun z ↦ ENNReal.ofReal (diagonalGaussianPDFReal 0 vN (z - x)) * f z x) x
  simp_rw [hinner]
  have hpull (x : ι → ℝ) : ENNReal.ofReal (diagonalGaussianPDFReal μ₀ v₀ x) *
        ∫⁻ z : ι → ℝ, ENNReal.ofReal (diagonalGaussianPDFReal 0 vN (z - x)) * f z x =
      ∫⁻ z : ι → ℝ, ENNReal.ofReal (diagonalGaussianPDFReal μ₀ v₀ x) *
        (ENNReal.ofReal (diagonalGaussianPDFReal 0 vN (z - x)) * f z x) :=
    (lintegral_const_mul _ (((hmeas_pdf 0 vN).comp (measurable_id.sub measurable_const)).mul
      (hf.comp (measurable_id.prodMk measurable_const)))).symm
  simp_rw [hpull]
  rw [lintegral_lintegral_swap (((hmeas_pdf μ₀ v₀).comp measurable_fst).mul
    (((hmeas_pdf 0 vN).comp (measurable_snd.sub measurable_fst)).mul
      (hf.comp (measurable_snd.prodMk measurable_fst)))).aemeasurable,
    hmarg_wd, lintegral_withDensity_eq_lintegral_mul _ (hmeas_pdf μ₀ (v₀ + vN))
      hf.lintegral_kernel_prod_right]
  refine lintegral_congr fun z ↦ ?_
  dsimp only [Pi.mul_apply]
  have hfx : Measurable (fun x : ι → ℝ ↦ f z x) := hf.comp (measurable_const.prodMk measurable_id)
  have hpz : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (diagonalGaussianPDFReal
      (diagonalGaussianPosteriorMean μ₀ v₀ vN z) (diagonalGaussianPosteriorVar v₀ vN) x)) :=
    hmeas_pdf _ _
  have hpzf : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (diagonalGaussianPDFReal
      (diagonalGaussianPosteriorMean μ₀ v₀ vN z) (diagonalGaussianPosteriorVar v₀ vN) x) *
      f z x) := hpz.mul hfx
  rw [diagonalGaussianPosteriorKernel_apply,
    pi_gaussianReal_eq_withDensity_diagonalGaussianPDFReal _ hpost_ne,
    lintegral_withDensity_eq_lintegral_mul _ hpz hfx]
  dsimp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ hpzf]
  refine lintegral_congr fun x ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (diagonalGaussianPDFReal_nonneg μ₀ v₀ x),
    diagonalGaussianPDFReal_mul_noise μ₀ hv₀ hvN x z,
    ENNReal.ofReal_mul (diagonalGaussianPDFReal_nonneg μ₀ (v₀ + vN) z), mul_assoc]

end KernelAndMoments

/-! ### Unconditional and contextual conjugate Bayesian posterior theorems -/

section CondDistribTheorems

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι]

/-- **Marginal law of additive diagonal Gaussian observations**: for independent diagonal
Gaussian variables $X \sim \bigotimes_i \mathcal{N}(\mu_0(i), v_0(i))$ and
$N \sim \bigotimes_i \mathcal{N}(0, v_N(i))$ with positive variances, $X + N$ has law
$\bigotimes_i \mathcal{N}(\mu_0(i), v_0(i) + v_N(i))$. -/
theorem map_add_diagonal_gaussian {μ₀ : ι → ℝ} {v₀ vN : ι → ℝ≥0} {X N : Ω → ι → ℝ}
    (hX : Measurable X) (hN : Measurable N)
    (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i))
    (hN_law : P.map N = Measure.pi fun i ↦ gaussianReal 0 (vN i))
    (hind : IndepFun X N P) (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0) :
    P.map (fun ω ↦ X ω + N ω) = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i + vN i) := by
  have hprod : P.map (fun ω ↦ (X ω, N ω)) =
      (Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i)).prod
        (Measure.pi fun i ↦ gaussianReal 0 (vN i)) := by
    rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable, hX_law, hN_law]
  have hXN : Measurable (fun ω ↦ X ω + N ω) := hX.add hN
  have hφ : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  ext s hs
  rw [← lintegral_indicator_one hs (μ := P.map (fun ω ↦ X ω + N ω)),
    ← lintegral_indicator_one hs (μ := Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i + vN i)),
    lintegral_map (measurable_one.indicator hs) hXN]
  have hφs : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      s.indicator (1 : (ι → ℝ) → ℝ≥0∞) (p.1 + p.2)) :=
    (measurable_one.indicator hs).comp hφ
  have h1 := lintegral_map (μ := P) hφs (hX.prodMk hN)
  dsimp only at h1
  rw [hprod, lintegral_prod _ hφs.aemeasurable] at h1
  rw [← h1, lintegral_lintegral_add_pi_gaussianReal μ₀ hv₀ hvN
    (f := fun z _ ↦ s.indicator (1 : (ι → ℝ) → ℝ≥0∞) z)
    ((measurable_one.indicator hs).comp measurable_fst)]
  simp only [lintegral_const, measure_univ, mul_one]

/-- **Unconditional diagonal Gaussian regular conditional distribution**: for independent
$X \sim \bigotimes_i \mathcal{N}(\mu_0(i), v_0(i))$ and
$N \sim \bigotimes_i \mathcal{N}(0, v_N(i))$ with positive variances, the regular conditional
distribution `condDistrib X (fun ω ↦ X ω + N ω) P` coincides almost surely with
`ProbabilityTheory.diagonalGaussianPosteriorKernel`. -/
theorem condDistrib_add_diagonal_gaussian {μ₀ : ι → ℝ} {v₀ vN : ι → ℝ≥0} {X N : Ω → ι → ℝ}
    (hX : Measurable X) (hN : Measurable N)
    (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i))
    (hN_law : P.map N = Measure.pi fun i ↦ gaussianReal 0 (vN i))
    (hind : IndepFun X N P) (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0) :
    condDistrib X (fun ω ↦ X ω + N ω) P =ᵐ[P.map (fun ω ↦ X ω + N ω)]
      diagonalGaussianPosteriorKernel ι μ₀ v₀ vN := by
  have hXN : Measurable (fun ω ↦ X ω + N ω) := hX.add hN
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hXN hX ?_
  have hprod : P.map (fun ω ↦ (X ω, N ω)) =
      (Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i)).prod
        (Measure.pi fun i ↦ gaussianReal 0 (vN i)) := by
    rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable, hX_law, hN_law]
  have hmarg := map_add_diagonal_gaussian hX hN hX_law hN_law hind hv₀ hvN
  have hφ : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ (p.1 + p.2, p.1)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_fst
  ext A hA
  rw [← lintegral_indicator_one hA (μ := P.map (fun ω ↦ (X ω + N ω, X ω))),
    lintegral_map (measurable_one.indicator hA) (hXN.prodMk hX)]
  have hφA : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      A.indicator (1 : ((ι → ℝ) × (ι → ℝ)) → ℝ≥0∞) (p.1 + p.2, p.1)) :=
    (measurable_one.indicator hA).comp hφ
  have h1 := lintegral_map (μ := P) hφA (hX.prodMk hN)
  dsimp only at h1
  rw [hprod, lintegral_prod _ hφA.aemeasurable] at h1
  rw [← h1, lintegral_lintegral_add_pi_gaussianReal μ₀ hv₀ hvN
    (f := fun z x ↦ A.indicator (1 : ((ι → ℝ) × (ι → ℝ)) → ℝ≥0∞) (z, x))
    (measurable_one.indicator hA), ← hmarg, Measure.compProd_apply hA]
  refine lintegral_congr fun z ↦ ?_
  rw [← lintegral_indicator_one
    (hA.preimage (measurable_const.prodMk measurable_id : Measurable (Prod.mk z)))]
  exact lintegral_congr fun x ↦ by by_cases h : (z, x) ∈ A <;> simp [h]

/-- **Posterior mean of the unconditional regular conditional distribution**: for almost every
observation $z$ under $P \circ (X + N)^{-1}$, the mean of `condDistrib X (X + N) P z` equals
`ProbabilityTheory.diagonalGaussianPosteriorMean`. -/
theorem integral_condDistrib_add_diagonal_gaussian {μ₀ : ι → ℝ} {v₀ vN : ι → ℝ≥0}
    {X N : Ω → ι → ℝ} (hX : Measurable X) (hN : Measurable N)
    (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i))
    (hN_law : P.map N = Measure.pi fun i ↦ gaussianReal 0 (vN i))
    (hind : IndepFun X N P) (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0) :
    ∀ᵐ z ∂(P.map (fun ω ↦ X ω + N ω)),
      ∫ x, x ∂(condDistrib X (fun ω ↦ X ω + N ω) P z) =
        diagonalGaussianPosteriorMean μ₀ v₀ vN z := by
  filter_upwards [condDistrib_add_diagonal_gaussian hX hN hX_law hN_law hind hv₀ hvN] with z hz
  rw [hz, integral_diagonalGaussianPosteriorKernel]

/-- **Unconditional diagonal Gaussian conditional expectation**: $P[X \mid X + N]$ coincides
almost surely with `diagonalGaussianPosteriorMean μ₀ v₀ vN (X + N)`. -/
theorem condExp_add_diagonal_gaussian {μ₀ : ι → ℝ} {v₀ vN : ι → ℝ≥0} {X N : Ω → ι → ℝ}
    (hX : Measurable X) (hN : Measurable N)
    (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i))
    (hN_law : P.map N = Measure.pi fun i ↦ gaussianReal 0 (vN i))
    (hind : IndepFun X N P) (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0) :
    P[X | MeasurableSpace.comap (fun ω ↦ X ω + N ω) inferInstance] =ᵐ[P]
      fun ω ↦ diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω) := by
  have hX_int : Integrable X P := by
    change Integrable (id ∘ X) P
    rw [← integrable_map_measure aestronglyMeasurable_id hX.aemeasurable, hX_law]
    exact integrable_id_pi_gaussianReal μ₀ v₀
  exact (condExp_ae_eq_integral_condDistrib' (hX.add hN) hX_int).trans
    (ae_of_ae_map (hX.add hN).aemeasurable
      (integral_condDistrib_add_diagonal_gaussian hX hN hX_law hN_law hind hv₀ hvN))

section ConditionalContext

variable {γ : Type*} [MeasurableSpace γ]

private noncomputable def contextPosteriorKernel (μ₀ : γ → ι → ℝ) (v₀ : γ → ι → ℝ≥0)
    (vN : ι → ℝ≥0) (hμ₀ : Measurable μ₀) (hv₀ : Measurable v₀) :
    Kernel (γ × (ι → ℝ)) (ι → ℝ) where
  toFun p := diagonalGaussianPosteriorKernel ι (μ₀ p.1) (v₀ p.1) vN p.2
  measurable' := by
    simp_rw [diagonalGaussianPosteriorKernel_apply]
    refine measurable_pi_gaussianReal_comp
      (fun p : γ × (ι → ℝ) ↦ diagonalGaussianPosteriorMean (μ₀ p.1) (v₀ p.1) vN p.2)
      (fun p : γ × (ι → ℝ) ↦ diagonalGaussianPosteriorVar (v₀ p.1) vN)
      (measurable_diagonalGaussianPosteriorMean vN hμ₀ hv₀) (measurable_pi_iff.mpr fun i ↦ ?_)
    have hvᵢ : Measurable (fun p : γ × (ι → ℝ) ↦ v₀ p.1 i) :=
      (measurable_pi_apply i).comp (hv₀.comp measurable_fst)
    exact (hvᵢ.mul measurable_const).div (hvᵢ.add measurable_const)

private lemma isMarkovKernel_contextPosteriorKernel (μ₀ : γ → ι → ℝ) (v₀ : γ → ι → ℝ≥0)
    (vN : ι → ℝ≥0) (hμ₀ : Measurable μ₀) (hv₀ : Measurable v₀) :
    IsMarkovKernel (contextPosteriorKernel μ₀ v₀ vN hμ₀ hv₀) :=
  ⟨fun p ↦ by
    change IsProbabilityMeasure (diagonalGaussianPosteriorKernel ι (μ₀ p.1) (v₀ p.1) vN p.2)
    infer_instance⟩

/-- **Contextual diagonal Gaussian regular conditional distribution**: if `condDistrib X C P`
equals `c ↦ ⨂ᵢ N(μ₀ c i, v₀ c i)` a.e. with a.e. positive prior variances `v₀ c i`, and
`N ~ ⨂ᵢ N(0, vN i)` is independent of `(C, X)` with positive noise variances `vN i`, then
`condDistrib X (fun ω ↦ (C ω, X ω + N ω)) P` coincides `(P.map (C, X + N))`-almost surely with
`(c, z) ↦ diagonalGaussianPosteriorKernel ι (μ₀ c) (v₀ c) vN z`. -/
theorem condDistrib_pair_add_diagonal_gaussian {C : Ω → γ} {X N : Ω → ι → ℝ}
    {μ₀ : γ → ι → ℝ} {v₀ : γ → ι → ℝ≥0} {vN : ι → ℝ≥0}
    (hC : Measurable C) (hX : AEMeasurable X P)
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ i, v₀ c i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hcond : condDistrib X C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i))
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P) :
    condDistrib X (fun ω ↦ (C ω, X ω + N ω)) P =ᵐ[P.map (fun ω ↦ (C ω, X ω + N ω))]
      fun p ↦ diagonalGaussianPosteriorKernel ι (μ₀ p.1) (v₀ p.1) vN p.2 := by
  classical
  let κ₀ : Kernel γ (ι → ℝ) :=
    { toFun := fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i)
      measurable' := measurable_pi_gaussianReal_comp μ₀ v₀ hμ₀ hv₀_meas }
  have hκ₀ : IsMarkovKernel κ₀ := ⟨fun c ↦ by dsimp [κ₀]; infer_instance⟩
  let κmarg : Kernel γ (ι → ℝ) :=
    { toFun := fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i + vN i)
      measurable' := measurable_pi_gaussianReal_comp μ₀ (fun c i ↦ v₀ c i + vN i) hμ₀
        (measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp hv₀_meas).add measurable_const) }
  have hκmarg : IsMarkovKernel κmarg := ⟨fun c ↦ by dsimp [κmarg]; infer_instance⟩
  let κpost := contextPosteriorKernel μ₀ v₀ vN hμ₀ hv₀_meas
  have hκpost : IsMarkovKernel κpost :=
    isMarkovKernel_contextPosteriorKernel μ₀ v₀ vN hμ₀ hv₀_meas
  have hCX_eq : P.map (fun ω ↦ (C ω, X ω)) = (P.map C) ⊗ₘ κ₀ := by
    rw [← compProd_map_condDistrib hC.aemeasurable hX]
    exact Measure.compProd_congr hcond
  have hCXN_eq : P.map (fun ω ↦ ((C ω, X ω), N ω)) =
      ((P.map C) ⊗ₘ κ₀).prod (Measure.pi fun i ↦ gaussianReal 0 (vN i)) := by
    rw [hind.map_prod_eq_prod_map_map (hC.aemeasurable.prodMk hX) hN_law.aemeasurable,
      hCX_eq, hN_law.map_eq]
  let ψ : (γ × (ι → ℝ)) × (ι → ℝ) → (γ × (ι → ℝ)) × (ι → ℝ) :=
    fun q ↦ ((q.1.1, q.1.2 + q.2), q.1.2)
  have hψ : Measurable ψ := by fun_prop
  have hobs_am : AEMeasurable (fun ω ↦ (C ω, X ω + N ω)) P :=
    hC.aemeasurable.prodMk (hX.add hN_law.aemeasurable)
  have hpair_am : AEMeasurable (fun ω ↦ ((C ω, X ω + N ω), X ω)) P := hobs_am.prodMk hX
  have htriple_am : AEMeasurable (fun ω ↦ ((C ω, X ω), N ω)) P :=
    (hC.aemeasurable.prodMk hX).prodMk hN_law.aemeasurable
  have hjoint_eval : ∀ {A : Set ((γ × (ι → ℝ)) × (ι → ℝ))}, MeasurableSet A →
      P.map (fun ω ↦ ((C ω, X ω + N ω), X ω)) A =
        (((P.map C) ⊗ₘ κmarg) ⊗ₘ κpost) A := by
    intro A hA
    rw [← lintegral_indicator_one hA (μ := P.map (fun ω ↦ ((C ω, X ω + N ω), X ω))),
      lintegral_map' (measurable_one.indicator hA).aemeasurable hpair_am]
    have hψA : Measurable (fun q : (γ × (ι → ℝ)) × (ι → ℝ) ↦ A.indicator 1 (ψ q)) :=
      ((measurable_const : Measurable (fun _ : (γ × (ι → ℝ)) × (ι → ℝ) ↦ (1 : ℝ≥0∞))).indicator
        hA).comp hψ
    have h1 := lintegral_map' (μ := P) hψA.aemeasurable htriple_am
    rw [hCXN_eq, lintegral_prod _ hψA.aemeasurable] at h1
    rw [← h1, Measure.lintegral_compProd hψA.lintegral_prod_right']
    have hcongr : ∀ᵐ c ∂(P.map C),
        (∫⁻ x : ι → ℝ, ∫⁻ n : ι → ℝ, A.indicator 1 ((c, x + n), x)
          ∂(Measure.pi fun i ↦ gaussianReal 0 (vN i)) ∂(κ₀ c)) =
        ∫⁻ z : ι → ℝ, ∫⁻ x : ι → ℝ, A.indicator 1 ((c, z), x)
          ∂(κpost (c, z)) ∂(κmarg c) := by
      filter_upwards [hv₀] with c hc
      exact lintegral_lintegral_add_pi_gaussianReal (μ₀ c) hc hvN
        (f := fun z x ↦ A.indicator 1 ((c, z), x))
        ((measurable_one.indicator hA).comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd))
    have hinner_meas : Measurable (fun p : γ × (ι → ℝ) ↦
        ∫⁻ x : ι → ℝ, A.indicator (1 : ((γ × (ι → ℝ)) × (ι → ℝ)) → ℝ≥0∞) (p, x) ∂κpost p) :=
      Measurable.lintegral_kernel_prod_right
        (f := fun p x ↦ A.indicator (1 : ((γ × (ι → ℝ)) × (ι → ℝ)) → ℝ≥0∞) (p, x))
        (measurable_one.indicator hA)
    rw [lintegral_congr_ae hcongr, ← Measure.lintegral_compProd hinner_meas,
      Measure.compProd_apply hA]
    refine lintegral_congr fun p ↦ ?_
    rw [← lintegral_indicator_one
      (hA.preimage (measurable_const.prodMk measurable_id : Measurable (Prod.mk p)))]
    exact lintegral_congr fun x ↦ by simp [Set.indicator_apply]
  have hmarg_eq : P.map (fun ω ↦ (C ω, X ω + N ω)) = (P.map C) ⊗ₘ κmarg := by
    ext S hS
    have hprod_S : MeasurableSet (S ×ˢ (Set.univ : Set (ι → ℝ))) := hS.prod MeasurableSet.univ
    have hpre_eq : (fun ω ↦ (C ω, X ω + N ω)) ⁻¹' S =
        (fun ω ↦ ((C ω, X ω + N ω), X ω)) ⁻¹' (S ×ˢ Set.univ) := by ext ω; simp
    have hlhs_S : P.map (fun ω ↦ (C ω, X ω + N ω)) S =
        P.map (fun ω ↦ ((C ω, X ω + N ω), X ω)) (S ×ˢ Set.univ) := by
      rw [Measure.map_apply_of_aemeasurable hobs_am hS,
        Measure.map_apply_of_aemeasurable hpair_am hprod_S, hpre_eq]
    rw [hlhs_S, hjoint_eval hprod_S, Measure.compProd_apply hprod_S]
    have hpre (p : γ × (ι → ℝ)) :
        Prod.mk p ⁻¹' (S ×ˢ (Set.univ : Set (ι → ℝ))) = if p ∈ S then Set.univ else ∅ := by
      ext x; by_cases hp : p ∈ S <;> simp [hp]
    simp_rw [hpre]
    have hev : (fun p : γ × (ι → ℝ) ↦ κpost p (if p ∈ S then Set.univ else ∅)) =
        S.indicator 1 := by ext p; by_cases hp : p ∈ S <;> simp [hp]
    rw [hev, lintegral_indicator_one hS]
  exact condDistrib_ae_eq_of_measure_eq_compProd hobs_am hX
    (Measure.ext fun A hA ↦ by rw [hjoint_eval hA, hmarg_eq])

/-- **Posterior mean of the contextual regular conditional distribution**: for almost every
`(c, z)` under `P.map (fun ω ↦ (C ω, X ω + N ω))`, the mean of
`condDistrib X (fun ω ↦ (C ω, X ω + N ω)) P (c, z)` equals
`diagonalGaussianPosteriorMean (μ₀ c) (v₀ c) vN z`. -/
theorem integral_condDistrib_pair_add_diagonal_gaussian {C : Ω → γ} {X N : Ω → ι → ℝ}
    {μ₀ : γ → ι → ℝ} {v₀ : γ → ι → ℝ≥0} {vN : ι → ℝ≥0}
    (hC : Measurable C) (hX : AEMeasurable X P)
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ i, v₀ c i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hcond : condDistrib X C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i))
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P) :
    ∀ᵐ p ∂(P.map (fun ω ↦ (C ω, X ω + N ω))),
      ∫ x, x ∂(condDistrib X (fun ω ↦ (C ω, X ω + N ω)) P p) =
        diagonalGaussianPosteriorMean (μ₀ p.1) (v₀ p.1) vN p.2 := by
  filter_upwards [condDistrib_pair_add_diagonal_gaussian hC hX hμ₀ hv₀_meas hv₀ hvN
    hcond hind hN_law] with p hp
  rw [hp, integral_diagonalGaussianPosteriorKernel]

/-- **Contextual diagonal Gaussian conditional expectation**: for an integrable $X$ satisfying
the contextual Gaussian prior model, $P[X \mid (C, X + N)]$ coincides almost surely with
`diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN (X ω + N ω)`. -/
theorem condExp_pair_add_diagonal_gaussian {C : Ω → γ} {X N : Ω → ι → ℝ}
    {μ₀ : γ → ι → ℝ} {v₀ : γ → ι → ℝ≥0} {vN : ι → ℝ≥0}
    (hC : Measurable C) (hX : Measurable X) (hN : Measurable N)
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ i, v₀ c i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hcond : condDistrib X C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i))
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P)
    (hX_int : Integrable X P) :
    P[X | MeasurableSpace.comap (fun ω ↦ (C ω, X ω + N ω)) inferInstance] =ᵐ[P]
      fun ω ↦ diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN (X ω + N ω) :=
  (condExp_ae_eq_integral_condDistrib' (hC.prodMk (hX.add hN)) hX_int).trans
    (ae_of_ae_map (hC.prodMk (hX.add hN)).aemeasurable
      (integral_condDistrib_pair_add_diagonal_gaussian hC hX.aemeasurable hμ₀ hv₀_meas hv₀ hvN
        hcond hind hN_law))

end ConditionalContext

end CondDistribTheorems

/-! ### Mean-square error optimality of linear diagonal Gaussian shrinkage -/

section MMSEOptimality

section ToLpHelpers

variable {Ω ι : Type*}

private noncomputable def toLpCLM :
    (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap

variable [Fintype ι]

private lemma memLp_toLp_of_memLp [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ι → ℝ} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ (WithLp.toLp 2 (f ω) : EuclideanSpace ℝ ι)) 2 P :=
  (toLpCLM (ι := ι)).comp_memLp' hf

private lemma condExp_toLp_ae_eq [MeasurableSpace Ω] {P : Measure Ω}
    {m : MeasurableSpace Ω} {X M : Ω → ι → ℝ}
    (hX_int : Integrable X P) (hce : P[X | m] =ᵐ[P] M) :
    P[fun ω ↦ (WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) | m] =ᵐ[P]
      fun ω ↦ (WithLp.toLp 2 (M ω) : EuclideanSpace ℝ ι) :=
  ((toLpCLM (ι := ι)).comp_condExp_comm hX_int (m := m)).symm.trans
    (hce.mono fun ω hω ↦ by
      change (toLpCLM (ι := ι)) (P[X | m] ω) = (WithLp.toLp 2 (M ω) : EuclideanSpace ℝ ι)
      exact congrArg (WithLp.toLp 2) hω)

private lemma memLp_two_of_map_pi_gaussianReal [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ : ι → ℝ} {v₀ : ι → ℝ≥0} {X : Ω → ι → ℝ}
    (hX : Measurable X) (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i)) :
    MemLp X 2 P := by
  have h2 : MemLp (id : (ι → ℝ) → ι → ℝ) 2 (P.map X) := by
    rw [hX_law]; exact memLp_id_pi_gaussianReal μ₀ v₀ 2
  exact h2.comp_of_map hX.aemeasurable

private lemma integral_norm_sub_condExp_toLp_le {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {X M Z : Ω → ι → ℝ}
    (hX_mem : MemLp X 2 P) (hce : P[X | m] =ᵐ[P] M)
    (hZm : AEStronglyMeasurable[m] Z P) (hZ : MemLp Z 2 P) :
    ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (M ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P ≤
      ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P := by
  have hX_int := memLp_one_iff_integrable.mp (hX_mem.mono_exponent one_le_two)
  have hle := integral_norm_sub_condExp_sq_le hm (memLp_toLp_of_memLp hX_mem)
    ((toLpCLM (ι := ι)).continuous.comp_aestronglyMeasurable hZm) (memLp_toLp_of_memLp hZ)
  have heq : ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
      P[fun ω ↦ (WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) | m] ω‖ ^ 2 ∂P =
      ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (M ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [condExp_toLp_ae_eq hX_int hce] with ω hω
    rw [hω]
  exact heq.symm.trans_le hle

private lemma integral_norm_sub_condExp_toLp_iff {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {X M Z : Ω → ι → ℝ}
    (hX_mem : MemLp X 2 P) (hce : P[X | m] =ᵐ[P] M)
    (hZm : AEStronglyMeasurable[m] Z P) (hZ : MemLp Z 2 P) :
    ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P =
      ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (M ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P ↔ Z =ᵐ[P] M := by
  have hX_int := memLp_one_iff_integrable.mp (hX_mem.mono_exponent one_le_two)
  have hce_lp := condExp_toLp_ae_eq hX_int hce
  have heq : ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
      P[fun ω ↦ (WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) | m] ω‖ ^ 2 ∂P =
      ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (M ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hce_lp] with ω hω
    rw [hω]
  have hiff := integral_norm_sub_sq_eq_condExp_iff hm (memLp_toLp_of_memLp hX_mem)
    ((toLpCLM (ι := ι)).continuous.comp_aestronglyMeasurable hZm) (memLp_toLp_of_memLp hZ)
  change (∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
      (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P =
      ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        P[fun ω ↦ (WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) | m] ω‖ ^ 2 ∂P) ↔
    (fun ω ↦ (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)) =ᵐ[P]
      P[fun ω ↦ (WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) | m] at hiff
  rw [← heq, hiff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hce_lp] with ω h1 h2
    exact WithLp.toLp_injective 2 (h1.trans h2)
  · filter_upwards [h, hce_lp] with ω h1 h2
    rw [h1, h2]

end ToLpHelpers

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι]

/-- **Unconditional $L^2$ MMSE optimality of diagonal Gaussian linear shrinkage**: among all
$L^2(P)$ estimators `Z` measurable with respect to $\sigma(X + N)$,
`diagonalGaussianPosteriorMean μ₀ v₀ vN (X + N)` minimizes the Euclidean mean-square error. -/
theorem integral_norm_sub_diagonalGaussianPosteriorMean_sq_le
    {μ₀ : ι → ℝ} {v₀ vN : ι → ℝ≥0} {X N Z : Ω → ι → ℝ}
    (hX : Measurable X) (hN : Measurable N)
    (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i))
    (hN_law : P.map N = Measure.pi fun i ↦ gaussianReal 0 (vN i))
    (hind : IndepFun X N P) (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hZm : AEStronglyMeasurable[MeasurableSpace.comap (fun ω ↦ X ω + N ω) inferInstance] Z P)
    (hZ : MemLp Z 2 P) :
    ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω)) :
          EuclideanSpace ℝ ι)‖ ^ 2 ∂P ≤
      ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P :=
  integral_norm_sub_condExp_toLp_le (Measurable.comap_le (show Measurable (fun ω ↦ X ω + N ω)
    from hX.add hN)) (memLp_two_of_map_pi_gaussianReal hX hX_law)
    (condExp_add_diagonal_gaussian hX hN hX_law hN_law hind hv₀ hvN) hZm hZ

/-- **Almost-everywhere uniqueness of the unconditional MMSE-optimal estimator**: an
$L^2(P)$-integrable $\sigma(X + N)$-measurable estimator `Z` attains the minimum mean-square
error if and only if it agrees $P$-a.e. with
`diagonalGaussianPosteriorMean μ₀ v₀ vN (X + N)`. -/
theorem integral_norm_sub_sq_eq_diagonalGaussianPosteriorMean_iff
    {μ₀ : ι → ℝ} {v₀ vN : ι → ℝ≥0} {X N Z : Ω → ι → ℝ}
    (hX : Measurable X) (hN : Measurable N)
    (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i))
    (hN_law : P.map N = Measure.pi fun i ↦ gaussianReal 0 (vN i))
    (hind : IndepFun X N P) (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hZm : AEStronglyMeasurable[MeasurableSpace.comap (fun ω ↦ X ω + N ω) inferInstance] Z P)
    (hZ : MemLp Z 2 P) :
    ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
          (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P =
        ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
          (WithLp.toLp 2 (diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω)) :
            EuclideanSpace ℝ ι)‖ ^ 2 ∂P ↔
      Z =ᵐ[P] fun ω ↦ diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω) :=
  integral_norm_sub_condExp_toLp_iff (Measurable.comap_le (show Measurable (fun ω ↦ X ω + N ω)
    from hX.add hN)) (memLp_two_of_map_pi_gaussianReal hX hX_law)
    (condExp_add_diagonal_gaussian hX hN hX_law hN_law hind hv₀ hvN) hZm hZ

/-- **Closed-form per-coordinate MMSE under unconditional diagonal Gaussian prior and noise**:
`ProbabilityTheory.mmseGiven` equals the average posterior variance
$\frac{1}{d} \sum_{i=0}^{d-1} \frac{v_0(i) v_N(i)}{v_0(i) + v_N(i)}$. -/
theorem mmseGiven_add_diagonal_gaussian {d : ℕ}
    {μ₀ : Fin d → ℝ} {v₀ vN : Fin d → ℝ≥0} {X N : Ω → Fin d → ℝ}
    (hX : Measurable X) (hN : Measurable N)
    (hX_law : P.map X = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i))
    (hN_law : P.map N = Measure.pi fun i ↦ gaussianReal 0 (vN i))
    (hind : IndepFun X N P) (hv₀ : ∀ i, v₀ i ≠ 0) (hvN : ∀ i, vN i ≠ 0) :
    mmseGiven P (fun ω ↦ WithLp.toLp 2 (X ω)) (fun ω ↦ X ω + N ω) =
      (1 / (d : ℝ)) * ∑ i : Fin d, (diagonalGaussianPosteriorVar v₀ vN i : ℝ) := by
  have hX_mem := memLp_two_of_map_pi_gaussianReal hX hX_law
  have hX_int := memLp_one_iff_integrable.mp (hX_mem.mono_exponent one_le_two)
  have hce := condExp_toLp_ae_eq hX_int
    (condExp_add_diagonal_gaussian hX hN hX_law hN_law hind hv₀ hvN)
  rw [mmseGiven_def, mmse_def]
  congr 1
  have hcongr : ∫ ω, ‖WithLp.toLp 2 (X ω) -
      P[fun ω ↦ (WithLp.toLp 2 (X ω) : EuclideanSpace ℝ (Fin d)) |
        MeasurableSpace.comap (fun ω ↦ X ω + N ω) inferInstance] ω‖ ^ 2 ∂P =
      ∫ ω, ∑ i : Fin d,
        (X ω i - diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω) i) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with ω hω
    rw [hω, ← WithLp.toLp_sub, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  rw [hcongr]
  have hcoord (i : Fin d) :
      Integrable (fun ω ↦ (X ω i - diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω) i) ^ 2) P ∧
        ∫ ω, (X ω i - diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω) i) ^ 2 ∂P =
          (diagonalGaussianPosteriorVar v₀ vN i : ℝ) := by
    let U : Ω → ℝ := fun ω ↦ X ω i - μ₀ i
    let V : Ω → ℝ := fun ω ↦ N ω i
    have hXi_law : HasLaw (fun ω ↦ X ω i) (gaussianReal (μ₀ i) (v₀ i)) P := by
      refine ⟨((measurable_pi_apply i).comp hX).aemeasurable, ?_⟩
      change Measure.map ((fun f : Fin d → ℝ ↦ f i) ∘ X) P = _
      rw [← Measure.map_map (measurable_pi_apply i) hX, hX_law,
        (measurePreserving_eval (μ := fun j ↦ gaussianReal (μ₀ j) (v₀ j)) i).map_eq]
    have hU_law : HasLaw U (gaussianReal 0 (v₀ i)) P := by
      simpa only [sub_self] using gaussianReal_sub_const hXi_law (μ₀ i)
    have hV_law : HasLaw V (gaussianReal 0 (vN i)) P := by
      refine ⟨((measurable_pi_apply i).comp hN).aemeasurable, ?_⟩
      change Measure.map ((fun f : Fin d → ℝ ↦ f i) ∘ N) P = _
      rw [← Measure.map_map (measurable_pi_apply i) hN, hN_law,
        (measurePreserving_eval (μ := fun j ↦ gaussianReal 0 (vN j)) i).map_eq]
    have hU_mem2 : MemLp U 2 P :=
      (hU_law.map_eq ▸ memLp_id_gaussianReal (μ := 0) (v := v₀ i) 2).comp_of_map
        hU_law.aemeasurable
    have hV_mem2 : MemLp V 2 P :=
      (hV_law.map_eq ▸ memLp_id_gaussianReal (μ := 0) (v := vN i) 2).comp_of_map
        hV_law.aemeasurable
    have hU_int := memLp_one_iff_integrable.mp (hU_mem2.mono_exponent one_le_two)
    have hV_int := memLp_one_iff_integrable.mp (hV_mem2.mono_exponent one_le_two)
    have hU2_int : Integrable (fun ω ↦ U ω ^ 2) P := hU_mem2.integrable_sq
    have hV2_int : Integrable (fun ω ↦ V ω ^ 2) P := hV_mem2.integrable_sq
    have hUV_ind : IndepFun U V P :=
      hind.comp ((measurable_pi_apply i).sub measurable_const) (measurable_pi_apply i)
    have hUV_int : Integrable (fun ω ↦ U ω * V ω) P :=
      IndepFun.integrable_mul hUV_ind hU_int hV_int
    have hden : (v₀ i : ℝ) + (vN i : ℝ) ≠ 0 :=
      (add_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv₀ i)))
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hvN i)))).ne'
    let a : ℝ := (vN i : ℝ) / ((v₀ i : ℝ) + (vN i : ℝ))
    let b : ℝ := (v₀ i : ℝ) / ((v₀ i : ℝ) + (vN i : ℝ))
    have hres (ω : Ω) : (X ω i - diagonalGaussianPosteriorMean μ₀ v₀ vN (X ω + N ω) i) ^ 2 =
        a ^ 2 * U ω ^ 2 - 2 * a * b * (U ω * V ω) + b ^ 2 * V ω ^ 2 := by
      simp only [diagonalGaussianPosteriorMean_apply, Pi.add_apply, a, b, U, V]
      field_simp [hden]; ring
    have h12 : Integrable (fun ω ↦ a ^ 2 * U ω ^ 2 - 2 * a * b * (U ω * V ω)) P :=
      (hU2_int.const_mul (a ^ 2)).sub (hUV_int.const_mul (2 * a * b))
    refine ⟨by simp_rw [hres]; exact h12.add (hV2_int.const_mul (b ^ 2)), ?_⟩
    simp_rw [hres]
    rw [integral_add h12 (hV2_int.const_mul (b ^ 2)),
      integral_sub (hU2_int.const_mul (a ^ 2)) (hUV_int.const_mul (2 * a * b)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hU2_val : ∫ ω, U ω ^ 2 ∂P = (v₀ i : ℝ) := by
      have hmp : ∫ ω, U ω ^ 2 ∂P = ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (v₀ i)) := by
        rw [← hU_law.map_eq, integral_map hU_law.aemeasurable (by fun_prop)]
      have hvar := variance_id_gaussianReal (μ := 0) (v := v₀ i)
      rw [variance_eq_integral measurable_id.aemeasurable] at hvar
      simpa [hmp] using hvar
    have hV2_val : ∫ ω, V ω ^ 2 ∂P = (vN i : ℝ) := by
      have hmp : ∫ ω, V ω ^ 2 ∂P = ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (vN i)) := by
        rw [← hV_law.map_eq, integral_map hV_law.aemeasurable (by fun_prop)]
      have hvar := variance_id_gaussianReal (μ := 0) (v := vN i)
      rw [variance_eq_integral measurable_id.aemeasurable] at hvar
      simpa [hmp] using hvar
    have hUV_val : ∫ ω, U ω * V ω ∂P = 0 := by
      change ∫ ω, (U * V) ω ∂P = 0
      rw [hUV_ind.integral_mul_eq_mul_integral hU_int.aestronglyMeasurable
          hV_int.aestronglyMeasurable,
        show ∫ ω, V ω ∂P = 0 by rw [hV_law.integral_eq]; exact integral_id_gaussianReal,
        mul_zero]
    rw [hU2_val, hV2_val, hUV_val, mul_zero, sub_zero, diagonalGaussianPosteriorVar_apply]
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, a, b]
    field_simp [hden]; ring
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
  exact Finset.sum_congr rfl fun i _ ↦ (hcoord i).2

section ContextualMMSE

variable {γ : Type*} [MeasurableSpace γ]

/-- **Contextual $L^2$ MMSE optimality of diagonal Gaussian linear shrinkage**: among all $L^2(P)$
estimators `Z` measurable with respect to $\sigma(C, X + N)$, the contextual linear shrinkage rule
`diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN (X ω + N ω)` minimizes mean-square
error. -/
theorem integral_norm_sub_pair_diagonalGaussianPosteriorMean_sq_le
    {C : Ω → γ} {X N Z : Ω → ι → ℝ}
    {μ₀ : γ → ι → ℝ} {v₀ : γ → ι → ℝ≥0} {vN : ι → ℝ≥0}
    (hC : Measurable C) (hX : Measurable X) (hN : Measurable N)
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ i, v₀ c i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hcond : condDistrib X C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i))
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P)
    (hX_mem : MemLp X 2 P)
    (hZm : AEStronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (C ω, X ω + N ω))
      inferInstance] Z P)
    (hZ : MemLp Z 2 P) :
    ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN
          (X ω + N ω)) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P ≤
      ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
        (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P :=
  integral_norm_sub_condExp_toLp_le
    (Measurable.comap_le (show Measurable (fun ω ↦ (C ω, X ω + N ω)) from hC.prodMk (hX.add hN)))
    hX_mem (condExp_pair_add_diagonal_gaussian hC hX hN hμ₀ hv₀_meas hv₀ hvN hcond hind hN_law
      (memLp_one_iff_integrable.mp (hX_mem.mono_exponent one_le_two))) hZm hZ

/-- **Almost-everywhere uniqueness of the contextual MMSE-optimal estimator**: an
$L^2(P)$-integrable $\sigma(C, X + N)$-measurable estimator `Z` attains the minimum MSE if and
only if it agrees $P$-a.e. with
`diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN (X ω + N ω)`. -/
theorem integral_norm_sub_sq_eq_pair_diagonalGaussianPosteriorMean_iff
    {C : Ω → γ} {X N Z : Ω → ι → ℝ}
    {μ₀ : γ → ι → ℝ} {v₀ : γ → ι → ℝ≥0} {vN : ι → ℝ≥0}
    (hC : Measurable C) (hX : Measurable X) (hN : Measurable N)
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ i, v₀ c i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hcond : condDistrib X C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i))
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P)
    (hX_mem : MemLp X 2 P)
    (hZm : AEStronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (C ω, X ω + N ω))
      inferInstance] Z P)
    (hZ : MemLp Z 2 P) :
    ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
          (WithLp.toLp 2 (Z ω) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P =
        ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ ι) -
          (WithLp.toLp 2 (diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN
            (X ω + N ω)) : EuclideanSpace ℝ ι)‖ ^ 2 ∂P ↔
      Z =ᵐ[P] fun ω ↦ diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN (X ω + N ω) :=
  integral_norm_sub_condExp_toLp_iff
    (Measurable.comap_le (show Measurable (fun ω ↦ (C ω, X ω + N ω)) from hC.prodMk (hX.add hN)))
    hX_mem (condExp_pair_add_diagonal_gaussian hC hX hN hμ₀ hv₀_meas hv₀ hvN hcond hind hN_law
      (memLp_one_iff_integrable.mp (hX_mem.mono_exponent one_le_two))) hZm hZ

/-- **Bridge to `ProbabilityTheory.mmseGiven` under contextual priors**: for any measurable
estimator $g : \gamma \times (\mathrm{Fin}\,d \to \mathbb{R}) \to
(\mathrm{Fin}\,d \to \mathbb{R})$ with $g(C, X + N) \in L^2(P)$, the Bayes risk `mmseGiven` of
$X$ given $(C, X + N)$ is bounded above by the mean-square error of $g(C, X + N)$ and equals the
mean-square error of `diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN (X ω + N ω)`. -/
theorem mmseGiven_pair_add_diagonal_gaussian_le {d : ℕ}
    {C : Ω → γ} {X N : Ω → Fin d → ℝ}
    {μ₀ : γ → Fin d → ℝ} {v₀ : γ → Fin d → ℝ≥0} {vN : Fin d → ℝ≥0}
    (hC : Measurable C) (hX : Measurable X) (hN : Measurable N)
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ i, v₀ c i ≠ 0) (hvN : ∀ i, vN i ≠ 0)
    (hcond : condDistrib X C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i))
    (hind : IndepFun (fun ω ↦ (C ω, X ω)) N P)
    (hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P)
    (hX_mem : MemLp X 2 P)
    {g : γ × (Fin d → ℝ) → Fin d → ℝ} (hg : Measurable g)
    (hg_mem : MemLp (fun ω ↦ g (C ω, X ω + N ω)) 2 P) :
    mmseGiven P (fun ω ↦ WithLp.toLp 2 (X ω)) (fun ω ↦ (C ω, X ω + N ω)) =
      (1 / (d : ℝ)) * ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ (Fin d)) -
        (WithLp.toLp 2 (diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN
          (X ω + N ω)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂P ∧
    mmseGiven P (fun ω ↦ WithLp.toLp 2 (X ω)) (fun ω ↦ (C ω, X ω + N ω)) ≤
      (1 / (d : ℝ)) * ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ (Fin d)) -
        (WithLp.toLp 2 (g (C ω, X ω + N ω)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂P := by
  have hX_int := memLp_one_iff_integrable.mp (hX_mem.mono_exponent one_le_two)
  have hce := condExp_toLp_ae_eq hX_int
    (condExp_pair_add_diagonal_gaussian hC hX hN hμ₀ hv₀_meas hv₀ hvN hcond hind hN_law hX_int)
  have heq : mmseGiven P (fun ω ↦ WithLp.toLp 2 (X ω)) (fun ω ↦ (C ω, X ω + N ω)) =
      (1 / (d : ℝ)) * ∫ ω, ‖(WithLp.toLp 2 (X ω) : EuclideanSpace ℝ (Fin d)) -
        (WithLp.toLp 2 (diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN
          (X ω + N ω)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂P := by
    rw [mmseGiven_def, mmse_def]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [hce] with ω hω
    rw [hω]
  refine ⟨heq, heq ▸ mul_le_mul_of_nonneg_left
    (integral_norm_sub_pair_diagonalGaussianPosteriorMean_sq_le hC hX hN hμ₀ hv₀_meas hv₀ hvN
      hcond hind hN_law hX_mem (hg.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
      hg_mem)
    (by positivity)⟩

end ContextualMMSE

end MMSEOptimality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Heteroscedastic `Fin 2` conjugate witness and isotropic comparison**: with distinct prior
variances `v₀ = ![1, 4]`, distinct noise variances `vN = ![1, 2]`, and nonzero prior means
`μ₀ = ![1, -2]` on `(Fin 2 → ℝ) × (Fin 2 → ℝ)`, the posterior variances are distinct (`1 / 2 ≠
4 / 3`), `condDistrib` and `condExp` match the diagonal posterior kernel and mean, the exact
`mmseGiven` equals `11 / 12`, and the isotropic zero-mean case reduces to pooled scalar
shrinkage. -/
theorem exists_fin_two_diagonalGaussianPosterior_witness :
    let μ₀ : Fin 2 → ℝ := ![1, -2]
    let v₀ : Fin 2 → ℝ≥0 := ![1, 4]
    let vN : Fin 2 → ℝ≥0 := ![1, 2]
    let P : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      (Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i)).prod
        (Measure.pi fun i ↦ gaussianReal 0 (vN i))
    v₀ 0 ≠ v₀ 1 ∧ vN 0 ≠ vN 1 ∧
    diagonalGaussianPosteriorVar v₀ vN 0 ≠ diagonalGaussianPosteriorVar v₀ vN 1 ∧
    (∀ z : Fin 2 → ℝ,
      diagonalGaussianPosteriorMean 0 (fun _ ↦ (2 : ℝ≥0)) (fun _ ↦ (2 : ℝ≥0)) z =
        (1 / 2 : ℝ) • z) ∧
    ∃ (_ : IsProbabilityMeasure P),
      condDistrib Prod.fst (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 + p.2) P =ᵐ[
        P.map (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 + p.2)]
        diagonalGaussianPosteriorKernel (Fin 2) μ₀ v₀ vN ∧
      P[Prod.fst | MeasurableSpace.comap
          (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 + p.2) inferInstance] =ᵐ[P]
        (fun p ↦ diagonalGaussianPosteriorMean μ₀ v₀ vN (p.1 + p.2)) ∧
      mmseGiven P (fun p ↦ WithLp.toLp 2 p.1) (fun p ↦ p.1 + p.2) = 11 / 12 := by
  intro μ₀ v₀ vN P
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hv₀_ne (i : Fin 2) : v₀ i ≠ 0 := by fin_cases i <;> norm_num [v₀]
  have hvN_ne (i : Fin 2) : vN i ≠ 0 := by fin_cases i <;> norm_num [vN]
  have hpost_diff : diagonalGaussianPosteriorVar v₀ vN 0 ≠
      diagonalGaussianPosteriorVar v₀ vN 1 := by
    simp only [diagonalGaussianPosteriorVar_apply, v₀, vN, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    intro h; have hcoe := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h; norm_num at hcoe
  have hX_law : P.map Prod.fst = Measure.pi fun i ↦ gaussianReal (μ₀ i) (v₀ i) := by
    simp [P, Measure.map_fst_prod]
  have hN_law : P.map Prod.snd = Measure.pi fun i ↦ gaussianReal 0 (vN i) := by
    simp [P, Measure.map_snd_prod]
  have hind : IndepFun (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hmmse : mmseGiven P (fun p ↦ WithLp.toLp 2 p.1) (fun p ↦ p.1 + p.2) = 11 / 12 := by
    rw [mmseGiven_add_diagonal_gaussian measurable_fst measurable_snd hX_law hN_law
      hind hv₀_ne hvN_ne, Fin.sum_univ_two]
    simp only [diagonalGaussianPosteriorVar_apply, v₀, vN, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]
    norm_num
  exact ⟨by simp [v₀], by simp [vN], hpost_diff, fun z ↦ by
      rw [diagonalGaussianPosteriorMean_iso_zero_mean]; norm_num,
    hP, condDistrib_add_diagonal_gaussian measurable_fst measurable_snd hX_law hN_law
      hind hv₀_ne hvN_ne,
    condExp_add_diagonal_gaussian measurable_fst measurable_snd hX_law hN_law hind hv₀_ne hvN_ne,
    hmmse⟩

/-- **Contextual `Bool`-indexed conjugate Gaussian witness**: with balanced prior over `Bool`,
context-dependent priors `μ₀ true = ![0, 0]`, `v₀ true = ![1, 1]` versus `μ₀ false = ![2, -2]`,
`v₀ false = ![3, 9]`, and independent noise `vN = ![1, 3]`, all contextual hypotheses hold
jointly and both `condDistrib` and `condExp` given `(C, X + N)` coincide almost surely with the
contextual diagonal Gaussian posterior kernel and mean. -/
theorem exists_bool_context_diagonalGaussianPosterior_witness :
    let μ₀ : Bool → Fin 2 → ℝ := fun b ↦ if b then ![0, 0] else ![2, -2]
    let v₀ : Bool → Fin 2 → ℝ≥0 := fun b ↦ if b then ![1, 1] else ![3, 9]
    let vN : Fin 2 → ℝ≥0 := ![1, 3]
    let PC : Measure Bool :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
    μ₀ true ≠ μ₀ false ∧ v₀ true ≠ v₀ false ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : Ω → Bool) (X N : Ω → Fin 2 → ℝ),
      Measurable C ∧ Measurable X ∧ Measurable N ∧
      P.map C = PC ∧
      condDistrib X C P =ᵐ[P.map C]
        (fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i)) ∧
      condDistrib X (fun ω ↦ (C ω, X ω + N ω)) P =ᵐ[P.map (fun ω ↦ (C ω, X ω + N ω))]
        (fun p ↦ diagonalGaussianPosteriorKernel (Fin 2) (μ₀ p.1) (v₀ p.1) vN p.2) ∧
      P[X | MeasurableSpace.comap (fun ω ↦ (C ω, X ω + N ω)) inferInstance] =ᵐ[P]
        (fun ω ↦ diagonalGaussianPosteriorMean (μ₀ (C ω)) (v₀ (C ω)) vN (X ω + N ω)) := by
  intro μ₀ v₀ vN PC
  have hPC : IsProbabilityMeasure PC := ⟨by
    simp only [PC, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let κ₀ : Kernel Bool (Fin 2 → ℝ) :=
    { toFun := fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i)
      measurable' := measurable_pi_gaussianReal_comp μ₀ v₀
        Measurable.of_discrete Measurable.of_discrete }
  have hκ₀ : IsMarkovKernel κ₀ := ⟨fun c ↦ by dsimp [κ₀]; infer_instance⟩
  let P : Measure ((Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) :=
    (PC ⊗ₘ κ₀).prod (Measure.pi fun i ↦ gaussianReal 0 (vN i))
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let C : (Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → Bool := fun ω ↦ ω.1.1
  let X : (Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → Fin 2 → ℝ := fun ω ↦ ω.1.2
  let N : (Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → Fin 2 → ℝ := fun ω ↦ ω.2
  have hC : Measurable C := measurable_fst.comp measurable_fst
  have hX : Measurable X := measurable_snd.comp measurable_fst
  have hN : Measurable N := measurable_snd
  have hCX : P.map (fun ω ↦ (C ω, X ω)) = PC ⊗ₘ κ₀ := by
    change P.map Prod.fst = _; simp [P, Measure.map_fst_prod]
  have hC_law : P.map C = PC := by
    have h1 : P.map C = (P.map (fun ω ↦ (C ω, X ω))).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (hC.prodMk hX)]; rfl
    rw [h1, hCX, Measure.fst_compProd]
  have hcond : condDistrib X C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun i ↦ gaussianReal (μ₀ c i) (v₀ c i) :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (κ := κ₀) hC hX (by rw [hCX, hC_law])
  have hind : IndepFun (fun ω ↦ (C ω, X ω)) N P := indepFun_prod measurable_id measurable_id
  have hN_law : HasLaw N (Measure.pi fun i ↦ gaussianReal 0 (vN i)) P :=
    ⟨hN.aemeasurable, by simp [P, N, Measure.map_snd_prod]⟩
  have hv₀ : ∀ᵐ c ∂(P.map C), ∀ i : Fin 2, v₀ c i ≠ 0 :=
    Filter.Eventually.of_forall fun c i ↦ by cases c <;> fin_cases i <;> norm_num [v₀]
  have hvN (i : Fin 2) : vN i ≠ 0 := by fin_cases i <;> norm_num [vN]
  have hX_int : Integrable X P := by
    refine ⟨hX.aestronglyMeasurable, ?_⟩
    have hfst : ∫⁻ ω, ‖ω.1.2‖ₑ ∂P =
        ∫⁻ q : Bool × (Fin 2 → ℝ), (eNorm ∘ Prod.snd) q ∂(PC ⊗ₘ κ₀) := by
      have hm_fst : Measurable (Prod.fst :
          ((Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) → Bool × (Fin 2 → ℝ)) := measurable_fst
      simpa [P, Measure.map_fst_prod] using
        (lintegral_map (μ := P) (f := fun q : Bool × (Fin 2 → ℝ) ↦ ‖q.2‖ₑ)
          (measurable_eNorm.comp measurable_snd) hm_fst).symm
    change ∫⁻ ω, ‖ω.1.2‖ₑ ∂P < ⊤
    rw [hfst, Measure.lintegral_compProd (measurable_eNorm.comp measurable_snd)]
    have hfin (b : Bool) : ∫⁻ x : Fin 2 → ℝ, ‖x‖ₑ ∂(κ₀ b) < ⊤ :=
      (integrable_id_pi_gaussianReal (μ₀ b) (v₀ b)).2
    have hinv : (2 : ℝ≥0∞)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (by norm_num)
    simp only [PC, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hinv (hfin true),
      ENNReal.mul_lt_top hinv (hfin false)⟩
  exact ⟨fun h ↦ by have h0 := congrFun h 0; simp [μ₀] at h0,
    fun h ↦ by have h0 := congrFun h 0; simp [v₀] at h0,
    (Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ), inferInstance, P, hP, C, X, N, hC, hX, hN, hC_law, hcond,
    condDistrib_pair_add_diagonal_gaussian hC hX.aemeasurable Measurable.of_discrete
      Measurable.of_discrete hv₀ hvN hcond hind hN_law,
    condExp_pair_add_diagonal_gaussian hC hX hN Measurable.of_discrete Measurable.of_discrete
      hv₀ hvN hcond hind hN_law hX_int⟩

/-- **Zero-variance sharpness and Dirac collapse witness**: on `Fin 1 → ℝ`, the product law
`Measure.pi (fun _ ↦ gaussianReal 0 0)` assigns mass `1` to `univ` while
`volume.withDensity (ENNReal.ofReal ∘ diagonalGaussianPDFReal 0 0)` is the zero measure, showing
that nonzero variance is essential for the Lebesgue density representation; meanwhile
`diagonalGaussianPosteriorKernel` collapses directly to `Measure.dirac z` when `vN = 0` and to
`Measure.dirac μ₀` when `v₀ = 0`. -/
theorem exists_zero_variance_diagonalGaussian_sharpness_witness :
    Measure.pi (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 0) ≠
      (volume : Measure (Fin 1 → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (diagonalGaussianPDFReal (0 : Fin 1 → ℝ) 0 x)) ∧
    (∀ (μ₀ : Fin 1 → ℝ) {v₀ : Fin 1 → ℝ≥0}, v₀ 0 ≠ 0 →
      ∀ z : Fin 1 → ℝ, diagonalGaussianPosteriorKernel (Fin 1) μ₀ v₀ 0 z = Measure.dirac z) ∧
    (∀ (μ₀ : Fin 1 → ℝ) (vN : Fin 1 → ℝ≥0) (z : Fin 1 → ℝ),
      diagonalGaussianPosteriorKernel (Fin 1) μ₀ 0 vN z = Measure.dirac μ₀) := by
  have hpi_dirac (y : Fin 1 → ℝ) :
      Measure.pi (fun i : Fin 1 ↦ Measure.dirac (y i)) = Measure.dirac y := by
    classical
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_apply, Set.mem_univ_pi,
      Fin.prod_univ_one, Measure.dirac_apply' _ (hs 0), Set.indicator_apply]
    split_ifs with h1 h2 <;> simp_all [Fin.forall_fin_one]
  refine ⟨fun heq ↦ ?_, fun μ₀ v₀ hv₀ z ↦ ?_, fun μ₀ vN z ↦ ?_⟩
  · have huniv := congrArg (fun m : Measure (Fin 1 → ℝ) ↦ m Set.univ) heq
    have hpdf0 (x : Fin 1 → ℝ) : diagonalGaussianPDFReal (0 : Fin 1 → ℝ) 0 x = 0 := by
      simp [diagonalGaussianPDFReal_apply]
    simp only [measure_univ, hpdf0, ENNReal.ofReal_zero] at huniv
    rw [show (fun _ : Fin 1 → ℝ ↦ (0 : ℝ≥0∞)) = 0 from rfl, withDensity_zero] at huniv
    simp at huniv
  · rw [diagonalGaussianPosteriorKernel_apply,
      show (fun i : Fin 1 ↦ gaussianReal (diagonalGaussianPosteriorMean μ₀ v₀ 0 z i)
          (diagonalGaussianPosteriorVar v₀ 0 i)) = fun i : Fin 1 ↦ Measure.dirac (z i) from
        funext fun i ↦ by
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          rw [diagonalGaussianPosteriorMean_zero_noiseVar μ₀ z hv₀ rfl]
          simp [diagonalGaussianPosteriorVar_apply, gaussianReal_zero_var],
      hpi_dirac z]
  · rw [diagonalGaussianPosteriorKernel_apply,
      show (fun i : Fin 1 ↦ gaussianReal (diagonalGaussianPosteriorMean μ₀ 0 vN z i)
          (diagonalGaussianPosteriorVar 0 vN i)) = fun i : Fin 1 ↦ Measure.dirac (μ₀ i) from
        funext fun i ↦ by
          rw [diagonalGaussianPosteriorMean_zero_priorVar μ₀ vN z rfl]
          simp [diagonalGaussianPosteriorVar_apply, gaussianReal_zero_var],
      hpi_dirac μ₀]

end Witnesses

end ProbabilityTheory

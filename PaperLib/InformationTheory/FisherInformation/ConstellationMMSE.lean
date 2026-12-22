module

public import PaperLib.InformationTheory.FisherInformation.ConstellationAWGN

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Posterior Mean Estimator and MMSE for Finite Complex AWGN Constellations

This module formalizes the Bayes-optimal posterior mean estimator `constellationPosteriorMean`
and minimum mean-square error `constellationAWGNMMSE` for a uniform finite constellation
`x : ι → ℂ` over the scalar complex AWGN channel $Y = X + W$, $W \sim \mathcal{CN}(0, \gamma^{-1})$.
It establishes posterior-mean orthogonality, Pythagorean risk decomposition, nonnegativity,
variance upper bound, strict positivity for non-constant constellations, and monotonicity of
MMSE in the SNR `γ` via heat-kernel semigroup convolution and Fubini's theorem.

## Main declarations

* `InformationTheory.constellationPosteriorMean`: Bayes-optimal posterior mean estimator
  $\hat{x}_v(z) = \mathbb{E}[X \mid X + W = z]$.
* `InformationTheory.sum_kernel_smul_sub_posteriorMean_eq_zero`,
  `InformationTheory.sum_kernel_mul_normSq_sub_eq`: posterior-mean orthogonality and Pythagorean
  error decomposition.
* `InformationTheory.constellationAWGNMMSE`,
  `InformationTheory.constellationAWGNMMSE_eq_integral_mixture`: finite-constellation MMSE and its
  Lebesgue mixture-integral representation.
* `InformationTheory.constellationAWGNMMSE_nonneg`,
  `InformationTheory.constellationAWGNMMSE_le_var`,
  `InformationTheory.constellationAWGNMMSE_pos`: nonnegativity, variance upper bound, and strict
  positivity for non-singleton constellations.
* `InformationTheory.integral_mixture_mul_normSq_sub_posteriorMean`: complementary variance
  identity $\int p_v(z) |z - \hat{x}_v(z)|^2\,dz = v - \mathrm{mmse}(x, v^{-1})$.
* `InformationTheory.convolution_complexAWGNKernelDensity`,
  `InformationTheory.antitoneOn_constellationAWGNMMSE`: Chapman–Kolmogorov semigroup identity for
  `complexAWGNKernelDensity` and antitonicity of `constellationAWGNMMSE x` on `Set.Ioi 0`.

## References

* Subin Shin, Jaehoon Lee, Seok-Hwan Park, Jeonghun Park, *Fronthaul Compression for Uplink
  Cloud-RAN with Finite-Alphabet Inputs: A Reverse Mercury/Waterfilling Approach*,
  arXiv:2609.21265 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal RealInnerProductSpace Topology

noncomputable section

namespace InformationTheory

section PosteriorMeanAndMMSE

/-- Bayes-optimal posterior mean estimator $\hat{x}_v(z) = \mathbb{E}[X \mid X + W = z]$. -/
def constellationPosteriorMean {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) (z : ℂ) : ℂ :=
  ∑ i : ι, (complexAWGNKernelDensity v (z - x i) /
    ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z)) • x i

/-- Unapplied definitional unfolding of `constellationPosteriorMean`. -/
theorem constellationPosteriorMean_def {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) :
    constellationPosteriorMean x v = fun z : ℂ ↦
      ∑ i : ι, (complexAWGNKernelDensity v (z - x i) /
        ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z)) • x i := (rfl)

/-- Pointwise evaluation of `constellationPosteriorMean`. -/
@[simp, grind =]
theorem constellationPosteriorMean_apply {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (v : ℝ) (z : ℂ) :
    constellationPosteriorMean x v z =
      ∑ i : ι, (complexAWGNKernelDensity v (z - x i) /
        ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z)) • x i := (rfl)

/-- Continuity of `constellationPosteriorMean x v` on `ℂ` for `v > 0`. -/
theorem continuous_constellationPosteriorMean {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) : Continuous (constellationPosteriorMean x v) := by
  rw [constellationPosteriorMean_def]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine continuous_finsetSum _ fun i _ ↦ ?_
  simp_rw [Complex.real_smul]
  exact (Complex.continuous_ofReal.comp
    (((continuous_complexAWGNKernelDensity v).comp (continuous_id.sub continuous_const)).div
      (continuous_const.mul (continuous_constellationMixtureDensity x v))
      fun z ↦ mul_ne_zero hcard (constellationMixtureDensity_pos x hv z).ne')).mul
    continuous_const

/-- Uniform norm bound `‖constellationPosteriorMean x v z‖ ≤ ∑ i, ‖x i‖` for `v > 0`. -/
theorem norm_constellationPosteriorMean_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    ‖constellationPosteriorMean x v z‖ ≤ ∑ i : ι, ‖x i‖ := by
  set R : ℝ := ∑ i : ι, ‖x i‖
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < (Fintype.card ι : ℝ) * constellationMixtureDensity x v z :=
    mul_pos hcard (constellationMixtureDensity_pos x hv z)
  have hsum_w : ∑ i : ι, complexAWGNKernelDensity v (z - x i) /
      ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z) = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hden.ne', constellationMixtureDensity_apply]
    field_simp [hcard.ne']
  calc ‖constellationPosteriorMean x v z‖
      ≤ ∑ i : ι, (complexAWGNKernelDensity v (z - x i) /
          ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z)) * ‖x i‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg
            (div_nonneg (complexAWGNKernelDensity_nonneg hv.le _) hden.le)])
    _ ≤ ∑ i : ι, (complexAWGNKernelDensity v (z - x i) /
          ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z)) * R :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i))
          (div_nonneg (complexAWGNKernelDensity_nonneg hv.le _) hden.le)
    _ = R := by rw [← Finset.sum_mul, hsum_w, one_mul]

/-- Posterior-mean orthogonality identity
`∑ i, K_v(z - x i) • (constellationPosteriorMean x v z - x i) = 0`. -/
theorem sum_kernel_smul_sub_posteriorMean_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    ∑ i : ι, complexAWGNKernelDensity v (z - x i) •
      (constellationPosteriorMean x v z - x i) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : (Fintype.card ι : ℝ) * constellationMixtureDensity x v z ≠ 0 :=
    mul_ne_zero hcard (constellationMixtureDensity_pos x hv z).ne'
  have hsum_k : ∑ i : ι, complexAWGNKernelDensity v (z - x i) =
      (Fintype.card ι : ℝ) * constellationMixtureDensity x v z := by
    rw [constellationMixtureDensity_apply]; field_simp [hcard]
  have hsum_x : ∑ i : ι, complexAWGNKernelDensity v (z - x i) • x i =
      ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z) •
        constellationPosteriorMean x v z := by
    rw [constellationPosteriorMean_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hden]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_k, hsum_x, sub_self]

/-- Pythagorean decomposition of the posterior squared error around any candidate estimate `c`. -/
theorem sum_kernel_mul_normSq_sub_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z c : ℂ) :
    ∑ i : ι, complexAWGNKernelDensity v (z - x i) * Complex.normSq (x i - c) =
      ∑ i : ι, complexAWGNKernelDensity v (z - x i) *
        Complex.normSq (x i - constellationPosteriorMean x v z) +
      (Fintype.card ι : ℝ) * constellationMixtureDensity x v z *
        Complex.normSq (constellationPosteriorMean x v z - c) := by
  set m : ℂ := constellationPosteriorMean x v z
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_k : ∑ i : ι, complexAWGNKernelDensity v (z - x i) =
      (Fintype.card ι : ℝ) * constellationMixtureDensity x v z := by
    rw [constellationMixtureDensity_apply]; field_simp [hcard]
  have h0 := sum_kernel_smul_sub_posteriorMean_eq_zero x hv z
  have hre : ∑ i : ι, complexAWGNKernelDensity v (z - x i) * (x i - m).re = 0 := by
    have h := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re] at h
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    exact h.symm ▸ Finset.sum_congr rfl fun i _ ↦ by simp only [Complex.sub_re]; ring
  have him : ∑ i : ι, complexAWGNKernelDensity v (z - x i) * (x i - m).im = 0 := by
    have h := congrArg Complex.im h0
    simp only [Complex.zero_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im] at h
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    exact h.symm ▸ Finset.sum_congr rfl fun i _ ↦ by simp only [Complex.sub_im]; ring
  have hcross : ∑ i : ι, complexAWGNKernelDensity v (z - x i) *
      ((x i - m).re * (m - c).re + (x i - m).im * (m - c).im) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hre, him, zero_mul,
      add_zero]
  have hexp : ∀ i : ι, complexAWGNKernelDensity v (z - x i) * Complex.normSq (x i - c) =
      complexAWGNKernelDensity v (z - x i) * Complex.normSq (x i - m) +
      complexAWGNKernelDensity v (z - x i) * Complex.normSq (m - c) +
      2 * (complexAWGNKernelDensity v (z - x i) *
        ((x i - m).re * (m - c).re + (x i - m).im * (m - c).im)) := fun i ↦ by
    rw [show x i - c = (x i - m) + (m - c) by ring]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_k,
    ← Finset.mul_sum, hcross, mul_zero, add_zero]

/-- Minimum mean-square error (MMSE) of estimating a uniform finite constellation `x : ι → ℂ`
from its complex AWGN observation `x i + n` at SNR `γ > 0`, extended by variance at `γ ≤ 0`. -/
def constellationAWGNMMSE {ι : Type*} [Fintype ι] (x : ι → ℂ) (γ : ℝ) : ℝ :=
  if 0 < γ then
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ∫ n : ℂ, Complex.normSq (x i - constellationPosteriorMean x γ⁻¹ (x i + n))
        ∂complexGaussian1D 0 γ⁻¹
  else
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      Complex.normSq (x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, x j)

/-- Definitional unfolding of `constellationAWGNMMSE`. -/
theorem constellationAWGNMMSE_def {ι : Type*} [Fintype ι] (x : ι → ℂ) (γ : ℝ) :
    constellationAWGNMMSE x γ =
      if 0 < γ then
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ∫ n : ℂ, Complex.normSq (x i - constellationPosteriorMean x γ⁻¹ (x i + n))
            ∂complexGaussian1D 0 γ⁻¹
      else
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          Complex.normSq (x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, x j) := (rfl)

/-- At `γ = 0`, `constellationAWGNMMSE x 0` equals the constellation average variance. -/
@[simp, grind =]
theorem constellationAWGNMMSE_zero {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    constellationAWGNMMSE x 0 =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        Complex.normSq (x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, x j) := by
  rw [constellationAWGNMMSE_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)

/-- For `γ > 0`, `constellationAWGNMMSE x γ` equals its Gaussian expectation formula. -/
theorem constellationAWGNMMSE_of_pos {ι : Type*} [Fintype ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    constellationAWGNMMSE x γ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ∫ n : ℂ, Complex.normSq (x i - constellationPosteriorMean x γ⁻¹ (x i + n))
          ∂complexGaussian1D 0 γ⁻¹ := by
  rw [constellationAWGNMMSE_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Integrability of `z ↦ K_v(z - x i) * Complex.normSq (x i - constellationPosteriorMean x v z)`
on `ℂ` for `v > 0`. -/
theorem integrable_kernel_mul_normSq_sub_posteriorMean {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (i : ι) :
    Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - x i) *
      Complex.normSq (x i - constellationPosteriorMean x v z)) := by
  set R : ℝ := ∑ j : ι, ‖x j‖
  refine ((integrable_complexAWGNKernelDensity hv (x i)).const_mul ((2 * R) ^ 2)).mono'
    (((continuous_complexAWGNKernelDensity v).comp (continuous_id.sub continuous_const)).mul
      (Complex.continuous_normSq.comp
        (continuous_const.sub (continuous_constellationPosteriorMean x hv)))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (complexAWGNKernelDensity_nonneg hv.le _)
    (Complex.normSq_nonneg _)), mul_comm]
  have hnorm : ‖x i - constellationPosteriorMean x v z‖ ≤ 2 * R := (norm_sub_le _ _).trans
    (add_le_add (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i))
      (norm_constellationPosteriorMean_le x hv z)) |>.trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right ((Complex.normSq_eq_norm_sq _).symm ▸
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (complexAWGNKernelDensity_nonneg hv.le _)

/-- Lebesgue mixture-integral representation of `constellationAWGNMMSE x γ` for `γ > 0`. -/
theorem constellationAWGNMMSE_eq_integral_mixture {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    constellationAWGNMMSE x γ =
      ∫ z : ℂ, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        complexAWGNKernelDensity γ⁻¹ (z - x i) *
          Complex.normSq (x i - constellationPosteriorMean x γ⁻¹ z) := by
  have hv : 0 < γ⁻¹ := inv_pos.mpr hγ
  rw [constellationAWGNMMSE_of_pos x hγ, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_kernel_mul_normSq_sub_posteriorMean x hv i]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_complexGaussian1D 0 hv,
    ← integral_add_left_eq_self (fun z ↦ complexAWGNKernelDensity γ⁻¹ (z - x i) *
      Complex.normSq (x i - constellationPosteriorMean x γ⁻¹ z)) (x i)]
  exact integral_congr_ae (ae_of_all _ fun n ↦ by
    dsimp only; rw [sub_zero, smul_eq_mul, add_sub_cancel_left])

/-- Nonnegativity of `constellationAWGNMMSE` for all `γ : ℝ`. -/
theorem constellationAWGNMMSE_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) (γ : ℝ) :
    0 ≤ constellationAWGNMMSE x γ := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [constellationAWGNMMSE_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hγ))]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _)
  · rw [constellationAWGNMMSE_of_pos x hγ]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun n ↦ Complex.normSq_nonneg _)

/-- Upper bound by the constellation variance for every `γ : ℝ`. -/
theorem constellationAWGNMMSE_le_var {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) (γ : ℝ) :
    constellationAWGNMMSE x γ ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        Complex.normSq (x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, x j) := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [constellationAWGNMMSE_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hγ))]
  · set m₀ : ℂ := (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, x j
    have hv : 0 < γ⁻¹ := inv_pos.mpr hγ
    have hle : ∀ z : ℂ, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity γ⁻¹ (z - x i) *
          Complex.normSq (x i - constellationPosteriorMean x γ⁻¹ z) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity γ⁻¹ (z - x i) *
          Complex.normSq (x i - m₀) := fun z ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hsq := sum_kernel_mul_normSq_sub_eq x hv z m₀
      have hrem : 0 ≤ (Fintype.card ι : ℝ) * constellationMixtureDensity x γ⁻¹ z *
          Complex.normSq (constellationPosteriorMean x γ⁻¹ z - m₀) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (constellationMixtureDensity_nonneg x hv.le z))
          (Complex.normSq_nonneg _)
      linarith
    have hint1 : Integrable (fun z : ℂ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        complexAWGNKernelDensity γ⁻¹ (z - x i) *
          Complex.normSq (x i - constellationPosteriorMean x γ⁻¹ z)) :=
      (integrable_finsetSum _ fun i _ ↦
        integrable_kernel_mul_normSq_sub_posteriorMean x hv i).const_mul _
    have hint2 : Integrable (fun z : ℂ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        complexAWGNKernelDensity γ⁻¹ (z - x i) * Complex.normSq (x i - m₀)) :=
      (integrable_finsetSum _ fun i _ ↦
        (integrable_complexAWGNKernelDensity hv (x i)).mul_const _).const_mul _
    rw [constellationAWGNMMSE_eq_integral_mixture x hγ]
    refine (integral_mono hint1 hint2 hle).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      (integrable_complexAWGNKernelDensity hv (x i)).mul_const _]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, integral_complexAWGNKernelDensity hv (x i), one_mul]

/-- Strict positivity of `constellationAWGNMMSE x γ` (`0 ≤ γ`) when `∃ i j, x i ≠ x j`. -/
theorem constellationAWGNMMSE_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 ≤ γ) (hne : ∃ i j : ι, x i ≠ x j) :
    0 < constellationAWGNMMSE x γ := by
  classical
  obtain ⟨i, j, hij⟩ := hne
  have hdiff_pos : 0 < Complex.normSq (x i - x j) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hij)
  have htri_sq : ∀ c : ℂ, Complex.normSq (x i - x j) / 2 ≤
      Complex.normSq (x i - c) + Complex.normSq (x j - c) := fun c ↦ by
    have hle : ‖x i - x j‖ ≤ ‖x i - c‖ + ‖x j - c‖ :=
      (show ‖x i - x j‖ = ‖(x i - c) - (x j - c)‖ by ring_nf) ▸ norm_sub_le _ _
    have hsq : ‖x i - x j‖ ^ 2 ≤ 2 * ‖x i - c‖ ^ 2 + 2 * ‖x j - c‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x i - c‖ - ‖x j - c‖), norm_nonneg (x i - x j)]
    simp only [Complex.normSq_eq_norm_sq]; linarith
  have hne_idx : i ≠ j := fun h ↦ hij (congrArg x h)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · rw [constellationAWGNMMSE_zero]
    set m₀ : ℂ := (Fintype.card ι : ℝ)⁻¹ • ∑ k : ι, x k
    have hpair : Complex.normSq (x i - m₀) + Complex.normSq (x j - m₀) ≤
        ∑ k : ι, Complex.normSq (x k - m₀) := by
      rw [← Finset.sum_pair hne_idx (f := fun k ↦ Complex.normSq (x k - m₀))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ Complex.normSq_nonneg _
    exact mul_pos (inv_pos.mpr hcard_pos)
      (lt_of_lt_of_le (half_pos hdiff_pos) ((htri_sq m₀).trans hpair))
  · have hv : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
    rw [constellationAWGNMMSE_eq_integral_mixture x hγ_pos]
    set g : ℂ → ℝ := fun z ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι,
      complexAWGNKernelDensity γ⁻¹ (z - x k) *
        Complex.normSq (x k - constellationPosteriorMean x γ⁻¹ z)
    have hg_pos : ∀ z : ℂ, 0 < g z := fun z ↦ by
      set c := constellationPosteriorMean x γ⁻¹ z
      set kmin := min (complexAWGNKernelDensity γ⁻¹ (z - x i))
        (complexAWGNKernelDensity γ⁻¹ (z - x j))
      have hkmin : 0 < kmin :=
        lt_min (complexAWGNKernelDensity_pos hv _) (complexAWGNKernelDensity_pos hv _)
      have hpair : kmin * (Complex.normSq (x i - c) + Complex.normSq (x j - c)) ≤
          ∑ k : ι, complexAWGNKernelDensity γ⁻¹ (z - x k) * Complex.normSq (x k - c) := by
        rw [mul_add]
        refine (add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Complex.normSq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (Complex.normSq_nonneg _))).trans ?_
        rw [← Finset.sum_pair hne_idx
          (f := fun k ↦ complexAWGNKernelDensity γ⁻¹ (z - x k) * Complex.normSq (x k - c))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ ↦ mul_nonneg (complexAWGNKernelDensity_nonneg hv.le _)
            (Complex.normSq_nonneg _)
      exact (mul_pos (inv_pos.mpr hcard_pos) (mul_pos hkmin (half_pos hdiff_pos))).trans_le
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (htri_sq c) hkmin.le).trans hpair)
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
    have hg_int : Integrable g := (integrable_finsetSum _ fun k _ ↦
      integrable_kernel_mul_normSq_sub_posteriorMean x hv k).const_mul _
    have hsupp : Function.support g = Set.univ := Set.ext fun z ↦ by
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]; exact (hg_pos z).ne'
    rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hg_pos z).le) hg_int, hsupp]; simp

/-- Complementary variance identity:
`∫ z, constellationMixtureDensity x v z * Complex.normSq (z - constellationPosteriorMean x v z)
  = v - constellationAWGNMMSE x v⁻¹`. -/
theorem integral_mixture_mul_normSq_sub_posteriorMean {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, constellationMixtureDensity x v z *
        Complex.normSq (z - constellationPosteriorMean x v z) =
      v - constellationAWGNMMSE x v⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt : ∀ z : ℂ, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        complexAWGNKernelDensity v (z - x i) * Complex.normSq (z - x i) =
      constellationMixtureDensity x v z * Complex.normSq (z - constellationPosteriorMean x v z) +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v (z - x i) *
          Complex.normSq (x i - constellationPosteriorMean x v z) := fun z ↦ by
    have hsq := sum_kernel_mul_normSq_sub_eq x hv z z
    have hsym : ∀ w : ℂ, Complex.normSq (w - z) = Complex.normSq (z - w) := fun w ↦ by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hsym] at hsq
    have hmul := congrArg ((Fintype.card ι : ℝ)⁻¹ * ·) hsq
    rw [mul_add, show (Fintype.card ι : ℝ)⁻¹ *
        ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z *
          Complex.normSq (z - constellationPosteriorMean x v z)) =
        constellationMixtureDensity x v z *
          Complex.normSq (z - constellationPosteriorMean x v z) by
        field_simp [hcard]] at hmul
    linarith
  have hint_ker : ∀ i : ι,
      Integrable (fun z : ℂ ↦ complexAWGNKernelDensity v (z - x i) * Complex.normSq (z - x i)) :=
    fun i ↦ by
    have h2 : Integrable (fun z : ℂ ↦ ‖z - x i‖ ^ 2) (complexGaussian1D (x i) v) := by
      have hsub := (memLp_id_complexGaussian1D (x i) v 2 (by simp)).sub (memLp_const (x i))
      exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    exact ((integrable_complexGaussian1D_iff (x i) hv _).mp h2).congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [smul_eq_mul, Complex.normSq_eq_norm_sq])
  have hint_lhs : Integrable (fun z : ℂ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      complexAWGNKernelDensity v (z - x i) * Complex.normSq (z - x i)) :=
    (integrable_finsetSum _ fun i _ ↦ hint_ker i).const_mul _
  have hint_mmse : Integrable (fun z : ℂ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      complexAWGNKernelDensity v (z - x i) *
        Complex.normSq (x i - constellationPosteriorMean x v z)) :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_kernel_mul_normSq_sub_posteriorMean x hv i).const_mul _
  have hint_mix : Integrable (fun z : ℂ ↦ constellationMixtureDensity x v z *
      Complex.normSq (z - constellationPosteriorMean x v z)) :=
    (hint_lhs.sub hint_mmse).congr (ae_of_all _ fun z ↦ by
      simp only [Pi.sub_apply]; linarith [hpt z])
  have hlhs_eval : ∫ z : ℂ, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      complexAWGNKernelDensity v (z - x i) * Complex.normSq (z - x i) = v := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_ker i]
    have heach : ∀ i : ι,
        ∫ z : ℂ, complexAWGNKernelDensity v (z - x i) * Complex.normSq (z - x i) = v := fun i ↦ by
      rw [integral_sub_right_eq_self (fun z ↦ complexAWGNKernelDensity v z * Complex.normSq z)
          (x i)]
      rw [show (fun n : ℂ ↦ complexAWGNKernelDensity v n * Complex.normSq n) =
          fun n ↦ complexAWGNKernelDensity v (n - 0) • ‖n‖ ^ 2 from funext fun n ↦ by
            rw [sub_zero, smul_eq_mul, Complex.normSq_eq_norm_sq],
        ← integral_complexGaussian1D 0 hv, integral_norm_sq_complexGaussian1D hv.le]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]
  have hmmse_eq : ∫ z : ℂ, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      complexAWGNKernelDensity v (z - x i) *
        Complex.normSq (x i - constellationPosteriorMean x v z) =
      constellationAWGNMMSE x v⁻¹ := by
    simpa [inv_inv] using (constellationAWGNMMSE_eq_integral_mixture x (inv_pos.mpr hv)).symm
  have hsum_int := integral_add hint_mix hint_mmse
  have hcongr := integral_congr_ae (ae_of_all (volume : Measure ℂ) hpt)
  linarith

/-- Semigroup convolution identity for the planar complex AWGN transition density:
`∫ z, K_v(z - c) * K_δ(w - z) = K_{v + δ}(w - c)` for `v, δ > 0`. -/
theorem convolution_complexAWGNKernelDensity {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (c w : ℂ) :
    ∫ z : ℂ, complexAWGNKernelDensity v (z - c) * complexAWGNKernelDensity δ (w - z) =
      complexAWGNKernelDensity (v + δ) (w - c) := by
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel
    (E := EuclideanSpace ℝ (Fin 2)) (t := v / 4) (s := δ / 4)
    (div_pos hv (by norm_num)) (div_pos hδ (by norm_num)))
    (complexToR2 (w - c))
  rw [convolution_def] at hconv
  simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  calc ∫ z : ℂ, complexAWGNKernelDensity v (z - c) * complexAWGNKernelDensity δ (w - z)
      = ∫ z : ℂ, complexAWGNKernelDensity v z * complexAWGNKernelDensity δ (w - c - z) := by
        rw [← integral_add_right_eq_self (fun z ↦ complexAWGNKernelDensity v (z - c) *
          complexAWGNKernelDensity δ (w - z)) c]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [add_sub_cancel_right, show w - (z + c) = w - c - z by ring]
    _ = ∫ z : ℂ, TauCeti.heatKernel (v / 4) (complexToR2 z) *
          TauCeti.heatKernel (δ / 4) (complexToR2 (w - c) - complexToR2 z) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [complexAWGNKernelDensity_eq_heatKernel, complexAWGNKernelDensity_eq_heatKernel,
          ← complexToR2_sub]
    _ = ∫ y : EuclideanSpace ℝ (Fin 2), TauCeti.heatKernel (v / 4) y *
          TauCeti.heatKernel (δ / 4) (complexToR2 (w - c) - y) :=
        measurePreserving_complexToR2.integral_comp' (fun y ↦
          TauCeti.heatKernel (v / 4) y * TauCeti.heatKernel (δ / 4) (complexToR2 (w - c) - y))
    _ = TauCeti.heatKernel (v / 4 + δ / 4) (complexToR2 (w - c)) := hconv
    _ = complexAWGNKernelDensity (v + δ) (w - c) := by
        rw [show v / 4 + δ / 4 = (v + δ) / 4 by ring, ← complexAWGNKernelDensity_eq_heatKernel]

/-- Antitonicity of `constellationAWGNMMSE x` on positive SNRs `Set.Ioi 0`. -/
theorem antitoneOn_constellationAWGNMMSE {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℂ) :
    AntitoneOn (constellationAWGNMMSE x) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hγ_lt
  · exact le_rfl
  set v₁ : ℝ := γ₁⁻¹
  set v₂ : ℝ := γ₂⁻¹
  set δ : ℝ := v₁ - v₂
  have hv₁ : 0 < v₁ := inv_pos.mpr hγ₁
  have hv₂ : 0 < v₂ := inv_pos.mpr hγ₂
  have hv_lt : v₂ < v₁ := by dsimp only [v₁, v₂]; gcongr
  have hδ : 0 < δ := sub_pos.mpr hv_lt
  have hv_sum : v₂ + δ = v₁ := by dsimp only [δ]; ring
  set R : ℝ := ∑ j : ι, ‖x j‖
  let F : ℂ × ℂ → ℝ := fun p ↦ complexAWGNKernelDensity δ (p.2 - p.1) *
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v₂ (p.1 - x i) *
      Complex.normSq (x i - constellationPosteriorMean x v₂ p.1))
  let G : ℂ × ℂ → ℝ := fun p ↦ complexAWGNKernelDensity δ (p.2 - p.1) *
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v₂ (p.1 - x i) *
      Complex.normSq (x i - constellationPosteriorMean x v₁ p.2))
  let B : ℂ × ℂ → ℝ := fun p ↦ complexAWGNKernelDensity δ (p.2 - p.1) *
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v₂ (p.1 - x i) * (2 * R) ^ 2)
  have hFG : ∀ p : ℂ × ℂ, F p ≤ G p := fun p ↦ by
    dsimp only [F, G]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (complexAWGNKernelDensity_nonneg hδ.le _)
    have hsq := sum_kernel_mul_normSq_sub_eq x hv₂ p.1 (constellationPosteriorMean x v₁ p.2)
    have hrem : 0 ≤ (Fintype.card ι : ℝ) * constellationMixtureDensity x v₂ p.1 *
        Complex.normSq (constellationPosteriorMean x v₂ p.1 -
          constellationPosteriorMean x v₁ p.2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (constellationMixtureDensity_nonneg x hv₂.le _))
        (Complex.normSq_nonneg _)
    linarith
  have hB_cont : Continuous B :=
    ((continuous_complexAWGNKernelDensity δ).comp (continuous_snd.sub continuous_fst)).mul
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        ((continuous_complexAWGNKernelDensity v₂).comp
          (continuous_fst.sub continuous_const)).mul continuous_const))
  have hF_cont : Continuous F :=
    ((continuous_complexAWGNKernelDensity δ).comp (continuous_snd.sub continuous_fst)).mul
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        ((continuous_complexAWGNKernelDensity v₂).comp
          (continuous_fst.sub continuous_const)).mul
          (Complex.continuous_normSq.comp (continuous_const.sub
            ((continuous_constellationPosteriorMean x hv₂).comp continuous_fst)))))
  have hG_cont : Continuous G :=
    ((continuous_complexAWGNKernelDensity δ).comp (continuous_snd.sub continuous_fst)).mul
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        ((continuous_complexAWGNKernelDensity v₂).comp
          (continuous_fst.sub continuous_const)).mul
          (Complex.continuous_normSq.comp (continuous_const.sub
            ((continuous_constellationPosteriorMean x hv₁).comp continuous_snd)))))
  have hB_int : Integrable B ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
    rw [integrable_prod_iff hB_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · dsimp only [B]; exact (integrable_complexAWGNKernelDensity hδ z).mul_const _
    · have hrow : ∀ z : ℂ, ∫ w : ℂ, ‖B (z, w)‖ =
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
            complexAWGNKernelDensity v₂ (z - x i) * (2 * R) ^ 2 := fun z ↦ by
        have hnn : ∀ w : ℂ, 0 ≤ B (z, w) := fun w ↦ mul_nonneg
          (complexAWGNKernelDensity_nonneg hδ.le _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (complexAWGNKernelDensity_nonneg hv₂.le _)
              (sq_nonneg _)))
        simp_rw [Real.norm_of_nonneg (hnn _)]
        dsimp only [B]
        rw [integral_mul_const, integral_complexAWGNKernelDensity hδ z, one_mul]
      simp_rw [hrow]
      exact (integrable_finsetSum _ fun i _ ↦
        (integrable_complexAWGNKernelDensity hv₂ (x i)).mul_const _).const_mul _
  have hF_nn : ∀ p : ℂ × ℂ, 0 ≤ F p := fun p ↦ mul_nonneg
    (complexAWGNKernelDensity_nonneg hδ.le _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (complexAWGNKernelDensity_nonneg hv₂.le _)
        (Complex.normSq_nonneg _)))
  have hG_le_B : ∀ p : ℂ × ℂ, ‖G p‖ ≤ B p := fun p ↦ by
    have hG_nn : 0 ≤ G p := mul_nonneg (complexAWGNKernelDensity_nonneg hδ.le _)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (complexAWGNKernelDensity_nonneg hv₂.le _) (Complex.normSq_nonneg _)))
    rw [Real.norm_of_nonneg hG_nn]
    dsimp only [G, B]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (complexAWGNKernelDensity_nonneg hv₂.le _))
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (complexAWGNKernelDensity_nonneg hδ.le _)
    have hnorm : ‖x i - constellationPosteriorMean x v₁ p.2‖ ≤ 2 * R := (norm_sub_le _ _).trans
      (add_le_add (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i))
        (norm_constellationPosteriorMean_le x hv₁ p.2)) |>.trans_eq (by ring)
    exact (Complex.normSq_eq_norm_sq _).symm ▸ pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hG_int : Integrable G ((volume : Measure ℂ).prod (volume : Measure ℂ)) :=
    hB_int.mono' hG_cont.aestronglyMeasurable (ae_of_all _ hG_le_B)
  have hF_int : Integrable F ((volume : Measure ℂ).prod (volume : Measure ℂ)) :=
    hB_int.mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (hF_nn p)]
      exact (hFG p).trans ((le_abs_self (G p)).trans (by rw [← Real.norm_eq_abs]; exact hG_le_B p)))
  have hF_eval : ∫ p : ℂ × ℂ, F p ∂((volume : Measure ℂ).prod (volume : Measure ℂ)) =
      constellationAWGNMMSE x γ₂ := by
    rw [integral_prod F hF_int, constellationAWGNMMSE_eq_integral_mixture x hγ₂]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [F]
    rw [integral_mul_const, integral_complexAWGNKernelDensity hδ z, one_mul]
  have hG_eval : ∫ p : ℂ × ℂ, G p ∂((volume : Measure ℂ).prod (volume : Measure ℂ)) =
      constellationAWGNMMSE x γ₁ := by
    rw [integral_prod_symm G hG_int, constellationAWGNMMSE_eq_integral_mixture x hγ₁]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [G]
    have hint_slice : ∀ i : ι, Integrable (fun z : ℂ ↦ complexAWGNKernelDensity δ (w - z) *
        (complexAWGNKernelDensity v₂ (z - x i) *
          Complex.normSq (x i - constellationPosteriorMean x v₁ w))) := fun i ↦ by
      have hcont : Continuous (fun z : ℂ ↦ complexAWGNKernelDensity δ (w - z) *
          (complexAWGNKernelDensity v₂ (z - x i) *
            Complex.normSq (x i - constellationPosteriorMean x v₁ w))) :=
        ((continuous_complexAWGNKernelDensity δ).comp (continuous_const.sub continuous_id)).mul
          (((continuous_complexAWGNKernelDensity v₂).comp
            (continuous_id.sub continuous_const)).mul continuous_const)
      refine ((integrable_complexAWGNKernelDensity hv₂ (x i)).const_mul
        ((Real.pi * δ)⁻¹ * Complex.normSq (x i - constellationPosteriorMean x v₁ w))).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (complexAWGNKernelDensity_nonneg hδ.le _)
        (mul_nonneg (complexAWGNKernelDensity_nonneg hv₂.le _) (Complex.normSq_nonneg _)))]
      calc complexAWGNKernelDensity δ (w - z) * (complexAWGNKernelDensity v₂ (z - x i) *
              Complex.normSq (x i - constellationPosteriorMean x v₁ w))
          ≤ (Real.pi * δ)⁻¹ * (complexAWGNKernelDensity v₂ (z - x i) *
              Complex.normSq (x i - constellationPosteriorMean x v₁ w)) :=
            mul_le_mul_of_nonneg_right (complexAWGNKernelDensity_le hδ _)
              (mul_nonneg (complexAWGNKernelDensity_nonneg hv₂.le _) (Complex.normSq_nonneg _))
        _ = _ := by ring
    have heq_w : (fun z : ℂ ↦ complexAWGNKernelDensity δ (w - z) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity v₂ (z - x i) *
            Complex.normSq (x i - constellationPosteriorMean x v₁ w))) =
        fun z ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, complexAWGNKernelDensity δ (w - z) *
          (complexAWGNKernelDensity v₂ (z - x i) *
            Complex.normSq (x i - constellationPosteriorMean x v₁ w)) :=
      funext fun z ↦ by rw [mul_left_comm, Finset.mul_sum]
    rw [heq_w, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_slice i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [integral_mul_const]
    congr 1
    rw [show (fun z : ℂ ↦ complexAWGNKernelDensity δ (w - z) *
        complexAWGNKernelDensity v₂ (z - x i)) =
      fun z : ℂ ↦ complexAWGNKernelDensity v₂ (z - x i) *
        complexAWGNKernelDensity δ (w - z) from funext fun z ↦ mul_comm _ _,
      convolution_complexAWGNKernelDensity hv₂ hδ (x i) w, hv_sum]
  linarith [integral_mono hF_int hG_int hFG]

end PosteriorMeanAndMMSE

end InformationTheory

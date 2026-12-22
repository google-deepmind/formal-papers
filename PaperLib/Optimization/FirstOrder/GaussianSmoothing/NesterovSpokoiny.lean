/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Gaussian Finite-Difference Oracles and Nesterov–Spokoiny Bias Bounds

Building on `PaperLib.Optimization.gaussianSmooth` and `PaperLib.Optimization.gaussianSmoothGrad`
from `PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic` on a finite-dimensional real inner
product space `E`, this module defines the two-point Gaussian zeroth-order finite-difference
gradient estimator `PaperLib.Optimization.gaussianFiniteDiff`, proves covariance, reconstruction,
and third/fourth norm-moment identities and bounds under `ProbabilityTheory.stdGaussian E`,
establishes coordinate-free Stein unbiasedness of `gaussianFiniteDiff` for globally `L`-smooth
objectives, and proves the Nesterov–Spokoiny `(μ * L / 2) * (finrank ℝ E + 3) ^ (3 / 2)` gradient
bias bounds together with quadratic exactness and non-quadratic sharpness witnesses.

## Main declarations

* `PaperLib.Optimization.gaussianSmooth_neg_radius`,
  `PaperLib.Optimization.gaussianSmoothGrad_neg_radius`: evenness of `gaussianSmooth` and
  `gaussianSmoothGrad` in the smoothing scale `μ`.
* `PaperLib.Optimization.gaussianFiniteDiff`, `PaperLib.Optimization.gaussianFiniteDiff_def`,
  `PaperLib.Optimization.gaussianFiniteDiff_zero_radius`,
  `PaperLib.Optimization.gaussianFiniteDiff_const`,
  `PaperLib.Optimization.gaussianFiniteDiff_zero_fun`,
  `PaperLib.Optimization.gaussianFiniteDiff_add_const`,
  `PaperLib.Optimization.gaussianFiniteDiff_neg`: two-point Gaussian finite-difference gradient
  estimator and `@[simp, grind =]` API.
* `PaperLib.Optimization.integral_inner_mul_inner_stdGaussian`,
  `PaperLib.Optimization.integral_inner_smul_stdGaussian`,
  `PaperLib.Optimization.integral_norm_pow_four_stdGaussian`,
  `PaperLib.Optimization.integral_norm_pow_three_stdGaussian_le`: covariance, vector
  reconstruction, and fourth/third norm-moment identities and bounds under
  `ProbabilityTheory.stdGaussian E`.
* `PaperLib.Optimization.integral_gaussianFiniteDiff_eq_gaussianSmoothGrad`: coordinate-free Stein
  unbiasedness `∫ u, gaussianFiniteDiff μ f x u ∂stdGaussian E = gaussianSmoothGrad μ g x` for
  `μ ≠ 0`.
* `PaperLib.Optimization.norm_gaussianSmoothGrad_sub_le`,
  `PaperLib.Optimization.norm_gaussianSmoothGrad_sub_sq_le`: Nesterov–Spokoiny gradient bias bounds
  in terms of `μ * L * (finrank ℝ E + 3) ^ (3 / 2)`.
* `PaperLib.Optimization.hasLipschitzGrad_cos`,
  `PaperLib.Optimization.gaussSmoothGrad_cos_ne`: non-quadratic smoothness and bias sharpness
  witness on `ℝ`.

## References

* Wanli Shi, Hongchang Gao, Bin Gu, *Gradient-Free Method for Heavily Constrained Nonconvex
  Optimization*, arXiv:2409.00459 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Evenness in radius and Gaussian finite-difference estimator API -/

section RadiusEvenness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurePreserving_neg_stdGaussian :
    MeasurePreserving (fun u : E ↦ -u) (ProbabilityTheory.stdGaussian E)
      (ProbabilityTheory.stdGaussian E) := by
  let fNeg : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := norm_neg }
  refine ⟨measurable_neg, ?_⟩
  rw [show (fun u : E ↦ -u) = ⇑fNeg from rfl, stdGaussian_map fNeg]

/-- Gaussian smoothing is even in the smoothing radius `μ`. -/
theorem gaussianSmooth_neg_radius (μ : ℝ) (f : E → ℝ) (x : E) :
    gaussianSmooth (-μ) f x = gaussianSmooth μ f x := by
  rw [gaussianSmooth_def, gaussianSmooth_def]
  have hcomp := (measurePreserving_neg_stdGaussian (E := E)).integral_comp
    measurableEmbedding_neg (fun u : E ↦ f (x + μ • u))
  simpa only [Function.comp_def, smul_neg, neg_smul] using hcomp

/-- Smoothed gradient fields are even in the smoothing radius `μ`. -/
theorem gaussianSmoothGrad_neg_radius (μ : ℝ) (g : E → E) (x : E) :
    gaussianSmoothGrad (-μ) g x = gaussianSmoothGrad μ g x := by
  rw [gaussianSmoothGrad_def, gaussianSmoothGrad_def]
  have hcomp := (measurePreserving_neg_stdGaussian (E := E)).integral_comp
    measurableEmbedding_neg (fun u : E ↦ g (x + μ • u))
  simpa only [Function.comp_def, smul_neg, neg_smul] using hcomp

end RadiusEvenness

section GaussianFiniteDiffDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-point Gaussian zeroth-order finite-difference gradient estimator
`((f (x + μ • u) - f x) / μ) • u`. -/
@[expose]
def gaussianFiniteDiff (μ : ℝ) (f : E → ℝ) (x u : E) : E :=
  ((f (x + μ • u) - f x) / μ) • u

/-- Defining formula for `PaperLib.Optimization.gaussianFiniteDiff`. -/
theorem gaussianFiniteDiff_def (μ : ℝ) (f : E → ℝ) (x u : E) :
    gaussianFiniteDiff μ f x u = ((f (x + μ • u) - f x) / μ) • u := rfl

/-- The Gaussian finite-difference estimator vanishes when the smoothing radius is `0`. -/
@[simp, grind =]
theorem gaussianFiniteDiff_zero_radius (f : E → ℝ) (x u : E) :
    gaussianFiniteDiff 0 f x u = 0 := by
  simp [gaussianFiniteDiff_def]

/-- The Gaussian finite-difference estimator of a constant function vanishes. -/
@[simp]
theorem gaussianFiniteDiff_const (μ c : ℝ) (x u : E) :
    gaussianFiniteDiff μ (fun _ ↦ c) x u = 0 := by
  simp [gaussianFiniteDiff_def]

/-- The Gaussian finite-difference estimator of the zero function vanishes. -/
@[simp, grind =]
theorem gaussianFiniteDiff_zero_fun (μ : ℝ) (x u : E) :
    gaussianFiniteDiff μ 0 x u = 0 := by
  simp [gaussianFiniteDiff_def]

/-- Adding a constant to the objective leaves the Gaussian finite-difference estimator unchanged. -/
@[simp]
theorem gaussianFiniteDiff_add_const (μ c : ℝ) (f : E → ℝ) (x u : E) :
    gaussianFiniteDiff μ (fun y ↦ f y + c) x u = gaussianFiniteDiff μ f x u := by
  simp [gaussianFiniteDiff_def]

/-- The Gaussian finite-difference estimator commutes with negation of the objective. -/
theorem gaussianFiniteDiff_neg (μ : ℝ) (f : E → ℝ) (x u : E) :
    gaussianFiniteDiff μ (-f) x u = -gaussianFiniteDiff μ f x u := by
  simp only [gaussianFiniteDiff_def, Pi.neg_apply]
  rw [← neg_smul]
  congr 1
  ring

end GaussianFiniteDiffDefs

/-! ### Norm moments and covariance identities under `stdGaussian E` -/

section GaussianNormMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_pow_stdGaussian (k : ℕ) :
    Integrable (fun u : E ↦ ‖u‖ ^ k) (ProbabilityTheory.stdGaussian E) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem : MemLp (id : E → E) (k : ℝ≥0∞) (ProbabilityTheory.stdGaussian E) :=
      IsGaussian.memLp_id (ProbabilityTheory.stdGaussian E) k (by simp)
    exact hmem.integrable_norm_pow hk

private lemma integrable_inner_smul_stdGaussian (v : E) :
    Integrable (fun u : E ↦ ⟪v, u⟫ • u) (ProbabilityTheory.stdGaussian E) := by
  have hL : MemLp (fun u : E ↦ ⟪v, u⟫) 2 (ProbabilityTheory.stdGaussian E) :=
    TauCeti.Probability.memLp_inner_stdGaussian v 2 (by simp)
  have hid : MemLp (id : E → E) 2 (ProbabilityTheory.stdGaussian E) :=
    IsGaussian.memLp_two_id
  exact memLp_one_iff_integrable.1 (hL.smul hid)

/-- Covariance identity for linear observables under `ProbabilityTheory.stdGaussian E`:
`∫ u, ⟪v, u⟫ * ⟪w, u⟫ ∂stdGaussian E = ⟪v, w⟫`. -/
theorem integral_inner_mul_inner_stdGaussian (v w : E) :
    ∫ u, ⟪v, u⟫ * ⟪w, u⟫ ∂ProbabilityTheory.stdGaussian E = ⟪v, w⟫ := by
  have h := congrArg (fun B ↦ B v w) (covarianceBilin_stdGaussian (E := E))
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, innerSL_apply_apply (𝕜 := ℝ)] at h
  simpa only [id_eq, integral_id_stdGaussian, sub_zero] using h

/-- Vector-valued reconstruction identity under `ProbabilityTheory.stdGaussian E`:
`∫ u, ⟪v, u⟫ • u ∂stdGaussian E = v`. -/
theorem integral_inner_smul_stdGaussian (v : E) :
    ∫ u, ⟪v, u⟫ • u ∂ProbabilityTheory.stdGaussian E = v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hint := integrable_inner_smul_stdGaussian v
  have hcomm : ⟪∫ u, ⟪v, u⟫ • u ∂ProbabilityTheory.stdGaussian E, w⟫ =
      ∫ u, ⟪v, u⟫ * ⟪w, u⟫ ∂ProbabilityTheory.stdGaussian E := by
    rw [real_inner_comm, ← integral_inner hint]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [real_inner_smul_right, mul_comm]
  rw [hcomm, integral_inner_mul_inner_stdGaussian]

/-- Expected fourth power of the norm under `ProbabilityTheory.stdGaussian E` equals
`finrank ℝ E * (finrank ℝ E + 2)`. -/
theorem integral_norm_pow_four_stdGaussian :
    ∫ u, ‖u‖ ^ 4 ∂ProbabilityTheory.stdGaussian E =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) := by
  let b := stdOrthonormalBasis ℝ E
  have hexp : ∀ u : E, ‖u‖ ^ 4 =
      ∑ i, ∑ j, ⟪b i, u⟫ * ⟪b i, u⟫ * ⟪b j, u⟫ * ⟪b j, u⟫ := fun u ↦ by
    have h2 : ‖u‖ ^ 2 = ∑ i, ⟪b i, u⟫ ^ 2 := (b.sum_sq_inner_right u).symm
    calc ‖u‖ ^ 4 = (‖u‖ ^ 2) * (‖u‖ ^ 2) := by ring
      _ = (∑ i, ⟪b i, u⟫ ^ 2) * (∑ j, ⟪b j, u⟫ ^ 2) := by rw [h2]
      _ = ∑ i, ∑ j, ⟪b i, u⟫ ^ 2 * ⟪b j, u⟫ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i, ∑ j, ⟪b i, u⟫ * ⟪b i, u⟫ * ⟪b j, u⟫ * ⟪b j, u⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun u : E ↦ ⟪b i, u⟫ * ⟪b i, u⟫ * ⟪b j, u⟫ * ⟪b j, u⟫)
        (ProbabilityTheory.stdGaussian E) := fun i j ↦ by
    let L : Fin 4 → StrongDual ℝ E := ![innerSL ℝ (b i), innerSL ℝ (b i),
      innerSL ℝ (b j), innerSL ℝ (b j)]
    have hprod := IsGaussian.integrable_prod_clm (ProbabilityTheory.stdGaussian E)
      (Finset.univ : Finset (Fin 4)) L 0
    simpa [L, Fin.prod_univ_four, mul_assoc] using hprod
  have hcov : ∀ i j : Fin (Module.finrank ℝ E),
      covarianceBilinDual (ProbabilityTheory.stdGaussian E)
        (innerSL ℝ (b i)) (innerSL ℝ (b j)) = ⟪b i, b j⟫ := fun i j ↦ by
    have h1 := congrArg (fun B ↦ B (b i) (b j)) (covarianceBilin_stdGaussian (E := E))
    rw [covarianceBilin_eq_covarianceBilinDual, innerSL_apply_apply (𝕜 := ℝ)] at h1
    exact h1
  have hquad : ∀ i j : Fin (Module.finrank ℝ E),
      ∫ u, ⟪b i, u⟫ * ⟪b i, u⟫ * ⟪b j, u⟫ * ⟪b j, u⟫ ∂ProbabilityTheory.stdGaussian E =
        1 + 2 * (if i = j then (1 : ℝ) else 0) := fun i j ↦ by
    have h4 := IsGaussian.integral_mul_mul_mul_sub_dual (ProbabilityTheory.stdGaussian E)
      (innerSL ℝ (b i)) (innerSL ℝ (b i)) (innerSL ℝ (b j)) (innerSL ℝ (b j))
    simp only [id_eq, integral_id_stdGaussian, sub_zero, innerSL_apply_apply, hcov] at h4
    have horth := orthonormal_iff_ite.mp b.orthonormal
    rw [h4, horth i i, horth j j, horth i j]
    simp only [↓reduceIte, one_mul]
    split_ifs <;> ring
  calc ∫ u, ‖u‖ ^ 4 ∂ProbabilityTheory.stdGaussian E
      = ∫ u, ∑ i, ∑ j, ⟪b i, u⟫ * ⟪b i, u⟫ * ⟪b j, u⟫ * ⟪b j, u⟫
          ∂ProbabilityTheory.stdGaussian E := integral_congr_ae (ae_of_all _ hexp)
    _ = ∑ i, ∫ u, ∑ j, ⟪b i, u⟫ * ⟪b i, u⟫ * ⟪b j, u⟫ * ⟪b j, u⟫
          ∂ProbabilityTheory.stdGaussian E :=
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
    _ = ∑ i, ∑ j, ∫ u, ⟪b i, u⟫ * ⟪b i, u⟫ * ⟪b j, u⟫ * ⟪b j, u⟫
          ∂ProbabilityTheory.stdGaussian E := by
        refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    _ = ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), (1 + 2 * (if i = j then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hquad i j
    _ = (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring

/-- Nesterov–Spokoiny third-moment bound under `ProbabilityTheory.stdGaussian E`:
`∫ u, ‖u‖ ^ 3 ∂stdGaussian E ≤ (finrank ℝ E + 3) ^ (3 / 2 : ℝ)`. -/
theorem integral_norm_pow_three_stdGaussian_le :
    ∫ u, ‖u‖ ^ 3 ∂ProbabilityTheory.stdGaussian E ≤
      ((Module.finrank ℝ E : ℝ) + 3) ^ (3 / 2 : ℝ) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set m := ProbabilityTheory.stdGaussian E
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have h2_mem : MemLp (fun u : E ↦ ‖u‖) 2 m := IsGaussian.memLp_two_id.norm
  have h4_mem : MemLp (fun u : E ↦ ‖u‖ ^ 2) 2 m := by
    have h4 := IsGaussian.memLp_id m 4 (by simp)
    have hr := (memLp_norm_rpow_iff (p := 4) (q := 2) h4.aestronglyMeasurable
      (by norm_num) (by simp)).2
    have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    simpa [Real.rpow_two, h42] using hr (by simpa [h42] using h4)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := m) (p := 2) (q := 2)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (ae_of_all _ fun u ↦ sq_nonneg ‖u‖) (ae_of_all _ fun u ↦ norm_nonneg u)
    (by simpa [ENNReal.ofReal_ofNat] using h4_mem)
    (by simpa [ENNReal.ofReal_ofNat] using h2_mem)
  have h3_eq : (fun u : E ↦ ‖u‖ ^ 3) = fun u : E ↦ ‖u‖ ^ 2 * ‖u‖ := funext fun u ↦ by ring
  have h4_eq : (fun u : E ↦ (‖u‖ ^ 2) ^ (2 : ℝ)) = fun u : E ↦ ‖u‖ ^ 4 :=
    funext fun u ↦ by rw [Real.rpow_two]; ring
  have h2_eq : (fun u : E ↦ ‖u‖ ^ (2 : ℝ)) = fun u : E ↦ ‖u‖ ^ 2 :=
    funext fun u ↦ Real.rpow_two ‖u‖
  rw [h3_eq]
  refine hcs.trans ?_
  rw [h4_eq, h2_eq, integral_norm_pow_four_stdGaussian, integral_norm_sq_stdGaussian]
  have hsq :
      ((d * (d + 2)) ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) ^ 2 ≤ ((d + 3) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((d * (d + 2)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hd_nn, ← Real.rpow_natCast ((d + 3) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

end GaussianNormMoments

/-! ### Stein unbiasedness and Nesterov–Spokoiny bias bounds -/

section SteinAndBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_grad_comp_add_smul_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    Integrable (fun u : E ↦ g (x + μ • u)) (ProbabilityTheory.stdGaussian E) :=
  integrable_comp_add_smul_stdGaussian_of_lipschitz h.lipschitz μ x

private lemma integrable_gaussianFiniteDiff {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    Integrable (gaussianFiniteDiff μ f x) (ProbabilityTheory.stdGaussian E) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · have h0 : gaussianFiniteDiff (0 : ℝ) f x = 0 :=
      funext fun u ↦ gaussianFiniteDiff_zero_radius f x u
    rw [h0]
    exact integrable_zero _ _ _
  let m := ProbabilityTheory.stdGaussian E
  have hcont : Continuous (gaussianFiniteDiff μ f x) := by
    have hfun : gaussianFiniteDiff μ f x = fun u ↦ ((f (x + μ • u) - f x) / μ) • u :=
      funext fun u ↦ gaussianFiniteDiff_def μ f x u
    rw [hfun]
    exact (((h.continuous.comp (by fun_prop)).sub continuous_const).div_const μ).smul continuous_id
  have hdom : Integrable
      (fun u : E ↦ ‖g x‖ * ‖u‖ ^ 2 + (L / 2 * |μ|) * ‖u‖ ^ 3) m :=
    ((integrable_norm_pow_stdGaussian 2).const_mul ‖g x‖).add
      ((integrable_norm_pow_stdGaussian 3).const_mul (L / 2 * |μ|))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hsand := h.abs_sub_sub_inner_le x (x + μ • u)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsand
  have htri := abs_add_le (f (x + μ • u) - f x - ⟪g x, μ • u⟫) ⟪g x, μ • u⟫
  have hrew : (f (x + μ • u) - f x - ⟪g x, μ • u⟫) + ⟪g x, μ • u⟫ = f (x + μ • u) - f x := by
    ring
  rw [hrew] at htri
  have hin : |⟪g x, μ • u⟫| ≤ |μ| * ‖g x‖ * ‖u‖ := by
    rw [real_inner_smul_right, abs_mul]
    calc |μ| * |⟪g x, u⟫| ≤ |μ| * (‖g x‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg μ)
      _ = |μ| * ‖g x‖ * ‖u‖ := by ring
  have hdiff_le : |f (x + μ • u) - f x| ≤ |μ| * (‖g x‖ * ‖u‖ + L / 2 * |μ| * ‖u‖ ^ 2) := by
    calc |f (x + μ • u) - f x|
        ≤ L / 2 * (μ ^ 2 * ‖u‖ ^ 2) + |μ| * ‖g x‖ * ‖u‖ := by linarith
      _ = |μ| * (‖g x‖ * ‖u‖ + L / 2 * |μ| * ‖u‖ ^ 2) := by
          rw [← sq_abs μ]; ring
  have hμ_pos : 0 < |μ| := abs_pos.2 hμ
  rw [gaussianFiniteDiff_def, norm_smul, Real.norm_eq_abs, abs_div]
  calc (|f (x + μ • u) - f x| / |μ|) * ‖u‖
      ≤ (|μ| * (‖g x‖ * ‖u‖ + L / 2 * |μ| * ‖u‖ ^ 2) / |μ|) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiff_le hμ_pos.le) (norm_nonneg u)
    _ = ‖g x‖ * ‖u‖ ^ 2 + (L / 2 * |μ|) * ‖u‖ ^ 3 := by
        rw [mul_div_cancel_left₀ _ hμ_pos.ne']
        ring

private lemma integral_inner_gaussianFiniteDiff_basis {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) (hμ : μ ≠ 0) (x : E)
    (i : Fin (n + 1)) :
    ∫ u, ⟪gaussianFiniteDiff μ f x u, b i⟫ ∂ProbabilityTheory.stdGaussian E =
      ∫ u, ⟪g (x + μ • u), b i⟫ ∂ProbabilityTheory.stdGaussian E := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let πγ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1
  let T : (Fin (n + 1) → ℝ) → E := fun z ↦ ∑ j, z j • b j
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  let S : (Fin n → ℝ) → E := fun w ↦ ∑ k : Fin n, w k • b (i.succAbove k)
  have hstd : ProbabilityTheory.stdGaussian E = πγ.map T :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hT_cont : Continuous T := by fun_prop
  have hmp : MeasurePreserving e (γ.prod γn) πγ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) i).symm
  have hTe : ∀ (t : ℝ) (w : Fin n → ℝ), T (e (t, w)) = t • b i + S w := fun t w ↦ by
    simp only [T, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.insertNth_apply_succAbove]
  have hinner_Te : ∀ (t : ℝ) (w : Fin n → ℝ), ⟪T (e (t, w)), b i⟫ = t := fun t w ↦ by
    rw [hTe t w, inner_add_left, real_inner_smul_left]
    have hS : ⟪S w, b i⟫ = 0 := by
      simp only [S, sum_inner, real_inner_smul_left]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [b.inner_eq_zero (Fin.succAbove_ne i k), mul_zero]
    rw [hS, add_zero, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one]
  have hLHS_int : Integrable (fun u : E ↦ ⟪gaussianFiniteDiff μ f x u, b i⟫)
      (ProbabilityTheory.stdGaussian E) :=
    (integrable_gaussianFiniteDiff h μ x).inner_const (b i)
  have hRHS_int : Integrable (fun u : E ↦ ⟪g (x + μ • u), b i⟫)
      (ProbabilityTheory.stdGaussian E) :=
    (integrable_grad_comp_add_smul_of_hasLipschitzGrad h μ x).inner_const (b i)
  have hLHS_map : Integrable (fun u : E ↦ ⟪gaussianFiniteDiff μ f x u, b i⟫) (πγ.map T) := by
    rwa [← hstd]
  have hRHS_map : Integrable (fun u : E ↦ ⟪g (x + μ • u), b i⟫) (πγ.map T) := by
    rwa [← hstd]
  let F₁ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ ⟪gaussianFiniteDiff μ f x (T (e p)), b i⟫
  let F₂ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ ⟪g (x + μ • (T (e p))), b i⟫
  have hF₁_int : Integrable F₁ (γ.prod γn) := by
    have h1 : Integrable (fun z : Fin (n + 1) → ℝ ↦ ⟪gaussianFiniteDiff μ f x (T z), b i⟫) πγ :=
      (integrable_map_measure hLHS_map.aestronglyMeasurable hT_cont.aemeasurable).1 hLHS_map
    exact (hmp.integrable_comp_emb e.measurableEmbedding).2 h1
  have hF₂_int : Integrable F₂ (γ.prod γn) := by
    have h2 : Integrable (fun z : Fin (n + 1) → ℝ ↦ ⟪g (x + μ • T z), b i⟫) πγ :=
      (integrable_map_measure hRHS_map.aestronglyMeasurable hT_cont.aemeasurable).1 hRHS_map
    exact (hmp.integrable_comp_emb e.measurableEmbedding).2 h2
  have hLHS_eq : ∫ u, ⟪gaussianFiniteDiff μ f x u, b i⟫ ∂ProbabilityTheory.stdGaussian E =
      ∫ w, (∫ t, F₁ (t, w) ∂γ) ∂γn := by
    rw [hstd, integral_map hT_cont.aemeasurable hLHS_map.aestronglyMeasurable, ← hmp.integral_comp']
    exact integral_prod_symm F₁ hF₁_int
  have hRHS_eq : ∫ u, ⟪g (x + μ • u), b i⟫ ∂ProbabilityTheory.stdGaussian E =
      ∫ w, (∫ t, F₂ (t, w) ∂γ) ∂γn := by
    rw [hstd, integral_map hT_cont.aemeasurable hRHS_map.aestronglyMeasurable, ← hmp.integral_comp']
    exact integral_prod_symm F₂ hF₂_int
  rw [hLHS_eq, hRHS_eq]
  refine integral_congr_ae ?_
  filter_upwards [hF₁_int.prod_left_ae, hF₂_int.prod_left_ae] with w hw₁ hw₂
  let φ : ℝ → ℝ := fun t ↦ (f (x + μ • (t • b i + S w)) - f x) / μ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪g (x + μ • (t • b i + S w)), b i⟫ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + μ • (s • b i + S w)) (μ • b i) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • b i + S w) (b i) t := by
        simpa using ((hasDerivAt_id t).smul_const (b i)).add_const (S w)
      simpa using (h1.const_smul μ).const_add x
    have hcomp := (h.hasFDerivAt (x + μ • (t • b i + S w))).comp_hasDerivAt t hline
    have hdiv := (hcomp.sub_const (f x)).div_const μ
    refine hdiv.congr_deriv ?_
    simp only [innerSL_apply_apply, real_inner_smul_right]
    exact mul_div_cancel_left₀ _ hμ
  have hF₁_fun : (fun t : ℝ ↦ F₁ (t, w)) = fun t ↦ t * φ t := by
    ext t
    simp only [F₁, gaussianFiniteDiff_def, real_inner_smul_left]
    rw [hinner_Te, hTe]
    dsimp only [φ]
    ring
  have hF₂_fun : (fun t : ℝ ↦ F₂ (t, w)) = deriv φ := by
    ext t
    simp only [F₂, hTe, (hφ_deriv t).deriv]
  rw [hF₁_fun, hF₂_fun]
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ
    (fun t ↦ (hφ_deriv t).differentiableAt)
    (by simpa only [hF₁_fun] using hw₁)
    (by simpa only [hF₂_fun] using hw₂)

/-- **Stein unbiasedness of the Gaussian finite-difference estimator:** for any `L`-smooth pair
`(f, g)` and nonzero smoothing radius `μ ≠ 0`,
`∫ u, gaussianFiniteDiff μ f x u ∂stdGaussian E = gaussianSmoothGrad μ g x`. -/
theorem integral_gaussianFiniteDiff_eq_gaussianSmoothGrad {L μ : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hμ : μ ≠ 0) (x : E) :
    ∫ u, gaussianFiniteDiff μ f x u ∂ProbabilityTheory.stdGaussian E =
      gaussianSmoothGrad μ g x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  have hd_pos : 0 < Module.finrank ℝ E := finrank_pos
  let n := Module.finrank ℝ E - 1
  have hn : n + 1 = Module.finrank ℝ E := Nat.sub_add_cancel hd_pos
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hn.symm)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hint_fd := integrable_gaussianFiniteDiff h μ x
  have hint_g := integrable_grad_comp_add_smul_of_hasLipschitzGrad h μ x
  have hLHS : ⟪∫ u, gaussianFiniteDiff μ f x u ∂ProbabilityTheory.stdGaussian E, v⟫ =
      ∫ u, ⟪gaussianFiniteDiff μ f x u, v⟫ ∂ProbabilityTheory.stdGaussian E := by
    rw [real_inner_comm, ← integral_inner hint_fd]
    exact integral_congr_ae (ae_of_all _ fun u ↦ real_inner_comm _ _)
  have hRHS : ⟪gaussianSmoothGrad μ g x, v⟫ =
      ∫ u, ⟪g (x + μ • u), v⟫ ∂ProbabilityTheory.stdGaussian E := by
    rw [gaussianSmoothGrad_def, real_inner_comm, ← integral_inner hint_g]
    exact integral_congr_ae (ae_of_all _ fun u ↦ real_inner_comm _ _)
  rw [hLHS, hRHS, ← b.sum_repr' v]
  simp_rw [inner_sum, real_inner_smul_right]
  rw [integral_finsetSum _ fun i _ ↦ (hint_fd.inner_const (b i)).const_mul _,
    integral_finsetSum _ fun i _ ↦ (hint_g.inner_const (b i)).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_inner_gaussianFiniteDiff_basis b h hμ x i]

/-- **Nesterov–Spokoiny gradient bias bound:** for `HasLipschitzGrad L f g` and `0 ≤ μ`,
`‖gaussianSmoothGrad μ g x - g x‖ ≤ (μ * L / 2) * (finrank ℝ E + 3) ^ (3 / 2 : ℝ)`. -/
theorem norm_gaussianSmoothGrad_sub_le {L μ : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hμ : 0 ≤ μ) (x : E) :
    ‖gaussianSmoothGrad μ g x - g x‖ ≤
      (μ * L / 2) * ((Module.finrank ℝ E : ℝ) + 3) ^ (3 / 2 : ℝ) := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · rw [gaussianSmoothGrad_zero, sub_self, norm_zero, zero_mul, zero_div, zero_mul]
  have hstein := integral_gaussianFiniteDiff_eq_gaussianSmoothGrad h hμ_pos.ne' x
  have hgx := integral_inner_smul_stdGaussian (g x)
  have hint_fd := integrable_gaussianFiniteDiff h μ x
  have hint_gx := integrable_inner_smul_stdGaussian (g x)
  have hdiff : gaussianSmoothGrad μ g x - g x =
      ∫ u, ((f (x + μ • u) - f x - ⟪g x, μ • u⟫) / μ) • u
        ∂ProbabilityTheory.stdGaussian E := by
    calc gaussianSmoothGrad μ g x - g x
        = (∫ u, gaussianFiniteDiff μ f x u ∂ProbabilityTheory.stdGaussian E) -
            (∫ u, ⟪g x, u⟫ • u ∂ProbabilityTheory.stdGaussian E) := by rw [hstein, hgx]
      _ = ∫ u, (gaussianFiniteDiff μ f x u - ⟪g x, u⟫ • u) ∂ProbabilityTheory.stdGaussian E :=
          (integral_sub hint_fd hint_gx).symm
      _ = ∫ u, ((f (x + μ • u) - f x - ⟪g x, μ • u⟫) / μ) • u
            ∂ProbabilityTheory.stdGaussian E := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          rw [gaussianFiniteDiff_def, ← sub_smul]
          congr 1
          rw [real_inner_smul_right]
          field_simp [hμ_pos.ne']
  rw [hdiff]
  have hint_norm : Integrable
      (fun u : E ↦ ‖((f (x + μ • u) - f x - ⟪g x, μ • u⟫) / μ) • u‖)
      (ProbabilityTheory.stdGaussian E) :=
    (hint_fd.sub hint_gx).norm.congr (ae_of_all _ fun u ↦ by
      dsimp only [Pi.sub_apply]
      rw [gaussianFiniteDiff_def, ← sub_smul, real_inner_smul_right]
      congr 2
      field_simp [hμ_pos.ne'])
  calc ‖∫ u, ((f (x + μ • u) - f x - ⟪g x, μ • u⟫) / μ) • u
          ∂ProbabilityTheory.stdGaussian E‖
      ≤ ∫ u, ‖((f (x + μ • u) - f x - ⟪g x, μ • u⟫) / μ) • u‖
          ∂ProbabilityTheory.stdGaussian E := norm_integral_le_integral_norm _
    _ ≤ ∫ u, (μ * L / 2) * ‖u‖ ^ 3 ∂ProbabilityTheory.stdGaussian E := by
        refine integral_mono hint_norm ((integrable_norm_pow_stdGaussian 3).const_mul _) fun u ↦ ?_
        have hsand := h.abs_sub_sub_inner_le x (x + μ • u)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ, mul_pow] at hsand
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hμ_pos]
        calc (|f (x + μ • u) - f x - ⟪g x, μ • u⟫| / μ) * ‖u‖
            ≤ ((L / 2 * (μ ^ 2 * ‖u‖ ^ 2)) / μ) * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hsand hμ_pos.le) (norm_nonneg u)
          _ = (μ * L / 2) * ‖u‖ ^ 3 := by
              field_simp [hμ_pos.ne']
    _ = (μ * L / 2) * ∫ u, ‖u‖ ^ 3 ∂ProbabilityTheory.stdGaussian E := integral_const_mul _ _
    _ ≤ (μ * L / 2) * ((Module.finrank ℝ E : ℝ) + 3) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left integral_norm_pow_three_stdGaussian_le
          (div_nonneg (mul_nonneg hμ h.nonneg) zero_le_two)

/-- Squared Nesterov–Spokoiny gradient bias bound, valid for every real `μ`:
`‖gaussianSmoothGrad μ g x - g x‖ ^ 2 ≤ μ ^ 2 * L ^ 2 * (finrank ℝ E + 3) ^ 3 / 4`. -/
theorem norm_gaussianSmoothGrad_sub_sq_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    ‖gaussianSmoothGrad μ g x - g x‖ ^ 2 ≤
      μ ^ 2 * L ^ 2 * ((Module.finrank ℝ E : ℝ) + 3) ^ 3 / 4 := by
  have hbound_abs : ‖gaussianSmoothGrad μ g x - g x‖ ≤
      (|μ| * L / 2) * ((Module.finrank ℝ E : ℝ) + 3) ^ (3 / 2 : ℝ) := by
    rcases le_total 0 μ with hμ | hμ
    · simpa only [abs_of_nonneg hμ] using norm_gaussianSmoothGrad_sub_le h hμ x
    · rw [← gaussianSmoothGrad_neg_radius, ← abs_neg μ, abs_of_nonneg (neg_nonneg.2 hμ)]
      exact norm_gaussianSmoothGrad_sub_le h (neg_nonneg.2 hμ) x
  have hd_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) + 3 := by positivity
  have hsq : ‖gaussianSmoothGrad μ g x - g x‖ ^ 2 ≤
      ((|μ| * L / 2) * ((Module.finrank ℝ E : ℝ) + 3) ^ (3 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound_abs 2
  refine hsq.trans_eq ?_
  rw [mul_pow, div_pow, mul_pow, sq_abs, ← Real.rpow_natCast (_ ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul hd_nn]
  norm_num
  ring

end SteinAndBias

/-! ### Quadratic Stein witness and non-quadratic sharpness witness -/

section Witnesses

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- General `[Nontrivial E]` witness simultaneously confirming strict positivity of the quadratic
smoothing shift, invariance of `gaussianSmoothGrad 1 id`, and exact Stein unbiasedness of
`gaussianFiniteDiff`. -/
private lemma exists_nontrivial_gaussianFiniteDiff_witness [Nontrivial E] :
    ∃ x : E, x ≠ 0 ∧
      HasLipschitzGrad 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) id ∧
      ‖x‖ ^ 2 / 2 < gaussianSmooth 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) x ∧
      gaussianSmoothGrad 1 id x = x ∧
      ∫ u, gaussianFiniteDiff 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) x u
        ∂ProbabilityTheory.stdGaussian E = x := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨x, hx, hasLipschitzGrad_half_norm_sq,
    lt_gaussianSmooth_half_norm_sq one_ne_zero x, gaussianSmoothGrad_id 1 x, ?_⟩
  rw [integral_gaussianFiniteDiff_eq_gaussianSmoothGrad hasLipschitzGrad_half_norm_sq
      one_ne_zero x,
    gaussianSmoothGrad_id]

end Quadratic

section NonQuadraticWitness

/-- `Real.cos` is `1`-smooth on `ℝ` with gradient `-Real.sin`. -/
theorem hasLipschitzGrad_cos : HasLipschitzGrad 1 Real.cos (-Real.sin) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (Real.hasDerivAt_cos x).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev, one_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y

/-- Non-quadratic sharpness witness on `ℝ`: the Gaussian smoothed gradient of `Real.cos` at
`π / 2` with radius `1` satisfies `gaussianSmoothGrad 1 (-Real.sin) (π / 2) ≠ -Real.sin (π / 2)`,
since `∫ u, Real.cos u ∂gaussianReal 0 1 = Real.exp (-1 / 2) < 1`. -/
theorem gaussSmoothGrad_cos_ne :
    gaussianSmoothGrad 1 (-Real.sin) (Real.pi / 2) ≠ -Real.sin (Real.pi / 2) := by
  have hstd_eq : ProbabilityTheory.stdGaussian ℝ = gaussianReal 0 1 := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_stdGaussian, charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
      zero_sub, Real.norm_eq_abs]
    norm_cast
    rw [sq_abs]
    ring
  have hcf := charFun_gaussianReal (μ := 0) (v := 1) 1
  rw [charFun_apply_real] at hcf
  have hre : (∫ u : ℝ, Complex.exp ((1 : ℝ) * u * Complex.I) ∂gaussianReal 0 1).re =
      ∫ u : ℝ, Real.cos u ∂gaussianReal 0 1 := by
    have hint : Integrable (fun u : ℝ ↦ Complex.exp ((1 : ℝ) * u * Complex.I))
        (gaussianReal 0 1) := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun u ↦ ?_)
      rw [show (1 : ℝ) * u * Complex.I = (u : ℂ) * Complex.I by simp,
        Complex.norm_exp_ofReal_mul_I]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos]
  have hcos_int : ∫ u : ℝ, Real.cos u ∂gaussianReal 0 1 = Real.exp (-1 / 2) := by
    rw [← hre, hcf]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, NNReal.coe_one, one_pow]
    rw [show (0 * Complex.I - 1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  have hgrad : gaussianSmoothGrad 1 (-Real.sin) (Real.pi / 2) = -Real.exp (-1 / 2) := by
    rw [gaussianSmoothGrad_def, hstd_eq]
    have hfun : (fun u : ℝ ↦ (-Real.sin) (Real.pi / 2 + (1 : ℝ) • u)) = fun u ↦ -Real.cos u := by
      ext u
      simp [Real.sin_add]
    rw [hfun, integral_neg, hcos_int]
  rw [hgrad, Real.sin_pi_div_two]
  have hexp_lt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end NonQuadraticWitness

end Witnesses

end PaperLib.Optimization

end

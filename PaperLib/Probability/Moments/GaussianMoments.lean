/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Standard Gaussian Moments and Stein Integration by Parts

Moment integrability, exact fourth norm moment, Nesterov–Spokoiny polynomial
norm-moment inequalities, multivariate Stein integration by parts for `L`-smooth functions,
and the unnormalized Lebesgue Gaussian density bridge for `stdGaussian`.

## Main declarations

* `ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner`: Bochner integrability of
  `u ↦ ‖u‖ ^ p` for every `p : ℕ` under `stdGaussian E`.
* `ProbabilityTheory.integral_norm_pow_four_stdGaussian_of_inner`: exact fourth norm moment
  `∫ u, ‖u‖ ^ 4 ∂(stdGaussian E) = d * (d + 2)` where `d = Module.finrank ℝ E`.
* `ProbabilityTheory.integral_norm_pow_four_stdGaussian_le`: Nesterov–Spokoiny fourth-moment
  upper bound `∫ u, ‖u‖ ^ 4 ∂(stdGaussian E) ≤ (d + 4) ^ 2`.
* `ProbabilityTheory.integral_norm_pow_three_stdGaussian_le`: Nesterov–Spokoiny third-moment
  upper bound `∫ u, ‖u‖ ^ 3 ∂(stdGaussian E) ≤ (d + 3) ^ ((3 : ℝ) / 2)`.
* `ProbabilityTheory.integral_norm_stdGaussian_le_of_inner`: first-moment upper bound
  `∫ u, ‖u‖ ∂(stdGaussian E) ≤ Real.sqrt d`.
* `ProbabilityTheory.integral_smul_stdGaussian_eq_zero`: vanishing scaled first moment
  `∫ u, c • u ∂(stdGaussian E) = 0`.
* `ProbabilityTheory.integral_inner_grad_stdGaussian_of_hasFDerivAt`,
  `ProbabilityTheory.integral_grad_stdGaussian_of_hasFDerivAt`:
  general directional and vector-valued multivariate Stein integration by parts for any Fréchet
  differentiable `f` with `stdGaussian E`-integrable `gradf` and `f u • u`.
* `ProbabilityTheory.integral_inner_grad_stdGaussian_eq`: directional Stein identity
  `∫ u, ⟪gradf u, v⟫ ∂(stdGaussian E) = ∫ u, f u * ⟪u, v⟫ ∂(stdGaussian E)` for `L`-smooth `f`.
* `ProbabilityTheory.integral_grad_stdGaussian_eq_integral_smul`: vector-valued Stein identity
  `∫ u, gradf u ∂(stdGaussian E) = ∫ u, f u • u ∂(stdGaussian E)` for `L`-smooth `f`.
* `ProbabilityTheory.integral_sub_div_smul_stdGaussian_eq`: finite-difference Gaussian smoothing
  identity `∫ u, ((f (x + μ • u) - f x) / μ) • u ∂(stdGaussian E) = ∫ u, gradf (x + μ • u) ...`.
* `ProbabilityTheory.integral_stdGaussian_eq_lebesgue_density`: Lebesgue density normalization
  bridge on `EuclideanSpace ℝ (Fin d)`.

## References

* Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, Michael M. Zavlanos, *Asynchronous
  Zeroth-Order Distributed Optimization with Residual Feedback*, arXiv:2109.13866 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Norm moments on finite-dimensional real inner product spaces -/

section NormMoments

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every non-negative integer power of the norm `u ↦ ‖u‖ ^ p` is Bochner integrable with
respect to `stdGaussian E`. -/
theorem integrable_norm_pow_stdGaussian_of_inner (p : ℕ) :
    Integrable (fun u : E ↦ ‖u‖ ^ p) (stdGaussian E) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · simpa [id_eq] using (IsGaussian.memLp_id (stdGaussian E) (p : ℝ≥0∞)
      (ENNReal.natCast_ne_top p)).integrable_norm_pow hp

/-- Expected fourth power of the norm of a standard Gaussian vector on any finite-dimensional
real inner product space `E` equals `d * (d + 2)` where `d = Module.finrank ℝ E`. -/
theorem integral_norm_pow_four_stdGaussian_of_inner :
    ∫ u : E, ‖u‖ ^ 4 ∂(stdGaussian E) =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) := by
  set e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] E :=
    (stdOrthonormalBasis ℝ E).repr.symm
  rw [← stdGaussian_map e, integral_map e.continuous.aemeasurable (by fun_prop)]
  simp_rw [e.norm_map]
  rw [ProbabilityTheory.integral_norm_pow_four_stdGaussian, Fintype.card_fin]
  ring

/-- Nesterov–Spokoiny fourth-moment upper bound:
`∫ u, ‖u‖ ^ 4 ∂(stdGaussian E) ≤ (Module.finrank ℝ E + 4) ^ 2`. -/
theorem integral_norm_pow_four_stdGaussian_le :
    ∫ u : E, ‖u‖ ^ 4 ∂(stdGaussian E) ≤ ((Module.finrank ℝ E : ℝ) + 4) ^ 2 := by
  rw [integral_norm_pow_four_stdGaussian_of_inner E]
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  calc d * (d + 2) ≤ d * (d + 2) + (6 * d + 16) := by linarith
    _ = (d + 4) ^ 2 := by ring

/-- Nesterov–Spokoiny third-moment upper bound:
`∫ u, ‖u‖ ^ 3 ∂(stdGaussian E) ≤ (Module.finrank ℝ E + 3) ^ ((3 : ℝ) / 2)`. -/
theorem integral_norm_pow_three_stdGaussian_le :
    ∫ u : E, ‖u‖ ^ 3 ∂(stdGaussian E) ≤ ((Module.finrank ℝ E : ℝ) + 3) ^ ((3 : ℝ) / 2) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) (stdGaussian E) :=
    integrable_norm_pow_stdGaussian_of_inner E 2
  have h4 : Integrable (fun u : E ↦ (‖u‖ ^ 2) ^ 2) (stdGaussian E) := by
    simpa only [← pow_mul] using integrable_norm_pow_stdGaussian_of_inner E 4
  have hf_mem : MemLp (fun u : E ↦ ‖u‖) (ENNReal.ofReal 2) (stdGaussian E) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).2 h2
  have hg_mem : MemLp (fun u : E ↦ ‖u‖ ^ 2) (ENNReal.ofReal 2) (stdGaussian E) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).2 h4
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hf_mem hg_mem
  have hpow3 : (fun u : E ↦ ‖u‖ ^ 3) = fun u : E ↦ ‖u‖ * ‖u‖ ^ 2 := funext fun u ↦ by ring
  have hpow2 : (fun u : E ↦ ‖u‖ ^ (2 : ℝ)) = fun u : E ↦ ‖u‖ ^ 2 :=
    funext fun u ↦ Real.rpow_two ‖u‖
  have hpow4 : (fun u : E ↦ (‖u‖ ^ 2) ^ (2 : ℝ)) = fun u : E ↦ ‖u‖ ^ 4 :=
    funext fun u ↦ by rw [Real.rpow_two]; ring
  rw [hpow3]
  refine hholder.trans ?_
  rw [hpow2, hpow4, TauCeti.Probability.integral_norm_sq_stdGaussian E,
    integral_norm_pow_four_stdGaussian_of_inner E]
  have hmul : d ^ (1 / (2 : ℝ)) * (d * (d + 2)) ^ (1 / (2 : ℝ)) =
      (d ^ 2 * (d + 2)) ^ (1 / (2 : ℝ)) := by
    rw [← Real.mul_rpow hd (by positivity)]
    congr 1
    ring
  have hpoly : d ^ 2 * (d + 2) ≤ (d + 3) ^ (3 : ℝ) := by
    have hpoly_nat : d ^ 2 * (d + 2) ≤ (d + 3) ^ 3 := by
      calc d ^ 2 * (d + 2) ≤ d ^ 2 * (d + 2) + (7 * d ^ 2 + 27 * d + 27) := by
            linarith [sq_nonneg d]
        _ = (d + 3) ^ 3 := by ring
    simpa [← Real.rpow_ofNat] using hpoly_nat
  rw [hmul]
  calc (d ^ 2 * (d + 2)) ^ (1 / (2 : ℝ))
      ≤ ((d + 3) ^ (3 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpoly (by positivity)
    _ = (d + 3) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num

/-- First-moment norm upper bound:
`∫ u, ‖u‖ ∂(stdGaussian E) ≤ Real.sqrt (Module.finrank ℝ E)`. -/
theorem integral_norm_stdGaussian_le_of_inner :
    ∫ u : E, ‖u‖ ∂(stdGaussian E) ≤ Real.sqrt (Module.finrank ℝ E) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h2 : Integrable (fun u : E ↦ ‖u‖ ^ 2) (stdGaussian E) :=
    integrable_norm_pow_stdGaussian_of_inner E 2
  have hf_mem : MemLp (fun u : E ↦ ‖u‖) (ENNReal.ofReal 2) (stdGaussian E) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).2 h2
  have hg_mem : MemLp (fun _ : E ↦ (1 : ℝ)) (ENNReal.ofReal 2) (stdGaussian E) :=
    memLp_const (1 : ℝ)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ zero_le_one)
    hf_mem hg_mem
  have hpow2 : (fun u : E ↦ ‖u‖ ^ (2 : ℝ)) = fun u : E ↦ ‖u‖ ^ 2 :=
    funext fun u ↦ Real.rpow_two ‖u‖
  calc ∫ u : E, ‖u‖ ∂(stdGaussian E)
      = ∫ u : E, ‖u‖ * (1 : ℝ) ∂(stdGaussian E) := by simp
    _ ≤ (∫ u : E, ‖u‖ ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ)) *
          (∫ _ : E, (1 : ℝ) ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ)) := hholder
    _ = d ^ (1 / (2 : ℝ)) * (1 : ℝ) ^ (1 / (2 : ℝ)) := by
        rw [hpow2, TauCeti.Probability.integral_norm_sq_stdGaussian E]
        simp [d]
    _ = Real.sqrt d := by
        rw [Real.one_rpow, mul_one, ← Real.sqrt_eq_rpow]

/-- Any scalar multiple of the identity has zero expectation under `stdGaussian E`. -/
theorem integral_smul_stdGaussian_eq_zero (c : ℝ) :
    ∫ u : E, c • u ∂(stdGaussian E) = 0 := by
  rw [integral_smul, integral_id_stdGaussian, smul_zero]

end NormMoments

/-! ### Multivariate Gaussian integration by parts (Stein's identity) -/

section SteinIdentity

private lemma norm_grad_le_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (u : E) :
    ‖gradf u‖ ≤ L * ‖u‖ + ‖gradf 0‖ := by
  calc ‖gradf u‖
      = ‖(gradf u - gradf 0) + gradf 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradf u - gradf 0‖ + ‖gradf 0‖ := norm_add_le _ _
    _ ≤ L * ‖u - 0‖ + ‖gradf 0‖ := by gcongr; exact hf.lipschitz u 0
    _ = L * ‖u‖ + ‖gradf 0‖ := by rw [sub_zero]

private lemma abs_apply_le_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (u : E) :
    |f u| ≤ L / 2 * ‖u‖ ^ 2 + ‖gradf 0‖ * ‖u‖ + |f 0| := by
  have hsand := hf.abs_sub_sub_inner_le 0 u
  rw [sub_zero] at hsand
  have htri1 := abs_add_le (f u - f 0 - ⟪gradf 0, u⟫) (f 0 + ⟪gradf 0, u⟫)
  have htri2 := abs_add_le (f 0) ⟪gradf 0, u⟫
  have hcs := abs_real_inner_le_norm (gradf 0) u
  rw [show (f u - f 0 - ⟪gradf 0, u⟫) + (f 0 + ⟪gradf 0, u⟫) = f u by ring] at htri1
  linarith

private lemma integrable_grad_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {gradf : E → E} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f gradf) :
    Integrable gradf (stdGaussian E) := by
  have hbound : Integrable (fun u : E ↦ L * ‖u‖ + ‖gradf 0‖) (stdGaussian E) :=
    ((by simpa using integrable_norm_pow_stdGaussian_of_inner E 1 :
      Integrable (fun u : E ↦ ‖u‖) (stdGaussian E)).const_mul L).add (integrable_const _)
  exact hbound.mono' hf.continuous_grad.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ norm_grad_le_of_hasLipschitzGrad hf u)

private lemma integrable_poly_norm_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a b c : ℝ) :
    Integrable (fun u : E ↦ a * ‖u‖ ^ 3 + b * ‖u‖ ^ 2 + c * ‖u‖) (stdGaussian E) := by
  have h1 : Integrable (fun u : E ↦ ‖u‖) (stdGaussian E) := by
    simpa using integrable_norm_pow_stdGaussian_of_inner E 1
  have h2 := integrable_norm_pow_stdGaussian_of_inner E 2
  have h3 := integrable_norm_pow_stdGaussian_of_inner E 3
  exact ((h3.const_mul a).add (h2.const_mul b)).add (h1.const_mul c)

private lemma integrable_smul_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {gradf : E → E} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f gradf) :
    Integrable (fun u : E ↦ f u • u) (stdGaussian E) := by
  have hmeas : AEStronglyMeasurable (fun u : E ↦ f u • u) (stdGaussian E) :=
    (hf.continuous.smul continuous_id).aestronglyMeasurable
  refine (integrable_poly_norm_stdGaussian E (L / 2) ‖gradf 0‖ |f 0|).mono' hmeas
    (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |f u| * ‖u‖
      ≤ (L / 2 * ‖u‖ ^ 2 + ‖gradf 0‖ * ‖u‖ + |f 0|) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_apply_le_of_hasLipschitzGrad hf u) (norm_nonneg u)
    _ = L / 2 * ‖u‖ ^ 3 + ‖gradf 0‖ * ‖u‖ ^ 2 + |f 0| * ‖u‖ := by ring

private lemma integral_inner_grad_line_gaussianReal_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {gradf : E → E}
    (hf : ∀ u : E, HasFDerivAt f (innerSL ℝ (gradf u)) u) (y₀ w : E)
    (h_df_int : Integrable (fun t : ℝ ↦ ⟪gradf (y₀ + t • w), w⟫) (gaussianReal 0 1))
    (h_xf_int : Integrable (fun t : ℝ ↦ t * f (y₀ + t • w)) (gaussianReal 0 1)) :
    ∫ t : ℝ, ⟪gradf (y₀ + t • w), w⟫ ∂(gaussianReal 0 1) =
      ∫ t : ℝ, t * f (y₀ + t • w) ∂(gaussianReal 0 1) := by
  let φ : ℝ → ℝ := fun t ↦ f (y₀ + t • w)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ⟪gradf (y₀ + t • w), w⟫ t := fun t ↦ by
    have h_aff : HasDerivAt (fun s : ℝ ↦ y₀ + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add y₀
    exact (hf (y₀ + t • w)).comp_hasDerivAt t h_aff
  have hdiff : Differentiable ℝ φ := fun t ↦ (hderiv t).differentiableAt
  have hderiv_eq : deriv φ = fun t : ℝ ↦ ⟪gradf (y₀ + t • w), w⟫ :=
    funext fun t ↦ (hderiv t).deriv
  have h_df_int' : Integrable (deriv φ) (gaussianReal 0 1) := by
    rw [hderiv_eq]
    exact h_df_int
  have hres := (TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hdiff h_xf_int
    h_df_int').symm
  simpa only [φ, hderiv_eq] using hres

private lemma integral_inner_grad_basis_stdGaussian_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {gradf : E → E}
    (hf : ∀ u : E, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hgrad_int : Integrable gradf (stdGaussian E))
    (hsmul_int : Integrable (fun u : E ↦ f u • u) (stdGaussian E))
    (r : Fin (Module.finrank ℝ E)) :
    ∫ u : E, ⟪gradf u, stdOrthonormalBasis ℝ E r⟫ ∂(stdGaussian E) =
      ∫ u : E, f u * ⟪u, stdOrthonormalBasis ℝ E r⟫ ∂(stdGaussian E) := by
  obtain ⟨m, hdim⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos r).ne'
  set eIdx : Fin (Module.finrank ℝ E) ≃ Fin (m + 1) := finCongr hdim
  set b' : OrthonormalBasis (Fin (m + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex eIdx
  set r' : Fin (m + 1) := eIdx r
  have hb' : b' r' = stdOrthonormalBasis ℝ E r := by
    simp [b', r', OrthonormalBasis.reindex_apply]
  rw [← hb']
  let Φ : (Fin (m + 1) → ℝ) → E := fun x ↦ ∑ i : Fin (m + 1), x i • b' i
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_mp : MeasurePreserving Φ
      (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) (stdGaussian E) :=
    ⟨hΦ_cont.measurable, (stdGaussian_eq_map_pi_orthonormalBasis b').symm⟩
  let eSplit : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) r').symm
  have heSplit_mp : MeasurePreserving eSplit
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) r').symm
  have hComp_mp : MeasurePreserving (Φ ∘ eSplit)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
      (stdGaussian E) :=
    hΦ_mp.comp heSplit_mp
  let ψ : (Fin m → ℝ) → E := fun y ↦ ∑ j : Fin m, y j • b' (r'.succAbove j)
  have hΦ_split (t : ℝ) (y : Fin m → ℝ) : Φ (eSplit (t, y)) = ψ y + t • b' r' := by
    dsimp only [Φ, ψ]
    rw [Fin.sum_univ_succAbove _ r']
    simp [eSplit, add_comm]
  have h_inner_split (t : ℝ) (y : Fin m → ℝ) : ⟪Φ (eSplit (t, y)), b' r'⟫ = t := by
    rw [hΦ_split, inner_add_left, real_inner_smul_left, b'.inner_eq_one, mul_one]
    have hψ : ⟪ψ y, b' r'⟫ = 0 := by
      dsimp only [ψ]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_left, b'.inner_eq_zero (Fin.succAbove_ne r' j), mul_zero]
    rw [hψ, zero_add]
  have hL_int_std : Integrable (fun u : E ↦ ⟪gradf u, b' r'⟫) (stdGaussian E) :=
    hgrad_int.inner_const (b' r')
  have hR_int_std : Integrable (fun u : E ↦ f u * ⟪u, b' r'⟫) (stdGaussian E) := by
    have heq : (fun u : E ↦ f u * ⟪u, b' r'⟫) = fun u : E ↦ ⟪f u • u, b' r'⟫ := by
      ext u
      rw [real_inner_smul_left]
    rw [heq]
    exact hsmul_int.inner_const (b' r')
  have hL_aesm : AEStronglyMeasurable (fun u : E ↦ ⟪gradf u, b' r'⟫) (stdGaussian E) :=
    hL_int_std.aestronglyMeasurable
  have hR_aesm : AEStronglyMeasurable (fun u : E ↦ f u * ⟪u, b' r'⟫) (stdGaussian E) :=
    hR_int_std.aestronglyMeasurable
  have hL_int_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ ⟪gradf (Φ (eSplit p)), b' r'⟫)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) := by
    rw [← hComp_mp.map_eq] at hL_aesm hL_int_std
    change Integrable ((fun u : E ↦ ⟪gradf u, b' r'⟫) ∘ (Φ ∘ eSplit)) _
    exact (integrable_map_measure hL_aesm hComp_mp.aemeasurable).1 hL_int_std
  have hR_int_prod : Integrable
      (fun p : ℝ × (Fin m → ℝ) ↦ f (Φ (eSplit p)) * ⟪Φ (eSplit p), b' r'⟫)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) := by
    rw [← hComp_mp.map_eq] at hR_aesm hR_int_std
    change Integrable ((fun u : E ↦ f u * ⟪u, b' r'⟫) ∘ (Φ ∘ eSplit)) _
    exact (integrable_map_measure hR_aesm hComp_mp.aemeasurable).1 hR_int_std
  have hL_ae := hL_int_prod.prod_left_ae
  have hR_ae := hR_int_prod.prod_left_ae
  have hL_eq : ∫ u : E, ⟪gradf u, b' r'⟫ ∂(stdGaussian E) =
      ∫ y : Fin m → ℝ, (∫ t : ℝ, ⟪gradf (ψ y + t • b' r'), b' r'⟫ ∂(gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    rw [← hΦ_mp.map_eq, integral_map hΦ_mp.aemeasurable (hΦ_mp.map_eq.symm ▸ hL_aesm),
      ← heSplit_mp.integral_comp' (fun x ↦ ⟪gradf (Φ x), b' r'⟫),
      integral_prod_symm _ hL_int_prod]
    simp_rw [hΦ_split]
  have hR_eq : ∫ u : E, f u * ⟪u, b' r'⟫ ∂(stdGaussian E) =
      ∫ y : Fin m → ℝ, (∫ t : ℝ, t * f (ψ y + t • b' r') ∂(gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    rw [← hΦ_mp.map_eq, integral_map hΦ_mp.aemeasurable (hΦ_mp.map_eq.symm ▸ hR_aesm),
      ← heSplit_mp.integral_comp' (fun x ↦ f (Φ x) * ⟪Φ x, b' r'⟫),
      integral_prod_symm _ hR_int_prod]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [h_inner_split, hΦ_split, mul_comm]
  rw [hL_eq, hR_eq]
  refine integral_congr_ae ?_
  filter_upwards [hL_ae, hR_ae] with y hyL hyR
  have hyL' : Integrable (fun t : ℝ ↦ ⟪gradf (ψ y + t • b' r'), b' r'⟫) (gaussianReal 0 1) := by
    simpa only [hΦ_split] using hyL
  have hyR' : Integrable (fun t : ℝ ↦ t * f (ψ y + t • b' r')) (gaussianReal 0 1) := by
    refine hyR.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [h_inner_split, hΦ_split, mul_comm]
  exact integral_inner_grad_line_gaussianReal_of_hasFDerivAt hf (ψ y) (b' r') hyL' hyR'

section PublicStein

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- General directional multivariate Gaussian integration by parts (Stein's identity): for any
Fréchet differentiable function `f : E → ℝ` with gradient `gradf : E → E` such that both `gradf`
and `u ↦ f u • u` are `stdGaussian E`-integrable, and any direction `v : E`,
`∫ u, ⟪gradf u, v⟫ ∂(stdGaussian E) = ∫ u, f u * ⟪u, v⟫ ∂(stdGaussian E)`. -/
theorem integral_inner_grad_stdGaussian_of_hasFDerivAt {f : E → ℝ} {gradf : E → E}
    (hf : ∀ u : E, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hgrad_int : Integrable gradf (stdGaussian E))
    (hsmul_int : Integrable (fun u : E ↦ f u • u) (stdGaussian E)) (v : E) :
    ∫ u : E, ⟪gradf u, v⟫ ∂(stdGaussian E) = ∫ u : E, f u * ⟪u, v⟫ ∂(stdGaussian E) := by
  set b := stdOrthonormalBasis ℝ E
  have hmul_int : ∀ r, Integrable (fun u : E ↦ f u * ⟪u, b r⟫) (stdGaussian E) := fun r ↦ by
    have heq : (fun u : E ↦ f u * ⟪u, b r⟫) = fun u : E ↦ ⟪f u • u, b r⟫ := by
      ext u
      rw [real_inner_smul_left]
    rw [heq]
    exact hsmul_int.inner_const (b r)
  have hL_sum : ∫ u : E, ⟪gradf u, v⟫ ∂(stdGaussian E) =
      ∑ r, ⟪b r, v⟫ * ∫ u : E, ⟪gradf u, b r⟫ ∂(stdGaussian E) := by
    have hpt (u : E) : ⟪gradf u, v⟫ = ∑ r, ⟪b r, v⟫ * ⟪gradf u, b r⟫ := by
      nth_rw 1 [← b.sum_repr' v]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_right]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun r _ ↦ (hgrad_int.inner_const (b r)).const_mul ⟪b r, v⟫]
    simp_rw [integral_const_mul]
  have hR_sum : ∫ u : E, f u * ⟪u, v⟫ ∂(stdGaussian E) =
      ∑ r, ⟪b r, v⟫ * ∫ u : E, f u * ⟪u, b r⟫ ∂(stdGaussian E) := by
    have hpt (u : E) : f u * ⟪u, v⟫ = ∑ r, ⟪b r, v⟫ * (f u * ⟪u, b r⟫) := by
      nth_rw 1 [← b.sum_repr' v]
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun r _ ↦ (hmul_int r).const_mul ⟪b r, v⟫]
    simp_rw [integral_const_mul]
  rw [hL_sum, hR_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_inner_grad_basis_stdGaussian_of_hasFDerivAt hf hgrad_int hsmul_int r]

/-- General vector-valued multivariate Gaussian integration by parts (Stein's identity): for any
Fréchet differentiable function `f : E → ℝ` with gradient `gradf : E → E` such that both `gradf`
and `u ↦ f u • u` are `stdGaussian E`-integrable,
`∫ u, gradf u ∂(stdGaussian E) = ∫ u, f u • u ∂(stdGaussian E)`. -/
theorem integral_grad_stdGaussian_of_hasFDerivAt {f : E → ℝ} {gradf : E → E}
    (hf : ∀ u : E, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hgrad_int : Integrable gradf (stdGaussian E))
    (hsmul_int : Integrable (fun u : E ↦ f u • u) (stdGaussian E)) :
    ∫ u : E, gradf u ∂(stdGaussian E) = ∫ u : E, f u • u ∂(stdGaussian E) := by
  have hzero : ∫ u : E, (gradf u - f u • u) ∂(stdGaussian E) = 0 := by
    refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ
      (fun u : E ↦ gradf u - f u • u) (hgrad_int.sub hsmul_int) fun v ↦ ?_
    have hpt (u : E) : ⟪v, gradf u - f u • u⟫ = ⟪gradf u, v⟫ - f u * ⟪u, v⟫ := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm v (gradf u), real_inner_comm v u]
    have hmul_int : Integrable (fun u : E ↦ f u * ⟪u, v⟫) (stdGaussian E) := by
      have heq : (fun u : E ↦ f u * ⟪u, v⟫) = fun u : E ↦ ⟪f u • u, v⟫ := by
        ext u
        rw [real_inner_smul_left]
      rw [heq]
      exact hsmul_int.inner_const v
    simp_rw [hpt]
    rw [integral_sub (hgrad_int.inner_const v) hmul_int,
      integral_inner_grad_stdGaussian_of_hasFDerivAt E hf hgrad_int hsmul_int v, sub_self]
  rwa [integral_sub hgrad_int hsmul_int, sub_eq_zero] at hzero

/-- Directional multivariate Gaussian integration by parts (Stein's identity): for any
`L`-smooth function `f` with gradient `gradf` and any direction `v : E`,
`∫ u, ⟪gradf u, v⟫ ∂(stdGaussian E) = ∫ u, f u * ⟪u, v⟫ ∂(stdGaussian E)`. -/
theorem integral_inner_grad_stdGaussian_eq {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (v : E) :
    ∫ u : E, ⟪gradf u, v⟫ ∂(stdGaussian E) = ∫ u : E, f u * ⟪u, v⟫ ∂(stdGaussian E) :=
  integral_inner_grad_stdGaussian_of_hasFDerivAt E hf.hasFDerivAt
    (integrable_grad_stdGaussian hf) (integrable_smul_stdGaussian hf) v

/-- Vector-valued multivariate Gaussian integration by parts (Stein's identity): for any
`L`-smooth function `f` with gradient `gradf`,
`∫ u, gradf u ∂(stdGaussian E) = ∫ u, f u • u ∂(stdGaussian E)`. -/
theorem integral_grad_stdGaussian_eq_integral_smul {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradf) :
    ∫ u : E, gradf u ∂(stdGaussian E) = ∫ u : E, f u • u ∂(stdGaussian E) :=
  integral_grad_stdGaussian_of_hasFDerivAt E hf.hasFDerivAt
    (integrable_grad_stdGaussian hf) (integrable_smul_stdGaussian hf)

/-- Finite-difference Gaussian smoothing identity: for any `L`-smooth function `f` with gradient
`gradf`, nonzero smoothing parameter `μ ≠ 0`, and base point `x : E`:
`∫ u, ((f (x + μ • u) - f x) / μ) • u ∂(stdGaussian E) =`
`  ∫ u, gradf (x + μ • u) ∂(stdGaussian E)`. -/
theorem integral_sub_div_smul_stdGaussian_eq {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {μ : ℝ} (hμ : μ ≠ 0) (x : E) :
    ∫ u : E, ((f (x + μ • u) - f x) / μ) • u ∂(stdGaussian E) =
      ∫ u : E, gradf (x + μ • u) ∂(stdGaussian E) := by
  let φ : E → ℝ := fun u ↦ (f (x + μ • u) - f x) / μ
  let gradφ : E → E := fun u ↦ gradf (x + μ • u)
  have hφ : TauCeti.HasLipschitzGrad (|μ| * L) φ gradφ := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨mul_nonneg (abs_nonneg μ) hf.nonneg, fun u ↦ ?_, fun u v ↦ ?_⟩
    · let T : E →L[ℝ] E := μ • ContinuousLinearMap.id ℝ E
      have h_aff : HasFDerivAt (fun w : E ↦ x + μ • w) T u := by
        simpa [T] using T.hasFDerivAt.const_add x
      have h_comp : HasFDerivAt (fun w : E ↦ μ⁻¹ • (f (x + μ • w) - f x))
          (μ⁻¹ • ((innerSL ℝ (gradf (x + μ • u))).comp T)) u :=
        (((hf.hasFDerivAt (x + μ • u)).comp u h_aff).sub_const (f x)).const_smul μ⁻¹
      have h_eq : (fun w : E ↦ μ⁻¹ • (f (x + μ • w) - f x)) = φ := by
        ext w
        simp only [φ, smul_eq_mul, div_eq_inv_mul]
      rw [h_eq] at h_comp
      refine h_comp.congr_fderiv ?_
      ext w
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
        T, ContinuousLinearMap.id_apply, real_inner_smul_right, gradφ]
      rw [← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
    · calc ‖gradφ u - gradφ v‖
          ≤ L * ‖(x + μ • u) - (x + μ • v)‖ := hf.lipschitz _ _
        _ = L * ‖μ • (u - v)‖ := by rw [add_sub_add_left_eq_sub, ← smul_sub]
        _ = |μ| * L * ‖u - v‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            ring
  exact (integral_grad_stdGaussian_eq_integral_smul E hφ).symm

end PublicStein

end SteinIdentity

/-! ### Lebesgue Gaussian density bridge -/

section LebesgueDensity

/-- Lebesgue density bridge on `EuclideanSpace ℝ (Fin d)`: any `stdGaussian`-integrable
function `g` taking values in a real normed vector space `G` satisfies
`∫ u, g u ∂(stdGaussian _) = (∫ u, exp (-‖u‖ ^ 2 / 2))⁻¹ • ∫ u, exp (-‖u‖ ^ 2 / 2) • g u`. -/
theorem integral_stdGaussian_eq_lebesgue_density {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin d) → G}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ u, g u ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))⁻¹ •
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) • g u := by
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ c * Real.exp (-‖u‖ ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  have hρ : AEMeasurable ρ volume := (by fun_prop : Continuous ρ).aemeasurable
  have hnn : 0 ≤ᵐ[volume] ρ := ae_of_all _ fun _ ↦ by positivity
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (ρ u)) := by
    simpa [c, ρ] using TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)
  have hg_ρ : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ρ u • g u) volume :=
    (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hρ hnn).1 (hstd ▸ hg)
  have hg_exp : Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2 / 2) • g u) volume := by
    have h_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2 / 2) • g u) =
        fun u ↦ c⁻¹ • (ρ u • g u) := by
      ext u
      simp only [ρ, smul_smul, inv_mul_cancel_left₀ hc_pos.ne']
    rw [h_eq]
    exact hg_ρ.smul c⁻¹
  have h1 : (1 : ℝ) = c * ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) := by
    calc (1 : ℝ)
        = ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          simp
      _ = ∫ u : EuclideanSpace ℝ (Fin d), ρ u • (1 : ℝ) ∂volume := by
          rw [hstd, TauCeti.MeasureTheory.integral_withDensity_ofReal hρ hnn]
      _ = c * ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) := by
          simp [ρ, integral_const_mul]
  have h_inv : (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))⁻¹ = c := by
    have h_eq : ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) = c⁻¹ := by
      calc ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2)
          = c⁻¹ * (c * ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ = c⁻¹ * 1 := by rw [← h1]
        _ = c⁻¹ := mul_one _
    rw [h_eq, inv_inv]
  calc ∫ u, g u ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
      = ∫ u : EuclideanSpace ℝ (Fin d), ρ u • g u ∂volume := by
        rw [hstd, TauCeti.MeasureTheory.integral_withDensity_ofReal hρ hnn]
    _ = ∫ u : EuclideanSpace ℝ (Fin d), c • (Real.exp (-‖u‖ ^ 2 / 2) • g u) ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        simp [ρ, smul_smul]
    _ = c • ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) • g u ∂volume :=
        hg_exp.integral_smul c
    _ = (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))⁻¹ •
          ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) • g u := by
        rw [h_inv]

end LebesgueDensity

end ProbabilityTheory

end

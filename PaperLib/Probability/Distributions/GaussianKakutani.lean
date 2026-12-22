/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Measure Equivalence and the Gaussian Kakutani Product Dichotomy

This module develops mutual absolute continuity (`MeasureTheory.MeasureEquiv`), exact univariate
centered Gaussian likelihood-ratio and Hellinger-affinity formulas, and Kakutani's product
dichotomy for infinite product Gaussian measures on `ℕ → ℝ` under standard Lean axioms.

## Main declarations

* `MeasureTheory.MeasureEquiv`, `MeasureTheory.measureEquiv_def`, `MeasureTheory.measureEquiv_iff`,
  `MeasureTheory.MeasureEquiv.refl`, `MeasureTheory.MeasureEquiv.symm`,
  `MeasureTheory.MeasureEquiv.trans`, `MeasureTheory.MeasureEquiv.not_mutuallySingular`,
  `MeasureTheory.MeasureEquiv.map`,
  `MeasureTheory.measureEquiv_map_iff_of_measurableEmbedding`.
* `ProbabilityTheory.gaussianLikelihoodRatio`,
  `ProbabilityTheory.gaussianReal_zero_eq_withDensity_gaussianReal_one`,
  `ProbabilityTheory.hellingerAffinity_gaussianReal_zero_one`,
  `ProbabilityTheory.hellingerAffinity_gaussianReal_zero_one_le_exp`,
  `ProbabilityTheory.integral_sq_gaussianLikelihoodRatio`.
* `ProbabilityTheory.pi_gaussianReal_measureEquiv`,
  `ProbabilityTheory.integrable_finset_prod_infinitePi`,
  `ProbabilityTheory.integral_finset_prod_infinitePi`,
  `ProbabilityTheory.infinitePi_gaussianReal_mutuallySingular_of_not_summable`,
  `ProbabilityTheory.infinitePi_gaussianReal_measureEquiv_of_summable`,
  `ProbabilityTheory.infinitePi_gaussianReal_measureEquiv_iff_summable`.

## References

* Alessia Caponera, Vinicius Ferreira, Emilio Porcu, *Functional Gaussian Fields on Hyperspheres
  with their Equivalent Gaussian Measures*, arXiv:2511.23008 (2025) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Finset InformationTheory MeasureTheory InnerProductSpace ContinuousLinearMap Real
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace MeasureTheory

section MeasureEquiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Two measures `μ` and `ν` on the same measurable space are **equivalent** (`MeasureEquiv μ ν`)
when they are mutually absolutely continuous (`μ ≪ ν ∧ ν ≪ μ`). -/
@[expose] def MeasureEquiv (μ ν : Measure α) : Prop :=
  μ ≪ ν ∧ ν ≪ μ

/-- Definitional unfolding of `MeasureTheory.MeasureEquiv`. -/
theorem measureEquiv_def (μ ν : Measure α) : MeasureEquiv μ ν ↔ μ ≪ ν ∧ ν ≪ μ := Iff.rfl

@[simp, grind =]
theorem measureEquiv_iff {μ ν : Measure α} : MeasureEquiv μ ν ↔ μ ≪ ν ∧ ν ≪ μ := Iff.rfl

/-- Reflexivity of `MeasureEquiv`. -/
theorem MeasureEquiv.refl (μ : Measure α) : MeasureEquiv μ μ :=
  ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

/-- Symmetry of `MeasureEquiv`. -/
theorem MeasureEquiv.symm {μ ν : Measure α} (h : MeasureEquiv μ ν) : MeasureEquiv ν μ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `MeasureEquiv`. -/
theorem MeasureEquiv.trans {μ ν ρ : Measure α} (h₁ : MeasureEquiv μ ν) (h₂ : MeasureEquiv ν ρ) :
    MeasureEquiv μ ρ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Nonzero equivalent measures cannot be mutually singular. -/
theorem MeasureEquiv.not_mutuallySingular {μ ν : Measure α} (hμ : μ ≠ 0)
    (heq : MeasureEquiv μ ν) : ¬ μ ⟂ₘ ν := by
  intro hsing
  rcases hsing with ⟨s, hs, hμs, hνs⟩
  have hμsc : μ sᶜ = 0 := heq.1 hνs
  have huniv : μ Set.univ = 0 := by
    rw [← Set.union_compl_self s]
    exact le_antisymm ((measure_union_le s sᶜ).trans (by simp [hμs, hμsc])) zero_le
  exact hμ (Measure.measure_univ_eq_zero.mp huniv)

/-- Pushforward along any measurable map preserves `MeasureEquiv`. -/
theorem MeasureEquiv.map {μ ν : Measure α} (heq : MeasureEquiv μ ν) {f : α → β}
    (hf : Measurable f) : MeasureEquiv (μ.map f) (ν.map f) :=
  ⟨heq.1.map hf, heq.2.map hf⟩

/-- Pushforward along a `MeasurableEmbedding` reflects and preserves `MeasureEquiv`. -/
theorem measureEquiv_map_iff_of_measurableEmbedding {μ ν : Measure α} {f : α → β}
    (hf : MeasurableEmbedding f) : MeasureEquiv (μ.map f) (ν.map f) ↔ MeasureEquiv μ ν := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ h.map hf.measurable⟩
  · intro s hνs
    have h1 : μ.map f (f '' s) = 0 := h.1 (by rwa [hf.map_apply, hf.injective.preimage_image])
    rwa [hf.map_apply, hf.injective.preimage_image] at h1
  · intro s hμs
    have h2 : ν.map f (f '' s) = 0 := h.2 (by rwa [hf.map_apply, hf.injective.preimage_image])
    rwa [hf.map_apply, hf.injective.preimage_image] at h2

end MeasureEquiv

end MeasureTheory

namespace ProbabilityTheory

/-! ### Univariate centered Gaussian likelihood ratios and Hellinger affinity -/

section UnivariateLikelihood

/-- Radon–Nikodym density `(√lam)⁻¹ * exp (-(1 / 2) * (lam⁻¹ - 1) * x ^ 2)` of
`gaussianReal 0 (NNReal.mk lam _)` with respect to `gaussianReal 0 1` (`0 < lam`). -/
@[expose] def gaussianLikelihoodRatio (lam x : ℝ) : ℝ :=
  (√lam)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2)

/-- Definitional unfolding of `gaussianLikelihoodRatio`. -/
theorem gaussianLikelihoodRatio_def (lam x : ℝ) :
    gaussianLikelihoodRatio lam x =
      (√lam)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2) := rfl

/-- For `0 < lam`, `gaussianLikelihoodRatio lam x` is strictly positive for all `x : ℝ`. -/
theorem gaussianLikelihoodRatio_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 < gaussianLikelihoodRatio lam x := by
  rw [gaussianLikelihoodRatio_def]; have : 0 < √lam := Real.sqrt_pos.mpr hlam; positivity

/-- Measurability of `gaussianLikelihoodRatio lam`. -/
theorem measurable_gaussianLikelihoodRatio (lam : ℝ) :
    Measurable (gaussianLikelihoodRatio lam) := by
  unfold gaussianLikelihoodRatio; fun_prop

/-- Product identity `gaussianPDFReal 0 1 x * gaussianLikelihoodRatio lam x =
gaussianPDFReal 0 (NNReal.mk lam hlam.le) x` for `0 < lam`. -/
theorem gaussianPDFReal_one_mul_likelihoodRatio {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    gaussianPDFReal 0 1 x * gaussianLikelihoodRatio lam x =
      gaussianPDFReal 0 (NNReal.mk lam hlam.le) x := by
  rw [gaussianPDFReal_def 0 1, gaussianPDFReal_def 0 (NNReal.mk lam hlam.le),
    gaussianLikelihoodRatio_def]
  simp only [NNReal.coe_one, NNReal.coe_mk, mul_one, sub_zero]
  have hpi : 0 < 2 * π := by positivity
  rw [Real.sqrt_mul hpi.le lam, mul_inv]
  have hexp :
      Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2) =
        Real.exp (-x ^ 2 / (2 * lam)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring
  calc (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) *
          ((√lam)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2))
      = ((√(2 * π))⁻¹ * (√lam)⁻¹) *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2)) := by ring
    _ = ((√(2 * π))⁻¹ * (√lam)⁻¹) * Real.exp (-x ^ 2 / (2 * lam)) := by rw [hexp]

/-- `gaussianReal 0 (NNReal.mk lam hlam.le)` equals `(gaussianReal 0 1).withDensity` weighted by
`ENNReal.ofReal (gaussianLikelihoodRatio lam x)`. -/
theorem gaussianReal_zero_eq_withDensity_gaussianReal_one {lam : ℝ} (hlam : 0 < lam) :
    gaussianReal 0 (NNReal.mk lam hlam.le) =
      (gaussianReal 0 1).withDensity
        fun x ↦ ENNReal.ofReal (gaussianLikelihoodRatio lam x) := by
  have hne : NNReal.mk lam hlam.le ≠ 0 := fun h ↦ by
    have : lam = 0 := congrArg NNReal.toReal h; linarith
  rw [gaussianReal_of_var_ne_zero 0 hne, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1)
      (measurable_gaussianLikelihoodRatio lam).ennreal_ofReal]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Pi.mul_apply, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
    gaussianPDFReal_one_mul_likelihoodRatio hlam x]

/-- Any two centered nondegenerate univariate Gaussians are equivalent (`MeasureEquiv`). -/
theorem gaussianReal_zero_measureEquiv {lam : ℝ} (hlam : 0 < lam) :
    MeasureEquiv (gaussianReal 0 (NNReal.mk lam hlam.le)) (gaussianReal 0 1) := by
  rw [gaussianReal_zero_eq_withDensity_gaussianReal_one hlam]
  exact ⟨withDensity_absolutelyContinuous _ _,
    absolutelyContinuous_withDensity_ofReal
      (measurable_gaussianLikelihoodRatio lam).aemeasurable
      (.of_forall (gaussianLikelihoodRatio_pos hlam))⟩

/-- Integral of `√(gaussianLikelihoodRatio lam x)` under `gaussianReal 0 1`:
`∫ x, √(gaussianLikelihoodRatio lam x) ∂(gaussianReal 0 1) = √(2 * √lam) / √(1 + lam)`. -/
theorem integral_sqrt_gaussianLikelihoodRatio {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, √(gaussianLikelihoodRatio lam x) ∂(gaussianReal 0 1) =
      √(2 * √lam) / √(1 + lam) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let b : ℝ := (1 + lam⁻¹) / 4
  have hb : 0 < b := by dsimp [b]; positivity
  have hpt (x : ℝ) :
      gaussianPDFReal 0 1 x • √(gaussianLikelihoodRatio lam x) =
        ((√(2 * π))⁻¹ * (√(√lam))⁻¹) * Real.exp (-b * x ^ 2) := by
    rw [gaussianPDFReal_def, gaussianLikelihoodRatio_def, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_mul (inv_nonneg.mpr (Real.sqrt_nonneg lam)), Real.sqrt_inv, ← Real.exp_half]
    calc (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) *
            ((√(√lam))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2 / 2))
        = ((√(2 * π))⁻¹ * (√(√lam))⁻¹) *
            (Real.exp (-x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2 / 2)) := by ring
      _ = ((√(2 * π))⁻¹ * (√(√lam))⁻¹) * Real.exp (-b * x ^ 2) := by
            rw [← Real.exp_add]; congr 2; dsimp [b]; ring
  simp_rw [hpt]; rw [integral_const_mul, integral_gaussian b]
  have hpi : 0 < π := Real.pi_pos
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsqrt_lam : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hquot : √(π / b) = 2 * √π * √lam / √(1 + lam) := by
    have hb_eq : π / b = 4 * π * lam / (1 + lam) := by
      dsimp [b]; field_simp [hlam.ne', (show (1 : ℝ) + lam ≠ 0 by linarith)]; ring
    have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq h2]
    rw [hb_eq, Real.sqrt_div (by positivity), show 4 * π * lam = 4 * (π * lam) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, Real.sqrt_mul hpi.le, mul_assoc]
  rw [hquot, Real.sqrt_mul h2, mul_inv]
  have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hslam_ne : √(√lam) ≠ 0 := (Real.sqrt_pos.mpr hsqrt_lam).ne'
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Real.sqrt_mul h2]
  have hcancel : √lam = √(√lam) * √(√lam) := (Real.mul_self_sqrt hsqrt_lam.le).symm
  have h2id : (√2)⁻¹ * 2 = √2 := by
    rw [show (√2)⁻¹ * 2 = (√2)⁻¹ * (√2 * √2) by congr 1; exact (Real.mul_self_sqrt h2).symm,
      ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
  calc ((√2)⁻¹ * (√π)⁻¹) * (√(√lam))⁻¹ * (2 * √π * √lam / √(1 + lam))
      = (((√2)⁻¹ * 2) * ((√π)⁻¹ * √π) * ((√(√lam))⁻¹ * √lam)) / √(1 + lam) := by ring
    _ = (√2 * √(√lam)) / √(1 + lam) := by
          rw [h2id, inv_mul_cancel₀ hpi_ne, mul_one]; nth_rw 2 [hcancel]
          rw [← mul_assoc (√√lam)⁻¹, inv_mul_cancel₀ hslam_ne, one_mul]

/-- Exact closed-form Hellinger affinity between `gaussianReal 0 (NNReal.mk lam hlam.le)` and
`gaussianReal 0 1` (`0 < lam`): `hellingerAffinity (gaussianReal 0 (NNReal.mk lam hlam.le))
(gaussianReal 0 1) = √(2 * √lam) / √(1 + lam)`. -/
theorem hellingerAffinity_gaussianReal_zero_one {lam : ℝ} (hlam : 0 < lam) :
    hellingerAffinity (gaussianReal 0 (NNReal.mk lam hlam.le)) (gaussianReal 0 1) =
      √(2 * √lam) / √(1 + lam) := by
  let γ₀ : Measure ℝ := gaussianReal 0 1
  let γ₁ : Measure ℝ := gaussianReal 0 (NNReal.mk lam hlam.le)
  have hγ₁ : γ₁ = γ₀.withDensity (fun x ↦ ENNReal.ofReal (gaussianLikelihoodRatio lam x)) :=
    gaussianReal_zero_eq_withDensity_gaussianReal_one hlam
  change hellingerAffinity γ₁ γ₀ = _
  rw [hellingerAffinity_eq_integral_of_ac (by rw [hγ₁]; exact withDensity_absolutelyContinuous _ _)
      Measure.AbsolutelyContinuous.rfl, ← integral_sqrt_gaussianLikelihoodRatio hlam]
  refine integral_congr_ae ?_
  have hrn1 : γ₁.rnDeriv γ₀ =ᵐ[γ₀] fun x ↦ ENNReal.ofReal (gaussianLikelihoodRatio lam x) := by
    rw [hγ₁]
    exact Measure.rnDeriv_withDensity γ₀ (measurable_gaussianLikelihoodRatio lam).ennreal_ofReal
  filter_upwards [hrn1, γ₀.rnDeriv_self] with x hx1 hx0
  rw [hx1, hx0, ENNReal.toReal_one, mul_one,
    ENNReal.toReal_ofReal (gaussianLikelihoodRatio_pos hlam x).le]

/-- Exponential upper bound on the univariate centered Gaussian Hellinger affinity (`0 < lam`):
`hellingerAffinity (gaussianReal 0 (NNReal.mk lam hlam.le)) (gaussianReal 0 1) ≤
exp (-(lam - 1) ^ 2 / (4 * (1 + lam) ^ 2))`. -/
theorem hellingerAffinity_gaussianReal_zero_one_le_exp {lam : ℝ} (hlam : 0 < lam) :
    hellingerAffinity (gaussianReal 0 (NNReal.mk lam hlam.le)) (gaussianReal 0 1) ≤
      Real.exp (-((lam - 1) ^ 2) / (4 * (1 + lam) ^ 2)) := by
  rw [hellingerAffinity_gaussianReal_zero_one hlam]
  have hnonneg : 0 ≤ √(2 * √lam) / √(1 + lam) := by positivity
  have hexp_pos : 0 < Real.exp (-((lam - 1) ^ 2) / (4 * (1 + lam) ^ 2)) := Real.exp_pos _
  have hpow4 : (√(2 * √lam) / √(1 + lam)) ^ 4 ≤
      (Real.exp (-((lam - 1) ^ 2) / (4 * (1 + lam) ^ 2))) ^ 4 := by
    have h1p : 0 < 1 + lam := by linarith
    have hslam : 0 ≤ √lam := Real.sqrt_nonneg lam
    have hnum : (√(2 * √lam)) ^ 4 = 4 * lam := by
      calc (√(2 * √lam)) ^ 4 = ((√(2 * √lam)) ^ 2) ^ 2 := by ring
        _ = (2 * √lam) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 4 * (√lam) ^ 2 := by ring
        _ = 4 * lam := by rw [Real.sq_sqrt hlam.le]
    have hden : (√(1 + lam)) ^ 4 = (1 + lam) ^ 2 := by
      calc (√(1 + lam)) ^ 4 = ((√(1 + lam)) ^ 2) ^ 2 := by ring
        _ = (1 + lam) ^ 2 := by rw [Real.sq_sqrt h1p.le]
    rw [div_pow, hnum, hden, ← exp_natCast_mul]
    have h4exp : (4 : ℕ) * (-((lam - 1) ^ 2) / (4 * (1 + lam) ^ 2)) =
        -((lam - 1) ^ 2 / (1 + lam) ^ 2) := by push_cast; field_simp [h1p.ne']
    have hlin : 4 * lam / (1 + lam) ^ 2 = 1 - (lam - 1) ^ 2 / (1 + lam) ^ 2 := by
      field_simp [h1p.ne']; ring
    rw [h4exp, hlin]; linarith [Real.add_one_le_exp (-((lam - 1) ^ 2 / (1 + lam) ^ 2))]
  exact (pow_le_pow_iff_left₀ hnonneg hexp_pos.le (by decide : 4 ≠ 0)).mp hpow4

/-- Second moment of `gaussianLikelihoodRatio lam` under `gaussianReal 0 1` for
`1 / 2 < lam < 2`:
`∫ x, (gaussianLikelihoodRatio lam x) ^ 2 ∂(gaussianReal 0 1) = (√(2 * lam - lam ^ 2))⁻¹`. -/
theorem integral_sq_gaussianLikelihoodRatio {lam : ℝ} (hlo : 1 / 2 < lam) (hhi : lam < 2) :
    ∫ x, (gaussianLikelihoodRatio lam x) ^ 2 ∂(gaussianReal 0 1) =
      (√(2 * lam - lam ^ 2))⁻¹ := by
  have hlam : 0 < lam := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let b : ℝ := lam⁻¹ - 1 / 2
  have hb : 0 < b := by
    dsimp [b]; rw [sub_pos, inv_eq_one_div, one_div_lt_one_div (by norm_num) hlam]; linarith
  have hpt (x : ℝ) :
      gaussianPDFReal 0 1 x • (gaussianLikelihoodRatio lam x) ^ 2 =
        ((√(2 * π))⁻¹ * lam⁻¹) * Real.exp (-b * x ^ 2) := by
    rw [gaussianPDFReal_def, gaussianLikelihoodRatio_def, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le, ← exp_natCast_mul]
    calc (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) *
            (lam⁻¹ * Real.exp (↑2 * (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2)))
        = ((√(2 * π))⁻¹ * lam⁻¹) *
            (Real.exp (-x ^ 2 / 2) *
              Real.exp (↑2 * (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2))) := by ring
      _ = ((√(2 * π))⁻¹ * lam⁻¹) * Real.exp (-b * x ^ 2) := by
            rw [← Real.exp_add]; congr 2; dsimp [b]; ring
  simp_rw [hpt]; rw [integral_const_mul, integral_gaussian b]
  have hpi : 0 < π := Real.pi_pos
  have h2lam : 0 < 2 * lam - lam ^ 2 := by nlinarith
  have hquot : √(π / b) = √(2 * π) * lam / √(2 * lam - lam ^ 2) := by
    have hb_eq : π / b = 2 * π * lam ^ 2 / (2 * lam - lam ^ 2) := by
      dsimp [b]; field_simp [hlam.ne', h2lam.ne']
    rw [hb_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
  rw [hquot]
  have h2pi_ne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden_ne : √(2 * lam - lam ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2lam).ne'
  field_simp [h2pi_ne, hlam.ne', hden_ne]

end UnivariateLikelihood

/-! ### Gaussian Kakutani product dichotomy -/

section GaussianKakutani

/-- Any finite product of centered nondegenerate univariate Gaussians is equivalent (`MeasureEquiv`)
to the standard finite-dimensional Gaussian product measure. -/
theorem pi_gaussianReal_measureEquiv {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    MeasureEquiv (Measure.pi fun i : ι ↦ gaussianReal 0 (NNReal.mk (lam i) (hlam i).le))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ⟨Measure.AbsolutelyContinuous.pi fun i ↦ (gaussianReal_zero_measureEquiv (hlam i)).1,
    Measure.AbsolutelyContinuous.pi fun i ↦ (gaussianReal_zero_measureEquiv (hlam i)).2⟩

private lemma continuous_gaussianLikelihoodRatio (lam : ℝ) :
    Continuous (gaussianLikelihoodRatio lam) := by
  unfold gaussianLikelihoodRatio
  fun_prop

private lemma min_sq_sub_one_div_le {lam : ℝ} (hlam : 0 < lam) :
    min ((lam - 1) ^ 2) 1 / 36 ≤ (lam - 1) ^ 2 / (4 * (1 + lam) ^ 2) := by
  have h1p : 0 < 1 + lam := by linarith
  by_cases hle : lam ≤ 2
  · have hden : 4 * (1 + lam) ^ 2 ≤ 36 := by nlinarith
    calc min ((lam - 1) ^ 2) 1 / 36
        ≤ (lam - 1) ^ 2 / 36 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ ≤ (lam - 1) ^ 2 / (4 * (1 + lam) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
  · push Not at hle
    have hnum : (1 + lam) ^ 2 ≤ 9 * (lam - 1) ^ 2 := by nlinarith
    calc min ((lam - 1) ^ 2) 1 / 36
        ≤ 1 / 36 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ ≤ (lam - 1) ^ 2 / (4 * (1 + lam) ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith

private lemma not_summable_hellinger_exponent {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (hnsum : ¬ Summable fun n ↦ (lam n - 1) ^ 2) :
    ¬ Summable fun n ↦ (lam n - 1) ^ 2 / (4 * (1 + lam n) ^ 2) := by
  intro hsum
  have hmin : Summable fun n ↦ min ((lam n - 1) ^ 2) 1 := by
    have hdiv : Summable fun n ↦ min ((lam n - 1) ^ 2) 1 / 36 :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ min_sq_sub_one_div_le (hlam n)) hsum
    simpa [div_eq_mul_inv] using hdiv.mul_right 36
  have htend : Tendsto (fun n ↦ min ((lam n - 1) ^ 2) 1) atTop (𝓝 0) :=
    hmin.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds zero_lt_one))
  have heq : ∀ n, min ((lam (n + N) - 1) ^ 2) 1 = (lam (n + N) - 1) ^ 2 := by
    intro n
    have hlt := hN (n + N) (Nat.le_add_left N n)
    exact min_eq_left (by contrapose! hlt; exact le_min hlt.le le_rfl)
  have hshift : Summable fun n ↦ (lam (n + N) - 1) ^ 2 := by
    simpa only [heq] using (summable_nat_add_iff N).2 hmin
  exact hnsum ((summable_nat_add_iff N).1 hshift)

private lemma integrable_gaussianLikelihoodRatio {lam : ℝ} (hlam : 0 < lam) :
    Integrable (gaussianLikelihoodRatio lam) (gaussianReal 0 1) := by
  have hpos (x : ℝ) : 0 ≤ gaussianLikelihoodRatio lam x :=
    (gaussianLikelihoodRatio_pos hlam x).le
  have hmeas : Measurable (gaussianLikelihoodRatio lam) := measurable_gaussianLikelihoodRatio lam
  have hwith := gaussianReal_zero_eq_withDensity_gaussianReal_one hlam
  have hprob : (gaussianReal 0 (NNReal.mk lam hlam.le)) Set.univ = 1 := measure_univ
  rw [hwith, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all _ hpos)).1 (by rw [hprob]; exact ENNReal.one_ne_top)

private lemma integral_gaussianLikelihoodRatio_eq_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, gaussianLikelihoodRatio lam x ∂(gaussianReal 0 1) = 1 := by
  have hpos (x : ℝ) : 0 ≤ gaussianLikelihoodRatio lam x :=
    (gaussianLikelihoodRatio_pos hlam x).le
  have hwith := gaussianReal_zero_eq_withDensity_gaussianReal_one hlam
  have hprob : (gaussianReal 0 (NNReal.mk lam hlam.le)) Set.univ = 1 := measure_univ
  rw [hwith, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
  rw [← ENNReal.ofReal_eq_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianLikelihoodRatio hlam)
      (ae_of_all _ hpos), hprob]

private lemma integrable_sqrt_gaussianLikelihoodRatio {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦ √(gaussianLikelihoodRatio lam x)) (gaussianReal 0 1) := by
  have hpos (x : ℝ) : 0 ≤ gaussianLikelihoodRatio lam x :=
    (gaussianLikelihoodRatio_pos hlam x).le
  have hcont : Continuous (fun x ↦ √(gaussianLikelihoodRatio lam x)) :=
    (continuous_gaussianLikelihoodRatio lam).sqrt
  refine ((integrable_const (1 : ℝ)).add (integrable_gaussianLikelihoodRatio hlam)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.sq_sqrt (hpos x), sq_nonneg (√(gaussianLikelihoodRatio lam x) - 1)]

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products of coordinatewise integrable measurable functions are integrable under
`Measure.infinitePi P`. -/
theorem integrable_finset_prod_infinitePi {ι : Type*}
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    {f : ι → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (hf_int : ∀ i, Integrable (f i) (P i)) (s : Finset ι) :
    Integrable (fun x : ι → ℝ ↦ ∏ i ∈ s, f i (x i)) (Measure.infinitePi P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x : ι → ℝ ↦ ∏ i ∈ insert a s, f i (x i)) =
        fun x ↦ f a (x a) * ∏ i ∈ s, f i (x i) := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    have hdisj : Disjoint ({a} : Set ι) (s : Set ι) := Set.disjoint_singleton_left.2 ha
    have hind_rest := TauCeti.Probability.indepFun_domRestrict_infinitePi P hdisj
    have hφ : Measurable fun (u : ({a} : Set ι) → ℝ) ↦ f a (u ⟨a, rfl⟩) :=
      (hf_meas a).comp (measurable_pi_apply _)
    have hψ : Measurable fun (v : (↑s : Set ι) → ℝ) ↦
        ∏ i ∈ s.attach, f i.val (v (⟨i.val, Finset.mem_coe.2 i.property⟩ : (↑s : Set ι))) :=
      Finset.measurable_prod _ fun i _ ↦ (hf_meas i.val).comp (measurable_pi_apply _)
    have hind : IndepFun (fun x : ι → ℝ ↦ f a (x a))
        (fun x : ι → ℝ ↦ ∏ i ∈ s, f i (x i)) (Measure.infinitePi P) :=
      (hind_rest.comp hφ hψ).congr .rfl (ae_of_all _ fun x ↦ by
        dsimp [Function.comp_apply, Set.domRestrict]
        rw [← Finset.prod_attach s fun i ↦ f i (x i)])
    have hint_a : Integrable (fun x : ι → ℝ ↦ f a (x a)) (Measure.infinitePi P) := by
      have ha_law := Measure.infinitePi_map_eval P a
      have ha' := hf_int a
      rw [← ha_law] at ha'
      exact (integrable_map_measure ha'.aestronglyMeasurable
        (measurable_pi_apply a).aemeasurable).1 ha'
    exact hind.integrable_mul hint_a ih

/-- Expectation of a finite product of coordinatewise integrable measurable functions under
`Measure.infinitePi P` factors as the product of coordinate expectations. -/
theorem integral_finset_prod_infinitePi {ι : Type*}
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    {f : ι → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (hf_int : ∀ i, Integrable (f i) (P i)) (s : Finset ι) :
    ∫ x : ι → ℝ, (∏ i ∈ s, f i (x i)) ∂(Measure.infinitePi P) =
      ∏ i ∈ s, ∫ u, f i u ∂(P i) := by
  have hind : iIndepFun (fun (i : s) (x : ι → ℝ) ↦ f i.val (x i.val)) (Measure.infinitePi P) :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi P).precomp Subtype.val_injective).comp
      (fun (i : s) (u : ℝ) ↦ f i.val u) (fun i ↦ hf_meas i.val)
  have hprod : (fun x : ι → ℝ ↦ ∏ i ∈ s, f i (x i)) = fun x ↦ ∏ i : s, f i.val (x i.val) := by
    ext x; rw [← Finset.prod_attach s (fun i ↦ f i (x i))]; rfl
  rw [hprod, hind.integral_fun_prod_eq_prod_integral (fun i ↦ by
    have hlaw := Measure.infinitePi_map_eval P i.val
    have hi := hf_int i.val; rw [← hlaw] at hi
    exact ((integrable_map_measure hi.aestronglyMeasurable
      (measurable_pi_apply i.val).aemeasurable).1 hi).aestronglyMeasurable),
    ← Finset.prod_coe_sort s (fun i ↦ ∫ u, f i u ∂(P i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.infinitePi_map_eval P i.val,
    integral_map (measurable_pi_apply i.val).aemeasurable (hf_meas i.val).aestronglyMeasurable]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma integral_prod_sqrt_gaussianLikelihoodRatio_le {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (N : ℕ) :
    ∫ x : ℕ → ℝ, (∏ n ∈ Finset.range N, √(gaussianLikelihoodRatio (lam n) (x n)))
        ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) ≤
      Real.exp (-∑ n ∈ Finset.range N, (lam n - 1) ^ 2 / (4 * (1 + lam n) ^ 2)) := by
  rw [integral_finset_prod_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    (fun n ↦ (continuous_gaussianLikelihoodRatio (lam n)).sqrt.measurable)
    (fun n ↦ integrable_sqrt_gaussianLikelihoodRatio (hlam n)) (Finset.range N)]
  calc ∏ n ∈ Finset.range N, ∫ u, √(gaussianLikelihoodRatio (lam n) u) ∂(gaussianReal 0 1)
      ≤ ∏ n ∈ Finset.range N, Real.exp (-((lam n - 1) ^ 2 / (4 * (1 + lam n) ^ 2))) :=
        prod_le_prod_of_nonneg (Finset.range N)
          (fun _ _ ↦ integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
          (fun n _ ↦ by
            rw [integral_sqrt_gaussianLikelihoodRatio (hlam n),
              ← hellingerAffinity_gaussianReal_zero_one (hlam n)]
            simpa only [neg_div] using hellingerAffinity_gaussianReal_zero_one_le_exp (hlam n))
    _ = Real.exp (-∑ n ∈ Finset.range N, (lam n - 1) ^ 2 / (4 * (1 + lam n) ^ 2)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

private lemma measure_prod_gaussianLikelihoodRatio_lt_le {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (N : ℕ) {c : ℝ} (_hc : 0 < c) :
    (Measure.infinitePi fun n : ℕ ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le))
      {x : ℕ → ℝ | ∏ n ∈ Finset.range N, gaussianLikelihoodRatio (lam n) (x n) < c} ≤
      ENNReal.ofReal c := by
  let γ₁ : ℕ → Measure ℝ := fun n ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le)
  let γ₀ : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let s : Finset ℕ := Finset.range N
  let B : Set (s → ℝ) := {y : s → ℝ | ∏ i : s, gaussianLikelihoodRatio (lam i.val) (y i) < c}
  have hB_cont : Continuous (fun y : s → ℝ ↦ ∏ i : s, gaussianLikelihoodRatio (lam i.val) (y i)) :=
    continuous_prod_finset Finset.univ fun i _ ↦
      (continuous_gaussianLikelihoodRatio (lam i.val)).comp (continuous_apply i)
  have hB_meas : MeasurableSet B := (isOpen_lt hB_cont continuous_const).measurableSet
  have hpre :
      {x : ℕ → ℝ | ∏ n ∈ s, gaussianLikelihoodRatio (lam n) (x n) < c} = s.restrict ⁻¹' B := by
    ext x; dsimp only [B, Set.mem_ofPred_eq, Set.mem_preimage, Finset.restrict]
    rw [← Finset.prod_attach s (fun n ↦ gaussianLikelihoodRatio (lam n) (x n))]; rfl
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict s) hB_meas,
    Measure.infinitePi_map_restrict]
  have hpi_dens :
      (Measure.pi fun i : s ↦ γ₁ i.val) =
        (Measure.pi fun i : s ↦ γ₀ i.val).withDensity
          (fun y ↦ ENNReal.ofReal (∏ i : s, gaussianLikelihoodRatio (lam i.val) (y i))) := by
    rw [show (fun i : s ↦ γ₁ i.val) = fun i : s ↦
          (γ₀ i.val).withDensity (fun u ↦
            ENNReal.ofReal (gaussianLikelihoodRatio (lam i.val) u)) from
        funext fun i ↦ gaussianReal_zero_eq_withDensity_gaussianReal_one (hlam i.val),
      TauCeti.pi_withDensity (fun i : s ↦ γ₀ i.val)
        (fun i ↦ (measurable_gaussianLikelihoodRatio (lam i.val)).ennreal_ofReal)]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_prod_of_nonneg
      (fun i _ ↦ (gaussianLikelihoodRatio_pos (hlam i.val) (y i)).le)]
  rw [hpi_dens, withDensity_apply _ hB_meas]
  calc ∫⁻ y in B, ENNReal.ofReal (∏ i : s, gaussianLikelihoodRatio (lam i.val) (y i))
        ∂(Measure.pi fun i : s ↦ γ₀ i.val)
      ≤ ∫⁻ _ in B, ENNReal.ofReal c ∂(Measure.pi fun i : s ↦ γ₀ i.val) :=
        setLIntegral_mono' hB_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (le_of_lt hy)
    _ = ENNReal.ofReal c * (Measure.pi fun i : s ↦ γ₀ i.val) B := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal c * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
    _ = ENNReal.ofReal c := mul_one _

/-- **Gaussian Kakutani singularity theorem.** For strictly positive variances `0 < lam n`, if
`∑ n, (lam n - 1) ^ 2` diverges, then the infinite product measures
`Measure.infinitePi (fun n ↦ gaussianReal 0 (NNReal.mk (lam n) _))` and
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` are mutually singular (`⟂ₘ`). -/
theorem infinitePi_gaussianReal_mutuallySingular_of_not_summable {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (hnsum : ¬ Summable fun n ↦ (lam n - 1) ^ 2) :
    (Measure.infinitePi fun n : ℕ ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le)) ⟂ₘ
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let P₁ : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun n : ℕ ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le)
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let a : ℕ → ℝ := fun n ↦ (lam n - 1) ^ 2 / (4 * (1 + lam n) ^ 2)
  have ha_tendsto : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ by positivity)).1
      (not_summable_hellinger_exponent hlam hnsum)
  have hexp_tendsto :
      Tendsto (fun N ↦ Real.exp (-∑ n ∈ Finset.range N, a n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ha_tendsto)
  let Z : ℕ → (ℕ → ℝ) → ℝ :=
    fun N x ↦ ∏ n ∈ Finset.range N, √(gaussianLikelihoodRatio (lam n) (x n))
  have hZ_cont (N : ℕ) : Continuous (Z N) :=
    continuous_prod_finset _ fun n _ ↦
      (continuous_gaussianLikelihoodRatio (lam n)).sqrt.comp (continuous_apply n)
  have hexists_N (k : ℕ) : ∃ N : ℕ, ∫ x, Z N x ∂P₀ ≤ ((4 : ℝ)⁻¹) ^ k := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hexp_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ((4 : ℝ)⁻¹) ^ k)))
    exact ⟨N, (integral_prod_sqrt_gaussianLikelihoodRatio_le hlam N).trans (hN N le_rfl).le⟩
  choose N hN using hexists_N
  let A : ℕ → Set (ℕ → ℝ) := fun k ↦ {x : ℕ → ℝ | ((2 : ℝ)⁻¹) ^ k ≤ Z (N k) x}
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    (isClosed_le continuous_const (hZ_cont (N k))).measurableSet
  have hP₀_A (k : ℕ) : P₀ (A k) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) := by
    have hZ_nn (x : ℕ → ℝ) : 0 ≤ Z (N k) x := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hint_k : Integrable (Z (N k)) P₀ :=
      integrable_finset_prod_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
        (fun n ↦ (continuous_gaussianLikelihoodRatio (lam n)).sqrt.measurable)
        (fun n ↦ integrable_sqrt_gaussianLikelihoodRatio (hlam n)) (Finset.range (N k))
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P₀)
      (ENNReal.continuous_ofReal.measurable.comp (hZ_cont (N k)).measurable).aemeasurable
      (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k))
    dsimp only [Function.comp_apply] at hmarkov
    have hset : {x : ℕ → ℝ | ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) ≤ ENNReal.ofReal (Z (N k) x)} =
        A k := by
      ext x; simp only [A, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (hZ_nn x)]
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ hZ_nn)] at hmarkov
    have hmul := hmarkov.trans (ENNReal.ofReal_le_ofReal (hN k))
    rw [← ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k)).ne' ENNReal.ofReal_ne_top]
    refine hmul.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),
      show ((2 : ℝ)⁻¹) ^ k * ((2 : ℝ)⁻¹) ^ k = ((4 : ℝ)⁻¹) ^ k by rw [← mul_pow]; norm_num]
  have hP₁_Ac (k : ℕ) : P₁ (A k)ᶜ ≤ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ k) := by
    have hsub : (A k)ᶜ ⊆
        {x : ℕ → ℝ | ∏ n ∈ Finset.range (N k), gaussianLikelihoodRatio (lam n) (x n) <
          ((4 : ℝ)⁻¹) ^ k} := by
      intro x hx
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
      simp only [Set.mem_ofPred_eq]
      have hsq : Z (N k) x ^ 2 < (((2 : ℝ)⁻¹) ^ k) ^ 2 :=
        pow_lt_pow_left₀ hx (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by decide)
      have hZsq : Z (N k) x ^ 2 =
          ∏ n ∈ Finset.range (N k), gaussianLikelihoodRatio (lam n) (x n) := by
        dsimp [Z]; rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun n _ ↦
          Real.sq_sqrt (gaussianLikelihoodRatio_pos (hlam n) (x n)).le
      have hpow4 : (((2 : ℝ)⁻¹) ^ k) ^ 2 = ((4 : ℝ)⁻¹) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    exact (measure_mono hsub).trans
      (measure_prod_gaussianLikelihoodRatio_lt_le hlam (N k) (by positivity))
  let S : Set (ℕ → ℝ) := ⋂ M : ℕ, ⋃ k : ℕ, A (M + k)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun k ↦ hA_meas (M + k)
  have hP₀_S : P₀ S = 0 := by
    rw [← nonpos_iff_eq_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    have hlim : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ M)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine (measure_mono (Set.iInter_subset _ M)).trans ((measure_iUnion_le _).trans ?_)
    have hgeom : (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (M + k))) =
        ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ M) := by
      have htsum_real : (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (M + k)) = 2 * ((2 : ℝ)⁻¹) ^ M := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).congr
          fun k ↦ (pow_add _ M k).symm), htsum_real]
    exact ((tsum_le_tsum fun k ↦ hP₀_A (M + k)).trans_eq hgeom).trans (hM M le_rfl).le
  have hP₁_Sc : P₁ Sᶜ = 0 := by
    have hcompl : Sᶜ = ⋃ M : ℕ, ⋂ k : ℕ, (A (M + k))ᶜ := by
      simp [S, Set.compl_iInter, Set.compl_iUnion]
    rw [hcompl]; refine measure_iUnion_null fun M ↦ ?_
    rw [← nonpos_iff_eq_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ (M + k))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp <| by
        simp_rw [pow_add]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (((4 : ℝ)⁻¹) ^ M)
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    exact (measure_mono (Set.iInter_subset _ k)).trans ((hP₁_Ac (M + k)).trans (hk k le_rfl).le)
  exact ⟨Sᶜ, hS_meas.compl, hP₁_Sc, by rwa [compl_compl]⟩

private lemma inv_sqrt_one_sub_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 16) :
    (√(1 - t))⁻¹ ≤ 1 + t := by
  have h1t : 0 < 1 - t := by linarith
  have hsq : 0 < √(1 - t) := Real.sqrt_pos.mpr h1t
  have h1 : 1 ≤ ((1 + t) * √(1 - t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1t.le]; nlinarith [sq_nonneg t]
  have h2 : 1 ≤ (1 + t) * √(1 - t) := by nlinarith [mul_pos (by linarith : 0 < 1 + t) hsq]
  rw [inv_eq_one_div, div_le_iff₀ hsq]; exact h2

private lemma integral_sq_gaussianLikelihoodRatio_le_one_add {lam : ℝ}
    (h : (lam - 1) ^ 2 ≤ 1 / 16) :
    ∫ x, (gaussianLikelihoodRatio lam x) ^ 2 ∂(gaussianReal 0 1) ≤ 1 + (lam - 1) ^ 2 := by
  rw [integral_sq_gaussianLikelihoodRatio (by nlinarith) (by nlinarith),
    show 2 * lam - lam ^ 2 = 1 - (lam - 1) ^ 2 by ring]
  exact inv_sqrt_one_sub_le_one_add (sq_nonneg _) h

private lemma one_le_integral_sq_gaussianLikelihoodRatio {lam : ℝ}
    (hlo : 1 / 2 < lam) (hhi : lam < 2) :
    1 ≤ ∫ x, (gaussianLikelihoodRatio lam x) ^ 2 ∂(gaussianReal 0 1) := by
  rw [integral_sq_gaussianLikelihoodRatio hlo hhi, inv_eq_one_div,
    one_le_div (Real.sqrt_pos.2 (by nlinarith)), Real.sqrt_le_one]
  nlinarith [sq_nonneg (lam - 1)]

private lemma integrable_sq_gaussianLikelihoodRatio {lam : ℝ}
    (hlo : 1 / 2 < lam) (hhi : lam < 2) :
    Integrable (fun x ↦ (gaussianLikelihoodRatio lam x) ^ 2) (gaussianReal 0 1) := by
  have hlam : 0 < lam := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  let b : ℝ := lam⁻¹ - 1 / 2
  have hb : 0 < b := by
    dsimp [b]; rw [sub_pos, inv_eq_one_div, one_div_lt_one_div (by norm_num) hlam]; linarith
  have hpt (x : ℝ) :
      (gaussianLikelihoodRatio lam x) ^ 2 * (gaussianPDF 0 1 x).toReal =
        ((√(2 * π))⁻¹ * lam⁻¹) * Real.exp (-b * x ^ 2) := by
    rw [mul_comm, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
      gaussianPDFReal_def, gaussianLikelihoodRatio_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le, ← exp_natCast_mul]
    calc (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) *
            (lam⁻¹ * Real.exp (↑2 * (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2)))
        = ((√(2 * π))⁻¹ * lam⁻¹) *
            (Real.exp (-x ^ 2 / 2) *
              Real.exp (↑2 * (-(1 / 2 : ℝ) * (lam⁻¹ - 1) * x ^ 2))) := by ring
      _ = ((√(2 * π))⁻¹ * lam⁻¹) * Real.exp (-b * x ^ 2) := by
            rw [← Real.exp_add]; congr 2; dsimp only [b]; ring
  simp_rw [hpt]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma exists_nonneg_density_of_l2_martingale
    (P_mid : Measure (ℕ → ℝ)) [IsProbabilityMeasure P_mid]
    (M : ℕ → (ℕ → ℝ) → ℝ) (hM_meas : ∀ k, Measurable (M k))
    (hM_nonneg : ∀ k x, 0 ≤ M k x) (hM_memLp : ∀ k, MemLp (M k) 2 P_mid)
    (v : ℕ → ℝ) (hv_def : ∀ k, v k = ∫ x, (M k x) ^ 2 ∂P_mid)
    (hv_mono : Monotone v) (hv_cauchy : CauchySeq v)
    (hM_cross : ∀ {j k : ℕ}, j ≤ k → ∫ x, M j x * M k x ∂P_mid = v j) :
    ∃ R : (ℕ → ℝ) → ℝ, Measurable R ∧ (∀ x, 0 ≤ R x) ∧ Integrable R P_mid ∧
      ∀ (s : Finset ℕ) (t : ℕ → Set ℝ), (∀ i, MeasurableSet (t i)) →
        Tendsto (fun k : ℕ ↦ ∫ x in Set.pi s t, M k x ∂P_mid) atTop
          (𝓝 (∫ x in Set.pi s t, R x ∂P_mid)) := by
  have hM_int_sq (k : ℕ) : Integrable (fun x ↦ (M k x) ^ 2) P_mid :=
    (memLp_two_iff_integrable_sq (hM_meas k).aestronglyMeasurable).1 (hM_memLp k)
  have hM_diff_sq {j k : ℕ} (hjk : j ≤ k) : ∫ x, (M k x - M j x) ^ 2 ∂P_mid = v k - v j := by
    have hint_cross : Integrable (fun x ↦ M j x * M k x) P_mid :=
      (hM_memLp j).integrable_mul (hM_memLp k)
    have hcongr : ∫ x, (M k x - M j x) ^ 2 ∂P_mid =
        ∫ x, ((M k x) ^ 2 - 2 * (M j x * M k x) + (M j x) ^ 2) ∂P_mid :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hcongr,
      integral_add (f := fun x ↦ (M k x) ^ 2 - 2 * (M j x * M k x))
        (g := fun x ↦ (M j x) ^ 2) ((hM_int_sq k).sub (hint_cross.const_mul 2)) (hM_int_sq j),
      integral_sub (f := fun x ↦ (M k x) ^ 2) (g := fun x ↦ 2 * (M j x * M k x))
        (hM_int_sq k) (hint_cross.const_mul 2),
      integral_const_mul, hM_cross hjk, ← hv_def k, ← hv_def j]
    ring
  let u : ℕ → Lp ℝ 2 P_mid := fun k ↦ (hM_memLp k).toLp (M k)
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hv_cauchy (ε ^ 2) (by positivity)
    refine ⟨N₁, fun m hm n hn ↦ ?_⟩
    have hnorm_of_le {a b : ℕ} (hab : a ≤ b) : ‖u b - u a‖ ^ 2 = v b - v a := by
      have hae : ((u b - u a : Lp ℝ 2 P_mid) : (ℕ → ℝ) → ℝ) =ᵐ[P_mid] fun x ↦ M b x - M a x := by
        filter_upwards [Lp.coeFn_sub (u b) (u a), (hM_memLp b).coeFn_toLp,
          (hM_memLp a).coeFn_toLp] with x hsub hb' ha'
        rw [hsub, Pi.sub_apply, hb', ha']
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact (integral_congr_ae (hae.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs, sq_abs])).trans (hM_diff_sq hab)
    rcases le_total n m with hnm | hmn
    · have hdist_lt : |v m - v n| < ε ^ 2 := by simpa [Real.dist_eq] using hN₁ m hm n hn
      rw [abs_of_nonneg (sub_nonneg.2 (hv_mono hnm)), ← hnorm_of_le hnm] at hdist_lt
      rw [dist_eq_norm]; nlinarith [norm_nonneg (u m - u n)]
    · have hdist_lt : |v n - v m| < ε ^ 2 := by simpa [Real.dist_eq] using hN₁ n hn m hm
      rw [abs_of_nonneg (sub_nonneg.2 (hv_mono hmn)), ← hnorm_of_le hmn] at hdist_lt
      rw [dist_comm, dist_eq_norm]; nlinarith [norm_nonneg (u n - u m)]
  obtain ⟨u_inf, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  let R : (ℕ → ℝ) → ℝ := fun x ↦ max ((u_inf : (ℕ → ℝ) → ℝ) x) 0
  have hR_meas : Measurable R := (Lp.stronglyMeasurable u_inf).measurable.max measurable_const
  have hMR_le (k : ℕ) (x : ℕ → ℝ) : ‖M k x - R x‖ ≤ ‖M k x - (u_inf : (ℕ → ℝ) → ℝ) x‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hpos : 0 ≤ (u_inf : (ℕ → ℝ) → ℝ) x
    · simp [R, max_eq_left hpos]
    · have hneg : (u_inf : (ℕ → ℝ) → ℝ) x < 0 := lt_of_not_ge hpos
      simp only [R, max_eq_right hneg.le, sub_zero, abs_of_nonneg (hM_nonneg k x)]
      exact (by linarith : M k x ≤ M k x - (u_inf : (ℕ → ℝ) → ℝ) x).trans (le_abs_self _)
  have hMR_memLp (k : ℕ) : MemLp (fun x ↦ M k x - R x) 2 P_mid :=
    (memLp_two_iff_integrable_sq ((hM_meas k).sub hR_meas).aestronglyMeasurable).2 <|
      (((hM_memLp k).sub (Lp.memLp u_inf)).integrable_norm_pow (by norm_num)).mono'
        (((hM_meas k).sub hR_meas).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
          refine sq_le_sq.2 ?_
          exact hMR_le k x)
  have hMR_int1 (k : ℕ) : Integrable (fun x ↦ M k x - R x) P_mid :=
    memLp_one_iff_integrable.1 ((hMR_memLp k).mono_exponent (by norm_num))
  have hMR_int1_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, ‖M k x - R x‖ ∂P_mid) atTop (𝓝 0) := by
    have hsq_le (k : ℕ) : (∫ x, ‖M k x - R x‖ ∂P_mid) ^ 2 ≤ ‖u k - u_inf‖ ^ 2 := by
      let μ₀ : ℝ := ∫ x, ‖M k x - R x‖ ∂P_mid
      have hint_sq : Integrable (fun x ↦ ‖M k x - R x‖ ^ 2) P_mid :=
        ((memLp_two_iff_integrable_sq ((hM_meas k).sub hR_meas).aestronglyMeasurable).1
          (hMR_memLp k)).congr (ae_of_all _ fun x ↦ by
            dsimp only; rw [Pi.sub_apply, Real.norm_eq_abs, sq_abs])
      have hvar_nn : 0 ≤ ∫ x, (‖M k x - R x‖ - μ₀) ^ 2 ∂P_mid := integral_nonneg fun _ ↦ sq_nonneg _
      have hvar_eq : ∫ x, (‖M k x - R x‖ - μ₀) ^ 2 ∂P_mid =
          (∫ x, ‖M k x - R x‖ ^ 2 ∂P_mid) - μ₀ ^ 2 := by
        have hsq_exp : ∫ x, (‖M k x - R x‖ - μ₀) ^ 2 ∂P_mid =
            ∫ x, (‖M k x - R x‖ ^ 2 - 2 * μ₀ * ‖M k x - R x‖ + μ₀ ^ 2) ∂P_mid :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
        rw [hsq_exp,
          integral_add (f := fun x ↦ ‖M k x - R x‖ ^ 2 - 2 * μ₀ * ‖M k x - R x‖)
            (g := fun _ ↦ μ₀ ^ 2) (hint_sq.sub ((hMR_int1 k).norm.const_mul (2 * μ₀)))
            (integrable_const _),
          integral_sub (f := fun x ↦ ‖M k x - R x‖ ^ 2)
            (g := fun x ↦ 2 * μ₀ * ‖M k x - R x‖) hint_sq
            ((hMR_int1 k).norm.const_mul (2 * μ₀)),
          integral_const_mul, integral_const, probReal_univ, one_smul]; dsimp only [μ₀]; ring
      have hjensen : μ₀ ^ 2 ≤ ∫ x, ‖M k x - R x‖ ^ 2 ∂P_mid := by linarith
      refine hjensen.trans ?_; rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_mono_ae hint_sq
        (((hM_memLp k).sub (Lp.memLp u_inf)).integrable_norm_pow (by norm_num) |>.congr
          (by filter_upwards [Lp.coeFn_sub (u k) u_inf, (hM_memLp k).coeFn_toLp] with x h1 h2
              rw [h1, Pi.sub_apply (u k : (ℕ → ℝ) → ℝ), h2]; rfl)) ?_
      filter_upwards [Lp.coeFn_sub (u k) u_inf, (hM_memLp k).coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply (u k : (ℕ → ℝ) → ℝ), h2]
      exact sq_le_sq.2 (by rw [abs_norm, abs_norm]; exact hMR_le k x)
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖u k - u_inf‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 hu_lim)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hnorm_lim ε hε)
    refine eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩
    have hk1 : ‖u k - u_inf‖ < ε := by simpa [Real.dist_eq] using hK k hk
    have hk2 := hsq_le k
    have hnn : 0 ≤ ∫ x, ‖M k x - R x‖ ∂P_mid := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    nlinarith [norm_nonneg (u k - u_inf)]
  have hM_int1 (k : ℕ) : Integrable (M k) P_mid :=
    memLp_one_iff_integrable.1 ((hM_memLp k).mono_exponent (by norm_num))
  have hR_int : Integrable R P_mid := by
    rw [show R = fun x ↦ M 0 x - (M 0 x - R x) by ext x; ring]
    exact (hM_int1 0).sub (hMR_int1 0)
  refine ⟨R, hR_meas, fun _ ↦ le_max_right _ _, hR_int, fun s t _ ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hMR_int1_tendsto ε hε)
  refine eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, ← integral_sub (hM_int1 k).integrableOn hR_int.integrableOn]
  calc ‖∫ x in Set.pi s t, (M k x - R x) ∂P_mid‖
      ≤ ∫ x in Set.pi s t, ‖M k x - R x‖ ∂P_mid := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖M k x - R x‖ ∂P_mid :=
        setIntegral_le_integral (hMR_int1 k).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    _ < ε := by
        have hdist := hK k hk
        have hnn : 0 ≤ ∫ x, ‖M k x - R x‖ ∂P_mid := integral_nonneg fun _ ↦ norm_nonneg _
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist

private lemma infinitePi_gaussianReal_absolutelyContinuous_of_summable {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (hsum : Summable fun n ↦ (lam n - 1) ^ 2) :
    (Measure.infinitePi fun n : ℕ ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le)) ≪
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let γ₁ : ℕ → Measure ℝ := fun n ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le)
  let γ₀ : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi γ₁
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi γ₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hsum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  let γ_mid : ℕ → Measure ℝ := fun n ↦ if n < N₀ then γ₁ n else γ₀ n
  let P_mid : Measure (ℕ → ℝ) := Measure.infinitePi γ_mid
  have hmid_eq_P₀ : MeasureEquiv P_mid P₀ := by
    let S : Set ℕ := {n : ℕ | n < N₀}; let T : Set ℕ := {n : ℕ | ¬ n < N₀}
    have hdisj : Disjoint S T := disjoint_compl_right
    let e : (ℕ → ℝ) ≃ᵐ (S → ℝ) × (T → ℝ) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ ↦ ℝ) (fun n ↦ n < N₀)
    have he_fun : (e : (ℕ → ℝ) → (S → ℝ) × (T → ℝ)) =
        fun x ↦ (S.domRestrict x, T.domRestrict x) := rfl
    have hmap_mid : P_mid.map e =
        (Measure.infinitePi fun i : S ↦ γ₁ i.val).prod (Measure.infinitePi fun i : T ↦ γ₀ i.val)
          := by
      rw [he_fun, TauCeti.Probability.infinitePi_map_pair_domRestrict γ_mid hdisj,
        show (fun i : S ↦ γ_mid i.val) =
          fun i : S ↦ γ₁ i.val from funext fun i ↦ ite_eq_left i.property,
        show (fun i : T ↦ γ_mid i.val) =
          fun i : T ↦ γ₀ i.val from funext fun i ↦ ite_eq_right i.property]
    have hmap_P₀ : P₀.map e =
        (Measure.infinitePi fun i : S ↦ γ₀ i.val).prod (Measure.infinitePi fun i : T ↦ γ₀ i.val)
          := by
      rw [he_fun, TauCeti.Probability.infinitePi_map_pair_domRestrict γ₀ hdisj]
    let _ : Fintype S := (Set.finite_lt_nat N₀).fintype
    have hfin_eq : MeasureEquiv
        (Measure.infinitePi fun i : S ↦ γ₁ i.val) (Measure.infinitePi fun i : S ↦ γ₀ i.val) := by
      rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
      exact pi_gaussianReal_measureEquiv fun (i : S) ↦ hlam i.val
    rw [← measureEquiv_map_iff_of_measurableEmbedding e.measurableEmbedding, hmap_mid, hmap_P₀]
    exact ⟨hfin_eq.1.prod Measure.AbsolutelyContinuous.rfl,
      hfin_eq.2.prod Measure.AbsolutelyContinuous.rfl⟩
  have hP₁_ac_mid : P₁ ≪ P_mid := by
    let M : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
      ∏ j ∈ Finset.range k, gaussianLikelihoodRatio (lam (N₀ + j)) (x (N₀ + j))
    have hM_cont (k : ℕ) : Continuous (M k) :=
      continuous_prod_finset _ fun j _ ↦
        (continuous_gaussianLikelihoodRatio (lam (N₀ + j))).comp (continuous_apply (N₀ + j))
    have hM_nonneg (k : ℕ) (x : ℕ → ℝ) : 0 ≤ M k x :=
      Finset.prod_nonneg fun j _ ↦ (gaussianLikelihoodRatio_pos (hlam (N₀ + j)) _).le
    have hmid_tail (j : ℕ) : γ_mid (N₀ + j) = gaussianReal 0 1 := by
      dsimp [γ_mid, γ₀]; exact ite_eq_right (Nat.not_lt.2 (Nat.le_add_right N₀ j))
    have htail_sq_bnd (j : ℕ) : (lam (N₀ + j) - 1) ^ 2 ≤ 1 / 16 :=
      hN₀ (N₀ + j) (Nat.le_add_right N₀ j)
    let f_sq : ℕ → ℝ → ℝ := fun n u ↦ if n < N₀ then 1 else (gaussianLikelihoodRatio (lam n) u) ^ 2
    have hf_sq_meas (n : ℕ) : Measurable (f_sq n) := by
      dsimp [f_sq]; split_ifs
      · exact measurable_const
      · exact (measurable_gaussianLikelihoodRatio (lam n)).pow_const 2
    have hf_sq_int (n : ℕ) : Integrable (f_sq n) (γ_mid n) := by
      dsimp [f_sq]; split_ifs with hn
      · exact integrable_const 1
      · have hγ : γ_mid n = gaussianReal 0 1 := by dsimp [γ_mid, γ₀]; exact ite_eq_right hn
        rw [hγ]; have hbnd := hN₀ n (Nat.not_lt.1 hn)
        exact integrable_sq_gaussianLikelihoodRatio (by nlinarith) (by nlinarith)
    have hM_sq_eq (k : ℕ) (x : ℕ → ℝ) :
        (M k x) ^ 2 = ∏ i ∈ (Finset.range k).image (N₀ + ·), f_sq i (x i) := by
      dsimp only [M, f_sq]
      rw [Finset.prod_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab), ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦
        (ite_eq_right (Nat.not_lt.2 (Nat.le_add_right N₀ j))).symm
    have hM_int_sq (k : ℕ) : Integrable (fun x : ℕ → ℝ ↦ (M k x) ^ 2) P_mid :=
      (integrable_finset_prod_infinitePi γ_mid hf_sq_meas hf_sq_int
        ((Finset.range k).image (N₀ + ·))).congr (ae_of_all _ fun x ↦ (hM_sq_eq k x).symm)
    have hM_memLp (k : ℕ) : MemLp (M k) 2 P_mid :=
      (memLp_two_iff_integrable_sq (hM_cont k).aestronglyMeasurable).2 (hM_int_sq k)
    let v : ℕ → ℝ := fun k ↦ ∫ x, (M k x) ^ 2 ∂P_mid
    have hv_prod (k : ℕ) :
        v k = ∏ j ∈ Finset.range k,
          ∫ u, (gaussianLikelihoodRatio (lam (N₀ + j)) u) ^ 2 ∂(gaussianReal 0 1) := by
      rw [show v k = ∫ x, (∏ i ∈ (Finset.range k).image (N₀ + ·), f_sq i (x i)) ∂P_mid from
            integral_congr_ae (ae_of_all _ (hM_sq_eq k)),
        integral_finset_prod_infinitePi γ_mid hf_sq_meas hf_sq_int,
        Finset.prod_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hfeq : f_sq (N₀ + j) = fun u ↦ (gaussianLikelihoodRatio (lam (N₀ + j)) u) ^ 2 := by
        ext u; dsimp [f_sq]; exact ite_eq_right (Nat.not_lt.2 (Nat.le_add_right N₀ j))
      rw [hmid_tail j, hfeq]
    have hv_mono : Monotone v := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      rw [hv_prod k, hv_prod (k + 1), Finset.prod_range_succ]
      have htb := htail_sq_bnd k
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (one_le_integral_sq_gaussianLikelihoodRatio (by nlinarith) (by nlinarith))
    have hsum_shift : Summable fun j : ℕ ↦ (lam (N₀ + j) - 1) ^ 2 := by
      simpa only [add_comm N₀] using (summable_nat_add_iff N₀).2 hsum
    have hv_bdd : ∀ k : ℕ, v k ≤ Real.exp (∑' j : ℕ, (lam (N₀ + j) - 1) ^ 2) := fun k ↦ by
      rw [hv_prod k]
      calc ∏ j ∈ Finset.range k,
              ∫ u, (gaussianLikelihoodRatio (lam (N₀ + j)) u) ^ 2 ∂(gaussianReal 0 1)
          ≤ ∏ j ∈ Finset.range k, Real.exp ((lam (N₀ + j) - 1) ^ 2) :=
            prod_le_prod_of_nonneg (Finset.range k)
              (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
              (fun j _ ↦ (integral_sq_gaussianLikelihoodRatio_le_one_add
                (htail_sq_bnd j)).trans
                  (by linarith [Real.add_one_le_exp ((lam (N₀ + j) - 1) ^ 2)]))
        _ = Real.exp (∑ j ∈ Finset.range k, (lam (N₀ + j) - 1) ^ 2) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' j : ℕ, (lam (N₀ + j) - 1) ^ 2) :=
            Real.exp_le_exp.2 (hsum_shift.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
    have hv_cauchy : CauchySeq v :=
      (tendsto_atTop_ciSup hv_mono ⟨_, Set.forall_mem_range.2 hv_bdd⟩).cauchySeq
    have hM_cross {j k : ℕ} (hjk : j ≤ k) : ∫ x, M j x * M k x ∂P_mid = v j := by
      let tail : (ℕ → ℝ) → ℝ := fun x ↦
        ∏ m ∈ Finset.Ico j k, gaussianLikelihoodRatio (lam (N₀ + m)) (x (N₀ + m))
      have hsplit (x : ℕ → ℝ) : M j x * M k x = (M j x) ^ 2 * tail x := by
        dsimp [M, tail]
        rw [← Finset.prod_range_mul_prod_Ico
          (fun m ↦ gaussianLikelihoodRatio (lam (N₀ + m)) (x (N₀ + m))) hjk]; ring
      simp_rw [hsplit]
      let S₁ : Set ℕ := {n : ℕ | n < N₀ + j}; let S₂ : Set ℕ := {n : ℕ | N₀ + j ≤ n}
      have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.2 fun n h1 h2 ↦ Nat.not_lt.2 h2 h1
      let φ₁ : (S₁ → ℝ) → ℝ := fun u ↦
        (∏ m : Finset.range j, gaussianLikelihoodRatio (lam (N₀ + m.val))
          (u ⟨N₀ + m.val,
            Set.mem_ofPred.2 (Nat.add_lt_add_left (Finset.mem_range.1 m.property) N₀)⟩)) ^ 2
      let φ₂ : (S₂ → ℝ) → ℝ := fun w ↦
        ∏ m : Finset.Ico j k, gaussianLikelihoodRatio (lam (N₀ + m.val))
          (w ⟨N₀ + m.val,
            Set.mem_ofPred.2 (Nat.add_le_add_left (Finset.mem_Ico.1 m.property).1 N₀)⟩)
      have hφ₁ : Measurable φ₁ :=
        (Finset.measurable_prod Finset.univ fun (m : Finset.range j) _ ↦
          (measurable_gaussianLikelihoodRatio (lam (N₀ + m.val))).comp
            (measurable_pi_apply _)).pow_const 2
      have hφ₂ : Measurable φ₂ :=
        Finset.measurable_prod Finset.univ fun (m : Finset.Ico j k) _ ↦
          (measurable_gaussianLikelihoodRatio (lam (N₀ + m.val))).comp
            (measurable_pi_apply _)
      have hind_prod : IndepFun (fun x : ℕ → ℝ ↦ (M j x) ^ 2) tail P_mid :=
        ((TauCeti.Probability.indepFun_domRestrict_infinitePi γ_mid hdisj12).comp
          hφ₁ hφ₂).congr
          (ae_of_all _ fun x ↦ by
            dsimp [Function.comp_apply, φ₁, M, S₁, Set.domRestrict]
            rw [← Finset.prod_attach (Finset.range j)
              (fun m ↦ gaussianLikelihoodRatio (lam (N₀ + m)) (x (N₀ + m)))])
          (ae_of_all _ fun x ↦ by
            dsimp [Function.comp_apply, φ₂, tail, S₂, Set.domRestrict]
            rw [← Finset.prod_attach (Finset.Ico j k)
              (fun m ↦ gaussianLikelihoodRatio (lam (N₀ + m)) (x (N₀ + m)))])
      let g_tail : ℕ → ℝ → ℝ := fun n u ↦ if N₀ ≤ n then gaussianLikelihoodRatio (lam n) u else 1
      have hg_meas (n : ℕ) : Measurable (g_tail n) := by
        dsimp [g_tail]; split_ifs
        · exact measurable_gaussianLikelihoodRatio (lam n)
        · exact measurable_const
      have hg_int (n : ℕ) : Integrable (g_tail n) (γ_mid n) := by
        dsimp [g_tail]; split_ifs with hn
        · have hγ : γ_mid n = gaussianReal 0 1 := by
            dsimp [γ_mid, γ₀]; exact ite_eq_right (Nat.not_lt.2 hn)
          rw [hγ]; exact integrable_gaussianLikelihoodRatio (hlam n)
        · exact integrable_const 1
      have htail_eq : tail = fun x ↦ ∏ n ∈ (Finset.Ico j k).image (N₀ + ·), g_tail n (x n) := by
        ext x; dsimp [tail, g_tail]
        rw [Finset.prod_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
        exact Finset.prod_congr rfl fun m _ ↦ (ite_eq_left (Nat.le_add_right N₀ m)).symm
      have htail_int : Integrable tail P_mid :=
        htail_eq ▸ integrable_finset_prod_infinitePi γ_mid hg_meas hg_int _
      rw [hind_prod.integral_fun_mul_eq_mul_integral
        (hM_int_sq j).aestronglyMeasurable htail_int.aestronglyMeasurable, htail_eq,
        integral_finset_prod_infinitePi γ_mid hg_meas hg_int,
        Finset.prod_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab),
        Finset.prod_eq_one fun m _ ↦ by
          have hgeq : g_tail (N₀ + m) = gaussianLikelihoodRatio (lam (N₀ + m)) := by
            ext u; dsimp [g_tail]; exact ite_eq_left (Nat.le_add_right N₀ m)
          rw [hmid_tail m, hgeq, integral_gaussianLikelihoodRatio_eq_one (hlam (N₀ + m))], mul_one]
    obtain ⟨R, hR_meas, hR_nonneg, hR_int, hint_tendsto⟩ :=
      exists_nonneg_density_of_l2_martingale P_mid M (fun k ↦ (hM_cont k).measurable)
        hM_nonneg hM_memLp v (fun _ ↦ rfl) hv_mono hv_cauchy hM_cross
    have hM_int1 (k : ℕ) : Integrable (M k) P_mid :=
      memLp_one_iff_integrable.1 ((hM_memLp k).mono_exponent (by norm_num))
    have hbox_eq : ∀ (s : Finset ℕ) (t : ℕ → Set ℝ), (∀ i, MeasurableSet (t i)) →
        (P_mid.withDensity fun x ↦ ENNReal.ofReal (R x)) (Set.pi s t) = ∏ i ∈ s, γ₁ i (t i) := by
      intro s t ht
      let B : Set (ℕ → ℝ) := Set.pi s t
      have hB_meas : MeasurableSet B := MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
      let K_box : ℕ := s.sup id + 1
      have hconst (k : ℕ) (hk : K_box ≤ k) :
          ∫ x in B, M k x ∂P_mid = (∏ i ∈ s, γ₁ i (t i)).toReal := by
        let I : Finset ℕ := Finset.range (N₀ + k)
        have hsI : ∀ i ∈ s, i ∈ I := fun i hi ↦
          Finset.mem_range.2 (by
            have hle := Finset.le_sup (f := id) hi
            dsimp only [id, K_box] at hle hk; omega)
        let B_I : Set (I → ℝ) := Set.pi {i : I | i.val ∈ s} (fun i ↦ t i.val)
        have hBI_meas : MeasurableSet B_I :=
          MeasurableSet.pi (Set.to_countable _) fun i _ ↦ ht i.val
        have hB_pre : B = I.restrict ⁻¹' B_I := by
          ext x
          simp only [B, B_I, Set.mem_pi, Set.mem_preimage, Finset.restrict, Set.mem_ofPred_eq]
          exact ⟨fun h i hi ↦ h i.val hi, fun h i hi ↦ h ⟨i, hsI i hi⟩ hi⟩
        let w_I : (I → ℝ) → ℝ := fun y ↦ ∏ j : Finset.range k,
          gaussianLikelihoodRatio (lam (N₀ + j.val))
            (y ⟨N₀ + j.val, Finset.mem_range.2 (by have := Finset.mem_range.1 j.property; omega)⟩)
        have hwI_cont : Continuous w_I := continuous_prod_finset _ fun j _ ↦
          (continuous_gaussianLikelihoodRatio (lam (N₀ + j.val))).comp (continuous_apply _)
        have hwI_nonneg (y : I → ℝ) : 0 ≤ w_I y :=
          Finset.prod_nonneg fun j _ ↦ (gaussianLikelihoodRatio_pos (hlam (N₀ + j.val)) _).le
        have hMk_comp : M k = w_I ∘ I.restrict := by
          ext x; dsimp [M, w_I, Finset.restrict]
          rw [← Finset.prod_attach (Finset.range k)
            (fun j ↦ gaussianLikelihoodRatio (lam (N₀ + j)) (x (N₀ + j)))]
        have hset_int :
            ∫ x in B, M k x ∂P_mid = ∫ y in B_I, w_I y ∂(Measure.pi fun i : I ↦ γ_mid i.val) := by
          rw [hB_pre, hMk_comp]; dsimp only [Function.comp_apply]
          rw [← Measure.infinitePi_map_restrict γ_mid,
            setIntegral_map hBI_meas hwI_cont.aestronglyMeasurable
              (Finset.measurable_restrict I).aemeasurable]
        have hpi_eq :
            (Measure.pi fun i : I ↦ γ_mid i.val).withDensity (fun y ↦ ENNReal.ofReal (w_I y)) =
              Measure.pi fun i : I ↦ γ₁ i.val := by
          let d_I : I → ℝ → ℝ≥0∞ := fun i u ↦
            ENNReal.ofReal (if N₀ ≤ i.val then gaussianLikelihoodRatio (lam i.val) u else 1)
          have hdens_eq (i : I) : γ₁ i.val = (γ_mid i.val).withDensity (d_I i) := by
            dsimp only [d_I]; by_cases hi : N₀ ≤ i.val
            · simp only [ite_eq_left hi]
              have hγ : γ_mid i.val = gaussianReal 0 1 := by
                dsimp [γ_mid, γ₀]; exact ite_eq_right (Nat.not_lt.2 hi)
              rw [hγ]; exact gaussianReal_zero_eq_withDensity_gaussianReal_one (hlam i.val)
            · simp only [ite_eq_right hi, ENNReal.ofReal_one]
              rw [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
              dsimp [γ_mid]; exact (ite_eq_left (Nat.lt_of_not_ge hi)).symm
          have hd_meas (i : I) : Measurable (d_I i) := by
            dsimp only [d_I]; split_ifs
            · exact (measurable_gaussianLikelihoodRatio (lam i.val)).ennreal_ofReal
            · exact measurable_const
          rw [show (fun i : I ↦ γ₁ i.val) = _ from funext hdens_eq,
            TauCeti.pi_withDensity (fun i : I ↦ γ_mid i.val) hd_meas]
          refine withDensity_congr_ae (.of_forall fun y ↦ ?_); dsimp only [w_I, d_I]
          rw [ENNReal.ofReal_prod_of_nonneg
            (fun (j : Finset.range k) _ ↦ (gaussianLikelihoodRatio_pos (hlam (N₀ + j.val)) _).le),
            ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : I ↦ N₀ ≤ i.val),
            Finset.prod_eq_one (s := Finset.univ.filter fun i : I ↦ ¬ N₀ ≤ i.val) fun i hi ↦ by
              rw [ite_eq_right (Finset.mem_filter.1 hi).2, ENNReal.ofReal_one], mul_one]
          refine Finset.prod_bij
            (fun (j : Finset.range k) _ ↦
              (⟨N₀ + j.val, Finset.mem_range.2 <| by
                have := Finset.mem_range.1 j.property; omega⟩ : I))
            (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right N₀ j.val⟩)
            (fun a _ b _ hab ↦ Subtype.ext (Nat.add_left_cancel (congrArg Subtype.val hab)))
            (fun i hi ↦ by
              have hge : N₀ ≤ i.val := (Finset.mem_filter.1 hi).2
              have hlt : i.val < N₀ + k := Finset.mem_range.1 i.property
              refine ⟨⟨i.val -
                N₀, Finset.mem_range.2 (by omega)⟩, Finset.mem_univ _, Subtype.ext ?_⟩
              dsimp only; omega)
            (fun j _ ↦ by rw [ite_eq_left (Nat.le_add_right N₀ j.val)])
        have hwI_int : Integrable w_I (Measure.pi fun i : I ↦ γ_mid i.val) := by
          rw [← Measure.infinitePi_map_restrict γ_mid]
          exact (integrable_map_measure hwI_cont.aestronglyMeasurable
            (Finset.measurable_restrict I).aemeasurable).2 (hMk_comp ▸ hM_int1 k)
        have hlint_eq :
            ENNReal.ofReal (∫ x in B, M k x ∂P_mid) = (Measure.pi fun i : I ↦ γ₁ i.val) B_I := by
          rw [hset_int, ofReal_integral_eq_lintegral_ofReal hwI_int.integrableOn
            (ae_of_all _ hwI_nonneg), ← withDensity_apply _ hBI_meas, hpi_eq]
        rw [← ENNReal.ofReal_toReal
          (measure_ne_top (Measure.pi fun i : I ↦ γ₁ i.val) B_I)] at hlint_eq
        rw [(ENNReal.ofReal_eq_ofReal_iff
          (setIntegral_nonneg hB_meas fun x _ ↦ hM_nonneg k x) ENNReal.toReal_nonneg).1 hlint_eq]
        congr 1
        have hBI_univ : B_I = Set.univ.pi fun i : I ↦ if i.val ∈ s then t i.val else Set.univ := by
          ext y; simp [B_I, Set.pi]
        rw [hBI_univ, Measure.pi_pi,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : I ↦ i.val ∈ s),
          Finset.prod_eq_one (s := Finset.univ.filter fun i : I ↦ ¬ i.val ∈ s) fun i hi ↦ by
            simp [(Finset.mem_filter.1 hi).2], mul_one]
        refine Finset.prod_bij (fun (i : I) _ ↦ i.val)
          (fun i hi ↦ (Finset.mem_filter.1 hi).2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun n hn ↦ ⟨⟨n, hsI n hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩, rfl⟩)
          (fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2])
      have hint_eq : ∫ x in B, R x ∂P_mid = (∏ i ∈ s, γ₁ i (t i)).toReal :=
        tendsto_nhds_unique (hint_tendsto s t ht)
          (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K_box, fun k hk ↦ (hconst k hk).symm⟩))
      rw [withDensity_apply _ hB_meas, ← ofReal_integral_eq_lintegral_ofReal
        hR_int.integrableOn (ae_of_all _ hR_nonneg), hint_eq, ENNReal.ofReal_toReal]
      exact ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _
    have hbox_eq' : ∀ (s : Finset ℕ) (t : ℕ → Set ℝ), (∀ i ∈ s, MeasurableSet (t i)) →
        (P_mid.withDensity fun x ↦ ENNReal.ofReal (R x)) (Set.pi s t) = ∏ i ∈ s, γ₁ i (t i) := by
      intro s t ht
      let t' : ℕ → Set ℝ := fun i ↦ if i ∈ s then t i else Set.univ
      have ht' : ∀ i, MeasurableSet (t' i) := fun i ↦ by
        dsimp only [t']; split_ifs with hi; exacts [ht i hi, MeasurableSet.univ]
      have hpi : Set.pi (↑s) t = Set.pi (↑s) t' :=
        Set.pi_congr rfl fun i hi ↦ (ite_eq_left (Finset.mem_coe.mp hi)).symm
      rw [hpi, hbox_eq s t' ht']
      exact Finset.prod_congr rfl fun i hi ↦ congrArg _ (ite_eq_left hi)
    dsimp only [P₁]
    rw [(Measure.eq_infinitePi γ₁ hbox_eq').symm]; exact withDensity_absolutelyContinuous _ _
  exact hP₁_ac_mid.trans hmid_eq_P₀.1

/-- **Gaussian Kakutani equivalence theorem.** For strictly positive variances `0 < lam n`, if
`Summable (fun n ↦ (lam n - 1) ^ 2)`, then the infinite product measures
`Measure.infinitePi (fun n ↦ gaussianReal 0 (NNReal.mk (lam n) _))` and
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` are equivalent (`MeasureEquiv`). -/
theorem infinitePi_gaussianReal_measureEquiv_of_summable {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) (hsum : Summable fun n ↦ (lam n - 1) ^ 2) :
    MeasureEquiv
      (Measure.infinitePi fun n : ℕ ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le))
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let γ₁ : ℕ → Measure ℝ := fun n ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le)
  let γ₀ : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi γ₁
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi γ₀
  refine ⟨infinitePi_gaussianReal_absolutelyContinuous_of_summable hlam hsum, ?_⟩
  let c : ℕ → ℝ := fun n ↦ (√(lam n))⁻¹
  let e : (ℕ → ℝ) ≃ᵐ (ℕ → ℝ) := MeasurableEquiv.piCongrRight fun n ↦
    (Homeomorph.mulLeft₀ (c n) (inv_ne_zero (Real.sqrt_pos.2 (hlam n)).ne')).toMeasurableEquiv
  have hinf_congr {f g : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (f n)]
      [∀ n, IsProbabilityMeasure (g n)] (h : ∀ n, f n = g n) :
      Measure.infinitePi f = Measure.infinitePi g := by
    have hfun : f = g := funext h; subst hfun; rfl
  have he_fun : (e : (ℕ → ℝ) → (ℕ → ℝ)) = fun x n ↦ c n * x n := rfl
  have hmap_P₁ : P₁.map e = P₀ := by
    rw [he_fun, Measure.infinitePi_map_pi γ₁ fun n ↦ measurable_const_mul (c n)]
    refine hinf_congr fun n ↦ ?_
    rw [gaussianReal_map_const_mul]; simp only [mul_zero]; dsimp only [γ₀]; congr 1; apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c, inv_pow, Real.sq_sqrt (hlam n).le]
    field_simp [(hlam n).ne']
  let γ_inv : ℕ → Measure ℝ := fun n ↦
    gaussianReal 0 (NNReal.mk (lam n)⁻¹ (inv_nonneg.2 (hlam n).le))
  have hmap_P₀ : P₀.map e = Measure.infinitePi γ_inv := by
    rw [he_fun, Measure.infinitePi_map_pi γ₀ fun n ↦ measurable_const_mul (c n)]
    refine hinf_congr fun n ↦ ?_
    rw [gaussianReal_map_const_mul]; simp only [mul_zero]; dsimp only [γ_inv]; congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mk, mul_one, c, inv_pow, Real.sq_sqrt (hlam n).le]
  have hsum_inv : Summable fun n : ℕ ↦ ((lam n)⁻¹ - 1) ^ 2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hsum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    refine (summable_nat_add_iff N).1
      (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (((summable_nat_add_iff N).2 hsum).mul_left 4))
    have hbnd : (lam (k + N) - 1) ^ 2 ≤ 1 / 4 := hN (k + N) (Nat.le_add_left N k)
    have hlo : 1 / 2 ≤ lam (k + N) := by nlinarith
    have hpos := hlam (k + N)
    rw [show ((lam (k + N))⁻¹ - 1) ^ 2 = (lam (k + N) - 1) ^ 2 / (lam (k + N)) ^ 2 by
          field_simp [hpos.ne']; ring, div_le_iff₀ (sq_pos_of_pos hpos)]
    have : 1 ≤ 4 * lam (k + N) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (lam (k + N) - 1)]
  have hac_inv : P₀.map e ≪ P₁.map e := by
    rw [hmap_P₀, hmap_P₁]
    exact infinitePi_gaussianReal_absolutelyContinuous_of_summable
      (fun n ↦ inv_pos.2 (hlam n)) hsum_inv
  intro s hs
  have h1 : P₀.map e (e '' s) = 0 :=
    hac_inv (by rwa [e.measurableEmbedding.map_apply, e.injective.preimage_image])
  rwa [e.measurableEmbedding.map_apply, e.injective.preimage_image] at h1

/-- **Gaussian Kakutani dichotomy.** For strictly positive variances `0 < lam n`, the infinite
product measures `Measure.infinitePi (fun n ↦ gaussianReal 0 (NNReal.mk (lam n) _))` and
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` are equivalent (`MeasureEquiv`) if and only if
`Summable (fun n ↦ (lam n - 1) ^ 2)`, and mutually singular otherwise. -/
theorem infinitePi_gaussianReal_measureEquiv_iff_summable {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) :
    MeasureEquiv
        (Measure.infinitePi fun n : ℕ ↦ gaussianReal 0 (NNReal.mk (lam n) (hlam n).le))
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) ↔
      Summable fun n ↦ (lam n - 1) ^ 2 := by
  refine ⟨fun heq ↦ ?_, infinitePi_gaussianReal_measureEquiv_of_summable hlam⟩
  by_contra hnsum
  exact heq.not_mutuallySingular (IsProbabilityMeasure.ne_zero _)
    (infinitePi_gaussianReal_mutuallySingular_of_not_summable hlam hnsum)

end GaussianKakutani

end ProbabilityTheory

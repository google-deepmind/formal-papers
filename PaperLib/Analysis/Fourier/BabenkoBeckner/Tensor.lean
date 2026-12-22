/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BabenkoBeckner.SharpBound

import PaperLib.Analysis.Fourier.BecknerHardy.Beckner
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multidimensional Sharp Hausdorff–Young Inequality and Gaussian Extremizer

This module provides the multidimensional `babenkoBecknerConst` and `gaussianPiInnerProduct`
specializations of Beckner's (1975) sharp Hausdorff–Young inequality and Gaussian saturation from
`PaperLib.Analysis.Fourier.BecknerHardy.Beckner` on every finite-dimensional real inner product
space `E`.

## Main declarations

* `MeasureTheory.norm_fourierTransformLp_euclidean_le_babenkoBeckner`:
  sharp bound on `Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))`.
* `MeasureTheory.norm_fourierTransformLp_le_babenkoBeckner`,
  `MeasureTheory.eLpNorm_fourierTransformLp_le_babenkoBeckner`:
  sharp Babenko–Beckner bounds on `fourierTransformLp E p hp₂` for `1 ≤ p ≤ 2`.
* `MeasureTheory.Integrable.eLpNorm_fourier_le_babenkoBeckner`,
  `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_babenkoBeckner_innerProductSpace`,
  `MeasureTheory.Integrable.rpow_integral_norm_fourier_le_of_holderConjugate`:
  sharp `eLpNorm` and `rpow` integral bounds for `L¹(E) ∩ Lᵖ(E)`.
* `MeasureTheory.gaussianPiInnerProduct`, `MeasureTheory.gaussianPiInnerProduct_def`,
  `MeasureTheory.gaussianPiInnerProduct_apply`, `MeasureTheory.gaussianPiInnerProduct_eq_ofReal`,
  `MeasureTheory.continuous_gaussianPiInnerProduct`,
  `MeasureTheory.integrable_gaussianPiInnerProduct`,
  `MeasureTheory.memLp_gaussianPiInnerProduct`,
  `MeasureTheory.fourier_gaussianPiInnerProduct`,
  `MeasureTheory.rpow_integral_norm_gaussianPiInnerProduct_eq`,
  `MeasureTheory.rpow_integral_norm_fourier_gaussianPiInnerProduct_eq`:
  the self-dual multidimensional Gaussian extremizer and its exact `Lʳ` and Fourier norms.
* `MeasureTheory.opNorm_fourierTransformLp_eq_babenkoBeckner`:
  exact operator norm `‖fourierTransformLp E p hp₂‖ = babenkoBecknerConst p.toReal ^ finrank ℝ E`.

## References

* Nicola Garofalo, Alessandra Lunardi, *Schrödinger semigroups and the Hörmander hypoellipticity
  condition*, arXiv:2406.04441 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set SchwartzMap
open scoped ENNReal NNReal BigOperators FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Multidimensional Sharp Hausdorff–Young Bounds on `E` -/

section MultidimBabenkoBeckner

private lemma conjExponent_data {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    p.conjExponent ≠ 0 ∧ p.conjExponent ≠ ∞ ∧
      p.conjExponent.toReal = p.toReal / (p.toReal - 1) := by
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hp_real_gt1 : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
  exact ⟨ENNReal.HolderConjugate.ne_zero p.conjExponent p,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).mpr hp1).ne,
    (Real.holderConjugate_iff_eq_conjExponent hp_real_gt1).mp (hpq.toReal hp_real_gt1)⟩

private lemma lp_norm_eq_rpow_integral {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    (u : Lp ℂ q μ) {g : E → ℂ} (hgu : (u : E → ℂ) =ᵐ[μ] g) :
    ‖u‖ = (∫ x : E, ‖g x‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpow := Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top u
  rw [integral_congr_ae (hgu.mono fun x hx ↦ by rw [hx])] at hpow
  have hrp := congrArg (fun x : ℝ ↦ x ^ (1 / q.toReal)) hpow
  rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hqr.ne', Real.rpow_one] at hrp
  exact hrp.symm

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality on `L^p(E)`**: for every
finite-dimensional real inner product space `E`, `1 ≤ p ≤ 2`, and `f ∈ L^p(E, ℂ)`,
`‖fourierTransformLp E p hp₂ f‖ ≤ babenkoBecknerConst p.toReal ^ Module.finrank ℝ E * ‖f‖`. -/
theorem norm_fourierTransformLp_le_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure E)) :
    ‖fourierTransformLp E p hp₂ f‖ ≤ babenkoBecknerConst p.toReal ^ Module.finrank ℝ E * ‖f‖ := by
  refine (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  simpa only [becknerConst_eq_babenkoBecknerConst] using
    norm_fourierTransformLp_le_beckner (E := E) hp₂

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality on `L^p(ℝ^d)`**: for every
`d : ℕ`, `1 ≤ p ≤ 2`, and `f ∈ L^p(EuclideanSpace ℝ (Fin d), ℂ)`,
`‖fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ f‖ ≤ babenkoBecknerConst p.toReal ^ d * ‖f‖`.
-/
theorem norm_fourierTransformLp_euclidean_le_babenkoBeckner (d : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖fourierTransformLp (EuclideanSpace ℝ (Fin d)) p hp₂ f‖ ≤
      babenkoBecknerConst p.toReal ^ d * ‖f‖ := by
  simpa only [finrank_euclideanSpace_fin] using norm_fourierTransformLp_le_babenkoBeckner hp₂ f

/-- **Extended `eLpNorm` form of Beckner's Sharp Multidimensional Hausdorff–Young Inequality on
`L^p(E)`**: for `1 ≤ p ≤ 2` and `f ∈ L^p(E, ℂ)`,
`eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (...) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_le_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure E)) :
    eLpNorm (fourierTransformLp E p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (babenkoBecknerConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume := by
  simpa only [becknerConst_eq_babenkoBecknerConst] using
    eLpNorm_fourierTransformLp_le_beckner hp₂ f

/-- **Sharp `eLpNorm` Hausdorff–Young Inequality on `L¹(E) ∩ L^p(E)`**: for every `1 ≤ p ≤ 2` and
`f ∈ L¹(E, ℂ)`, `eLpNorm (𝓕 f) p.conjExponent volume` is bounded by
`ENNReal.ofReal (babenkoBecknerConst p.toReal ^ finrank ℝ E) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_le_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf₁ : Integrable f volume) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (babenkoBecknerConst p.toReal ^ Module.finrank ℝ E) * eLpNorm f p volume := by
  simpa only [becknerConst_eq_babenkoBecknerConst] using
    hf₁.eLpNorm_fourier_le_beckner hp₁ hp₂

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality on `L¹(E) ∩ L^p(E)`**:
for `1 < p ≤ 2` and `f ∈ L¹(E, ℂ) ∩ L^p(E, ℂ)`, the `L^{p'}` norm of `𝓕 f` is bounded by
`babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p)`. -/
theorem Integrable.rpow_integral_norm_fourier_le_babenkoBeckner_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f : E → ℂ} (hf₁ : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∫ ξ : E, ‖𝓕 f ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set pe : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pe) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hpe_gt1 : 1 < pe := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hpe2 : pe ≤ 2 := ENNReal.ofReal_le_ofNat.mpr hp2
  obtain ⟨hq_pos, hq_top, hq_real⟩ := conjExponent_data hpe_gt1 ENNReal.ofReal_ne_top
  have : Fact (1 ≤ pe.conjExponent) := ⟨ENNReal.HolderConjugate.one_le pe.conjExponent pe⟩
  have hbound := norm_fourierTransformLp_le_babenkoBeckner hpe2 (hfp.toLp f)
  rwa [lp_norm_eq_rpow_integral hq_pos hq_top _ (fourierTransformLp_eq_fourier_ae hpe2 hf₁ hfp),
    lp_norm_eq_rpow_integral (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top _ hfp.coeFn_toLp, hq_real, ENNReal.toReal_ofReal hp0.le] at hbound

/-- **Beckner's Sharp Multidimensional Hausdorff–Young Inequality (`HolderConjugate` form)**:
for `1 < p ≤ 2`, `p.HolderConjugate q`, and `f ∈ L¹(E, ℂ) ∩ L^p(E, ℂ)`,
`(∫ ξ : E, ‖𝓕 f ξ‖ ^ q) ^ (1 / q) ≤`
`babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p)`. -/
theorem Integrable.rpow_integral_norm_fourier_le_of_holderConjugate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) {f : E → ℂ} (hf₁ : Integrable f volume)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∫ ξ : E, ‖𝓕 f ξ‖ ^ q) ^ (1 / q) ≤
      babenkoBecknerConst p ^ Module.finrank ℝ E * (∫ x : E, ‖f x‖ ^ p) ^ (1 / p) := by
  have hq : q = p / (p - 1) := (Real.holderConjugate_iff_eq_conjExponent hp1).mp hpq
  rw [hq]
  exact hf₁.rpow_integral_norm_fourier_le_babenkoBeckner_innerProductSpace hp1 hp2 hfp

end MultidimBabenkoBeckner

/-! ### Section 2: Multidimensional Self-Dual Gaussian Extremizer and Exact Operator Norm -/

section GaussianExtremizer

/-- The normalized self-dual Gaussian $x \mapsto e^{-\pi \|x\|^2}$ on a seminormed additive group
`E`. -/
@[expose]
def gaussianPiInnerProduct {E : Type*} [SeminormedAddCommGroup E] (x : E) : ℂ :=
  Complex.exp (-(Real.pi * ‖x‖ ^ 2 : ℝ))

/-- Definitional unfolding of `MeasureTheory.gaussianPiInnerProduct` as a function. -/
theorem gaussianPiInnerProduct_def {E : Type*} [SeminormedAddCommGroup E] :
    (gaussianPiInnerProduct : E → ℂ) = fun x ↦ Complex.exp (-(Real.pi * ‖x‖ ^ 2 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.gaussianPiInnerProduct`. -/
theorem gaussianPiInnerProduct_apply {E : Type*} [SeminormedAddCommGroup E]
    (x : E) : gaussianPiInnerProduct x = Complex.exp (-(Real.pi * ‖x‖ ^ 2 : ℝ)) :=
  rfl

/-- Real-exponential representation of `MeasureTheory.gaussianPiInnerProduct`. -/
theorem gaussianPiInnerProduct_eq_ofReal {E : Type*}
    [SeminormedAddCommGroup E] (x : E) :
    gaussianPiInnerProduct x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) := by
  rw [gaussianPiInnerProduct_apply, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Continuity of `MeasureTheory.gaussianPiInnerProduct`. -/
@[fun_prop]
theorem continuous_gaussianPiInnerProduct {E : Type*}
    [SeminormedAddCommGroup E] :
    Continuous (gaussianPiInnerProduct : E → ℂ) := by
  rw [gaussianPiInnerProduct_def]
  fun_prop

/-- Integrability of `MeasureTheory.gaussianPiInnerProduct` on any finite-dimensional real inner
product space. -/
theorem integrable_gaussianPiInnerProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Integrable (gaussianPiInnerProduct : E → ℂ) volume := by
  have hg : (gaussianPiInnerProduct : E → ℂ) =
      (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos : E → ℂ) := by
    ext x
    rw [gaussianPiInnerProduct_apply, SchwartzMap.gaussian_apply]
    congr 1
    push_cast
    ring
  rw [hg]
  exact (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos).integrable

/-- `L^p` membership of `MeasureTheory.gaussianPiInnerProduct` for every nonzero `p : ℝ≥0∞`. -/
theorem memLp_gaussianPiInnerProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp (gaussianPiInnerProduct : E → ℂ) p volume := by
  have hg : (gaussianPiInnerProduct : E → ℂ) =
      (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos : E → ℂ) := by
    ext x
    rw [gaussianPiInnerProduct_apply, SchwartzMap.gaussian_apply]
    congr 1
    push_cast
    ring
  rw [hg]
  exact (SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) Real.pi_pos).memLp p hp volume

/-- Self-duality of `MeasureTheory.gaussianPiInnerProduct` under the Fourier transform on any
finite-dimensional real inner product space `E`:
`𝓕 (gaussianPiInnerProduct : E → ℂ) = gaussianPiInnerProduct`. -/
@[simp, grind =]
theorem fourier_gaussianPiInnerProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    𝓕 (gaussianPiInnerProduct : E → ℂ) = gaussianPiInnerProduct := by
  ext w
  have hb : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  have hg := fourier_gaussian_innerProductSpace (V := E) hb w
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (fun v : E ↦ Complex.exp (-(Real.pi : ℂ) * ‖v‖ ^ 2)) =
      (gaussianPiInnerProduct : E → ℂ) from funext fun v ↦ by
    rw [gaussianPiInnerProduct_apply]; congr 1; push_cast; ring] at hg
  rw [hg, div_self hpi, Complex.one_cpow, one_mul]
  rw [gaussianPiInnerProduct_apply]
  congr 1
  push_cast
  field_simp [hpi]

/-- Exact $L^r(E)$ norm of `gaussianPiInnerProduct` for `r > 0`:
`(∫ x : E, ‖gaussianPiInnerProduct x‖ ^ r) ^ (1 / r) = r ^ (-(Module.finrank ℝ E : ℝ) / (2 * r))`.
-/
theorem rpow_integral_norm_gaussianPiInnerProduct_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 < r) :
    (∫ x : E, ‖gaussianPiInnerProduct x‖ ^ r) ^ (1 / r) =
      r ^ (-(Module.finrank ℝ E : ℝ) / (2 * r)) := by
  have hint : ∫ x : E, ‖gaussianPiInnerProduct x‖ ^ r =
      r ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [show (fun x : E ↦ ‖gaussianPiInnerProduct x‖ ^ r) =
        fun x ↦ Real.exp (-(r * Real.pi) * ‖x‖ ^ 2) from funext fun x ↦ by
      rw [gaussianPiInnerProduct_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 1
      ring]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := r * Real.pi)
        (mul_pos hr Real.pi_pos),
      show Real.pi / (r * Real.pi) = r⁻¹ by field_simp [Real.pi_ne_zero],
      ← Real.rpow_neg_one, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hint, ← Real.rpow_mul hr.le]
  congr 1
  ring

/-- **Multidimensional Gaussian Extremizer**: for every finite-dimensional real inner
product space `E` and `1 < p`, `gaussianPiInnerProduct` attains equality in Beckner's sharp
Hausdorff–Young inequality with strictly positive `L^p(E)` norm. -/
theorem rpow_integral_norm_fourier_gaussianPiInnerProduct_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp1 : 1 < p) :
    (∫ ξ : E, ‖𝓕 (gaussianPiInnerProduct : E → ℂ) ξ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) =
        babenkoBecknerConst p ^ Module.finrank ℝ E *
          (∫ x : E, ‖gaussianPiInnerProduct x‖ ^ p) ^ (1 / p) ∧
      0 < (∫ x : E, ‖gaussianPiInnerProduct x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos hp0 (sub_pos.mpr hp1)
  rw [fourier_gaussianPiInnerProduct, rpow_integral_norm_gaussianPiInnerProduct_eq hp'0,
    rpow_integral_norm_gaussianPiInnerProduct_eq hp0]
  refine ⟨?_, Real.rpow_pos_of_pos hp0 _⟩
  obtain ⟨h1d, _⟩ := rpow_integral_norm_fourier_gaussianPi_eq hp1
  rw [fourier_gaussianPi, rpow_integral_norm_gaussianPi_eq hp'0,
    rpow_integral_norm_gaussianPi_eq hp0] at h1d
  have hpow := congrArg (fun x : ℝ ↦ x ^ Module.finrank ℝ E) h1d
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp'0.le,
    ← Real.rpow_natCast (p ^ (-(1 / (2 * p)))), ← Real.rpow_mul hp0.le] at hpow
  simpa only [show -(1 / (2 * p')) * (Module.finrank ℝ E : ℝ) =
      -(Module.finrank ℝ E : ℝ) / (2 * p') by ring,
    show -(1 / (2 * p)) * (Module.finrank ℝ E : ℝ) =
      -(Module.finrank ℝ E : ℝ) / (2 * p) by ring] using hpow

/-- **Exact Operator Norm of `fourierTransformLp E p hp₂`**: for every finite-dimensional real inner
product space `E` and every `1 ≤ p ≤ 2`,
`‖fourierTransformLp E p hp₂‖ = babenkoBecknerConst p.toReal ^ Module.finrank ℝ E`. -/
theorem opNorm_fourierTransformLp_eq_babenkoBeckner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2) :
    ‖fourierTransformLp E p hp₂‖ = babenkoBecknerConst p.toReal ^ Module.finrank ℝ E := by
  simpa only [becknerConst_eq_babenkoBecknerConst] using
    norm_fourierTransformLp_eq_beckner (E := E) hp₂

end GaussianExtremizer

end MeasureTheory

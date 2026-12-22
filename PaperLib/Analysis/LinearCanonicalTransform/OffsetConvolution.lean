/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.Offset
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Convolution.Young
import Mathlib.Analysis.Fourier.Convolution

/-!
# Convolution and Product Theorems for the One-Dimensional OLCT

This module develops the chirp-weighted convolution and dual convolution operators for the
one-dimensional complex Offset Linear Canonical Transform (OLCT) on `L¹(ℝ, ℂ)` and
`Lp ℂ 2 (volume : Measure ℝ)`:

* **Forward OLCT convolution (`MeasureTheory.olctConv1D`)**: for `M : SL(2, ℝ)` with
  `M 0 1 ≠ 0` and offset `p : ℝ`,
  `olctConv1D M p f g t =`
  `lctNormConst (M 0 1) * exp(i (D p² - A t²) / (2B)) *`
  `∫ τ, f τ * g (t - τ) * exp(i A (τ² + (t - τ)²) / (2B))`.
  We prove `L¹ × L¹ → L¹` integrability, `L² × L¹ → L²` Young boundedness via
  `MeasureTheory.eLpNorm_convolution_le`, commutativity, the pointwise `L¹ × L¹` convolution
  theorem via `Real.fourier_mul_convolution_eq`, and the `L² × L¹` convolution theorem in
  `Lp ℂ 2 (volume : Measure ℝ)`.
* **Dual OLCT convolution (`MeasureTheory.olctDualConv1D`)**:
  `olctDualConv1D M p U V w =`
  `star (lctNormConst (M 0 1)) * exp(-i D p² / (2B)) *`
  `∫ ξ, U ξ * V (w - ξ) * exp(i D ξ (w - ξ) / B)`.
  For every `u, v ∈ L²(ℝ, ℂ)` and every `w : ℝ`, we prove the exact OLCT product theorem:
  `olct1D M p q (fun t ↦ u t * v t * exp(i (A t² + 2 p t) / (2B))) w =`
  `olctDualConv1D M p (olct1DLIE M p q (hu.toLp u)) (olct1DLIE M p q (hv.toLp v)) w`.

## Main declarations

* `MeasureTheory.olctConv1D`, `MeasureTheory.olctConv1D_def`, `MeasureTheory.olctConv1D_apply`,
  `MeasureTheory.olctConv1D_comm`, `MeasureTheory.integrable_olctConv1D`,
  `MeasureTheory.eLpNorm_olctConv1D_le`, `MeasureTheory.memLp_olctConv1D_two`:
  complex OLCT convolution, symmetry, `L¹` integrability, and `L² × L¹ → L²` Young bound.
* `MeasureTheory.olct1D_olctConv1D_of_integrable`, `MeasureTheory.coeFn_olct1DLIE_olctConv1D`:
  pointwise `L¹ × L¹` and almost-everywhere `L² × L¹` complex OLCT convolution theorems.
* `MeasureTheory.olctDualConv1D`, `MeasureTheory.olctDualConv1D_def`,
  `MeasureTheory.olctDualConv1D_apply`, `MeasureTheory.integrable_olctDualConv1D_integrand`,
  `MeasureTheory.olct1D_mul_chirp_eq_olctDualConv1D`,
  `MeasureTheory.olct1D_mul_chirp_eq_olctDualConv1D_of_integrable`:
  dual convolution, `L² × L²` integrability, and pointwise complex OLCT product theorem.

## References

* Mohammad Younus Bhat, Aamir Hamid Dar, *Quaternion Offset Linear Canonical Transform in One
  dimensional Setting*, arXiv:2110.15280 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix SchwartzMap
open scoped Convolution ENNReal FourierTransform InnerProductSpace MatrixGroups NNReal Real Topology

namespace MeasureTheory

/-! ### Complex OLCT convolution on `L¹(ℝ, ℂ)` and `Lp ℂ 2 volume` -/

section Convolution

private def preChirp (M : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t * Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)

private lemma aestronglyMeasurable_preChirp (M : SL(2, ℝ)) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (preChirp M f) volume :=
  hf.mul (Continuous.aestronglyMeasurable (by fun_prop))

private lemma integrable_preChirp (M : SL(2, ℝ)) {f : ℝ → ℂ} (hf : Integrable f volume) :
    Integrable (preChirp M f) volume :=
  hf.norm.mono' (aestronglyMeasurable_preChirp M hf.aestronglyMeasurable)
    (.of_forall fun t ↦ by
      rw [preChirp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma eLpNorm_preChirp (M : SL(2, ℝ)) (f : ℝ → ℂ) (r : ℝ≥0∞)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (preChirp M f) r volume = eLpNorm f r volume :=
  eLpNorm_congr_norm_ae (aestronglyMeasurable_preChirp M hf) hf
    (.of_forall fun t ↦ by rw [preChirp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma memLp_preChirp (M : SL(2, ℝ)) {f : ℝ → ℂ} {r : ℝ≥0∞} (hf : MemLp f r volume) :
    MemLp (preChirp M f) r volume :=
  hf.norm.mono' (aestronglyMeasurable_preChirp M hf.aestronglyMeasurable)
    (.of_forall fun t ↦ by rw [preChirp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma lp2_eq_of_schwartz'' {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) → Y}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ φ : 𝓢(ℝ, ℂ), T₁ (φ.toLp 2 volume) = T₂ (φ.toLp 2 volume))
    (f : Lp ℂ 2 (volume : Measure ℝ)) : T₁ f = T₂ f :=
  (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) heq

/-- Chirp-weighted convolution associated with the one-dimensional complex OLCT:
`olctConv1D M p f g t =`
`lctNormConst (M 0 1) * exp(i (M 1 1 * p² - M 0 0 * t²) / (2 * M 0 1)) *`
`∫ τ, f τ * g (t - τ) * exp(i M 0 0 * (τ² + (t - τ)²) / (2 * M 0 1))`. -/
def olctConv1D (M : SL(2, ℝ)) (p : ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  lctNormConst (M 0 1) *
    Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
    ∫ τ : ℝ, f τ * g (t - τ) *
      Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)

theorem olctConv1D_def (M : SL(2, ℝ)) (p : ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    olctConv1D M p f g t =
      lctNormConst (M 0 1) *
        Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        ∫ τ : ℝ, f τ * g (t - τ) *
          Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp, grind =]
theorem olctConv1D_apply (M : SL(2, ℝ)) (p : ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    olctConv1D M p f g t =
      lctNormConst (M 0 1) *
        Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        ∫ τ : ℝ, f τ * g (t - τ) *
          Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma olctConv1D_eq_chirp_convolution (M : SL(2, ℝ)) (p : ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    olctConv1D M p f g t =
      lctNormConst (M 0 1) *
        Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        (preChirp M f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g) t := by
  rw [olctConv1D_def]
  congr 1
  simp only [convolution_def, ContinuousLinearMap.mul_apply', preChirp]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  have hexp : Complex.exp (((M 0 0 * τ ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((M 0 0 * (t - τ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← hexp]; ring

theorem olctConv1D_congr_ae {M : SL(2, ℝ)} {p : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    olctConv1D M p f₁ g₁ =ᵐ[volume] olctConv1D M p f₂ g₂ := by
  have hf' : preChirp M f₁ =ᵐ[volume] preChirp M f₂ :=
    hf.mono fun τ hτ ↦ by simp only [preChirp, hτ]
  have hg' : preChirp M g₁ =ᵐ[volume] preChirp M g₂ :=
    hg.mono fun τ hτ ↦ by simp only [preChirp, hτ]
  have hc : (preChirp M f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g₁) =ᵐ[volume]
      (preChirp M f₂ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g₂) := by
    filter_upwards with t
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    have hqmp : QuasiMeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving
    filter_upwards [hf', hqmp.ae_eq_comp hg'] with τ h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2]
  filter_upwards [hc] with t ht
  rw [olctConv1D_eq_chirp_convolution, olctConv1D_eq_chirp_convolution, ht]

/-- Commutativity of `olctConv1D`: `olctConv1D M p f g t = olctConv1D M p g f t`. -/
theorem olctConv1D_comm (M : SL(2, ℝ)) (p : ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    olctConv1D M p f g t = olctConv1D M p g f t := by
  rw [olctConv1D_eq_chirp_convolution, olctConv1D_eq_chirp_convolution]
  congr 1
  have hflip : ContinuousLinearMap.mul ℂ ℂ = (ContinuousLinearMap.mul ℂ ℂ).flip :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm x y
  nth_rw 1 [hflip]
  rw [convolution_flip]

private lemma aestronglyMeasurable_olctConv1D (M : SL(2, ℝ)) (p : ℝ) {f g : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (olctConv1D M p f g) volume := by
  have heq : olctConv1D M p f g = fun t ↦ lctNormConst (M 0 1) *
      Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
      (preChirp M f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g) t :=
    funext (olctConv1D_eq_chirp_convolution M p f g)
  rw [heq]
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
    ((aestronglyMeasurable_preChirp M hf).convolution (ContinuousLinearMap.mul ℂ ℂ)
      (aestronglyMeasurable_preChirp M hg))

/-- For `f, g ∈ L¹(ℝ, ℂ)`, their OLCT convolution `olctConv1D M p f g` is integrable. -/
theorem integrable_olctConv1D (M : SL(2, ℝ)) (p : ℝ) {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (olctConv1D M p f g) volume := by
  have hconv : Integrable (preChirp M f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g)
      volume :=
    (integrable_preChirp M hf).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (integrable_preChirp M hg)
  refine (hconv.norm.const_mul ‖lctNormConst (M 0 1)‖).mono'
    (aestronglyMeasurable_olctConv1D M p hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [olctConv1D_eq_chirp_convolution, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Young's `L²` inequality for `olctConv1D`: for `f ∈ L²(ℝ, ℂ)` and `g ∈ L¹(ℝ, ℂ)`,
`eLpNorm (olctConv1D M p f g) 2 ≤ ‖lctNormConst (M 0 1)‖ₑ * eLpNorm g 1 * eLpNorm f 2`. -/
theorem eLpNorm_olctConv1D_le (M : SL(2, ℝ)) (p : ℝ) {f g : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (olctConv1D M p f g) 2 volume ≤
      ‖lctNormConst (M 0 1)‖ₑ * eLpNorm g 1 volume * eLpNorm f 2 volume := by
  have hpt : ∀ t : ℝ, ‖olctConv1D M p f g t‖ₑ ≤
      ‖lctNormConst (M 0 1)‖ₑ *
        ‖(preChirp M g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M f) t‖ₑ := fun t ↦ by
    have he1 : ‖Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) *
        Complex.I)‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    rw [olctConv1D_comm, olctConv1D_eq_chirp_convolution, eNorm_mul, eNorm_mul, he1, mul_one]
  have hyoung := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    (aestronglyMeasurable_preChirp M hg) (aestronglyMeasurable_preChirp M hf)
    (p := 2) (by norm_num)
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ = 1 := by
    have hnorm : ‖ContinuousLinearMap.mul ℂ ℂ‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
        rw [ContinuousLinearMap.mul_apply', norm_mul]
      · have h1 := (ContinuousLinearMap.mul ℂ ℂ).le_opNorm₂ (1 : ℂ) (1 : ℂ)
        simpa only [ContinuousLinearMap.mul_apply', mul_one, norm_one] using h1
    rw [← ofReal_norm, hnorm, ENNReal.ofReal_one]
  calc eLpNorm (olctConv1D M p f g) 2 volume
      ≤ ‖lctNormConst (M 0 1)‖ₑ *
          eLpNorm (preChirp M g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M f) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
          (aestronglyMeasurable_olctConv1D M p hf hg) (.of_forall hpt)
    _ ≤ ‖lctNormConst (M 0 1)‖ₑ *
          (‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (preChirp M g) 1 volume *
            eLpNorm (preChirp M f) 2 volume) := by gcongr
    _ = ‖lctNormConst (M 0 1)‖ₑ * eLpNorm g 1 volume * eLpNorm f 2 volume := by
        rw [hmul, one_mul, eLpNorm_preChirp M g 1 hg, eLpNorm_preChirp M f 2 hf, mul_assoc]

/-- The OLCT convolution of `f ∈ L²(ℝ, ℂ)` and `g ∈ L¹(ℝ, ℂ)` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_olctConv1D_two (M : SL(2, ℝ)) (p : ℝ) {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : Integrable g volume) :
    MemLp (olctConv1D M p f g) 2 volume := by
  rw [memLp_iff_eLpNorm_of_pos two_pos]
  exact (eLpNorm_olctConv1D_le M p hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top)
      hf.eLpNorm_lt_top)

private lemma ae_convolutionExistsAt_two_one {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : Integrable g volume) :
    ∀ᵐ t ∂volume, ConvolutionExistsAt f g t (ContinuousLinearMap.mul ℂ ℂ) volume := by
  let H : ℝ → ℝ≥0∞ := (fun τ ↦ ‖g τ‖ₑ) ⋆ₗ[volume] (fun τ ↦ ‖f τ‖ₑ)
  have hH_meas : AEMeasurable H volume :=
    aemeasurable_lconvolution hg.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm
  have hH_norm : eLpNorm H 2 volume < ⊤ := by
    refine (eLpNorm_lconvolution_le (p := 1) (r := 2) (q := 2) le_rfl (by norm_num)
      (by simp) hg.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm).trans_lt ?_
    rw [eLpNorm_eNorm g hg.aestronglyMeasurable, eLpNorm_eNorm f hf.aestronglyMeasurable]
    exact ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hH_meas.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at hH_norm
  have hH_int : ∫⁻ t : ℝ, ‖H t‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
    have hpow := ENNReal.rpow_lt_top_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hH_norm.ne
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at hpow
    exact hpow.ne
  have hH_ae : ∀ᵐ t ∂volume, H t < ⊤ := by
    filter_upwards [ae_lt_top' (hH_meas.eNorm.pow_const 2) hH_int] with t ht
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, eNorm_eq_self, ENNReal.top_rpow_of_pos two_pos] at ht
    exact ht.false
  filter_upwards [hH_ae] with t ht
  have hswap : ConvolutionExistsAt g f t (ContinuousLinearMap.mul ℂ ℂ).flip volume := by
    rw [ConvolutionExistsAt]
    refine ⟨((ContinuousLinearMap.mul ℂ ℂ).flip.aestronglyMeasurable_comp₂
      hg.aestronglyMeasurable (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (volume.measurePreserving_sub_left t).quasiMeasurePreserving)), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ ht
    dsimp only [H, lconvolution_def]
    refine lintegral_mono fun τ ↦ ?_
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', ofReal_norm, eNorm_mul,
      neg_add_eq_sub, mul_comm]
  exact convolutionExistsAt_flip.mp hswap

private lemma olct1D_eq_fourier_shifted_chirp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (h : ℝ → ℂ) (w : ℝ) :
    olct1D M p q h w =
      lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
        Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
          M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        𝓕 (fun t : ℝ ↦
            Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
              h t)
          ((2 * π)⁻¹ • (w / M 0 1)) := by
  rw [olct1D_def, Real.fourier_eq']
  simp only [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [olctKernel1D_eq_exp M hb, lctNormConst_eq hb]
  have hexp_w : Complex.exp ((((M 0 0 * t ^ 2 - 2 * t * (w - p) -
        2 * w * (M 1 1 * p - M 0 1 * q) + M 1 1 * (w ^ 2 + p ^ 2)) / (2 * M 0 1) : ℝ) : ℂ) *
        Complex.I) =
      Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) + M 1 1 * p ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-2 * π * ((2 * π)⁻¹ * (w / M 0 1) * t) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hbC : (M 0 1 : ℂ) ≠ 0 := by exact_mod_cast hb
    push_cast; field_simp [hpi, hbC]; ring
  rw [RCLike.inner_apply, conj_trivial, hexp_w]
  ring

/-- **Pointwise complex OLCT convolution theorem** on `L¹(ℝ, ℂ) × L¹(ℝ, ℂ)`:
for `M 0 1 ≠ 0` and all `w : ℝ`,
`olct1D M p q (olctConv1D M p f g) w =`
`olct1D M p q f w * olct1D M p q g w * exp(i (2 w (Dp - Bq) - D w²) / (2B))`. -/
theorem olct1D_olctConv1D_of_integrable {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) (w : ℝ) :
    olct1D M p q (olctConv1D M p f g) w =
      olct1D M p q f w * olct1D M p q g w *
        Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
  let f₀ : ℝ → ℂ := fun t ↦
    Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t
  let g₀ : ℝ → ℂ := fun t ↦
    Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * g t
  have hf₀ : Integrable f₀ volume := hf.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
    (.of_forall fun t ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hg₀ : Integrable g₀ volume := hg.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
    (.of_forall fun t ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hconv_eq : (fun t : ℝ ↦
      Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        olctConv1D M p f g t) =
      (lctNormConst (M 0 1) *
        Complex.exp (((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) •
        (f₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g₀) := by
    funext t
    rw [Pi.smul_apply, smul_eq_mul, olctConv1D_def]
    simp only [convolution_def, ContinuousLinearMap.mul_apply', f₀, g₀]
    have hpull : Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        (lctNormConst (M 0 1) *
          Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          ∫ τ : ℝ, f τ * g (t - τ) *
            Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) =
        (lctNormConst (M 0 1) *
          Complex.exp (((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
          ∫ τ : ℝ, Complex.exp (((2 * p * t / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
            (f τ * g (t - τ) *
              Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) *
                Complex.I)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun τ ↦ ?_)
      have hsplit : Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
            Complex.I) *
          Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * p * t / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc _ = lctNormConst (M 0 1) *
            (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((((M 1 1 * p ^ 2 - M 0 0 * t ^ 2) / (2 * M 0 1) : ℝ) : ℂ) *
                Complex.I)) *
            (f τ * g (t - τ) *
              Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) *
                Complex.I)) := by ring
        _ = _ := by rw [hsplit]; ring
    rw [hpull]
    congr 1
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    have hexp : Complex.exp (((2 * p * t / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((M 0 0 * τ ^ 2 + 2 * p * τ) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((M 0 0 * (t - τ) ^ 2 + 2 * p * (t - τ)) / (2 * M 0 1) : ℝ) : ℂ) *
            Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = f τ * g (t - τ) *
          (Complex.exp (((2 * p * t / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((M 0 0 * (τ ^ 2 + (t - τ) ^ 2) / (2 * M 0 1) : ℝ) : ℂ) *
              Complex.I)) := by ring
      _ = _ := by rw [hexp]; ring
  rw [olct1D_eq_fourier_shifted_chirp hb p q, olct1D_eq_fourier_shifted_chirp hb p q,
    olct1D_eq_fourier_shifted_chirp hb p q, hconv_eq, Real.fourier_const_smul, Pi.smul_apply,
    smul_eq_mul, Real.fourier_mul_convolution_eq hf₀ hg₀, lctNormConst_eq hb]
  have hexp_all : Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
        M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) + M 1 1 * p ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) + M 1 1 * p ^ 2) /
            (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
            (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc _ = (lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹) ^ 2 *
        (Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) + M 1 1 * p ^ 2) /
            (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        (𝓕 f₀ ((2 * π)⁻¹ * (w / M 0 1)) * 𝓕 g₀ ((2 * π)⁻¹ * (w / M 0 1))) := by
          simp only [smul_eq_mul]; ring
    _ = _ := by rw [hexp_all]; simp only [smul_eq_mul]; ring

private lemma continuous_of_lipschitz {X : Type*} [PseudoMetricSpace X] (f : X → ℂ) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ x y, ‖f x - f y‖ ≤ K * dist x y) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  refine ⟨ε / (K + 1), by positivity, fun x hx ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖f x - f x₀‖
      ≤ K * dist x x₀ := h x x₀
    _ < (K + 1) * (ε / (K + 1)) := by
        have hK1 : 0 < K + 1 := by linarith
        by_cases hd0 : dist x x₀ = 0
        · rw [hd0, mul_zero]; positivity
        · exact mul_lt_mul' (by linarith) hx dist_nonneg hK1
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Complex OLCT convolution theorem on `L² × L¹`**: for `M 0 1 ≠ 0`, `f ∈ Lp ℂ 2 volume`,
and `g ∈ L¹(ℝ, ℂ)`, `olct1DLIE M p q` applied to the `L²` convolution
`olctConv1D M p f g` agrees almost everywhere with
`fun w ↦ olct1DLIE M p q f w * olct1D M p q g w * exp(i (2 w (Dp - Bq) - D w²) / (2B))`. -/
theorem coeFn_olct1DLIE_olctConv1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) {g : ℝ → ℂ} (hg : Integrable g volume) :
    ⇑(olct1DLIE M p q ((memLp_olctConv1D_two M p (Lp.memLp f) hg).toLp
        (olctConv1D M p f g))) =ᵐ[volume]
      fun w : ℝ ↦ (olct1DLIE M p q f) w * olct1D M p q g w *
        Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
  let modPhase : ℝ → ℂ := fun w ↦ olct1D M p q g w *
    Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
      (2 * M 0 1) : ℝ) : ℂ) * Complex.I)
  let C : ℝ := (Real.sqrt (2 * π * |M 0 1|))⁻¹ * ∫ t : ℝ, ‖g t‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hmod_cont : Continuous modPhase :=
    (continuous_olct1D hb p q hg).mul (by fun_prop)
  have hmod_bound : ∀ w : ℝ, ‖modPhase w‖ ≤ C := fun w ↦ by
    dsimp only [modPhase]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_olct1D_le hb p q g w
  let convLp : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun fLp ↦
    (memLp_olctConv1D_two M p (Lp.memLp fLp) hg).toLp (olctConv1D M p fLp g)
  let T₁ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun fLp ↦
    olct1DLIE M p q (convLp fLp)
  let hT₂_mem : ∀ fLp : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (fun w ↦ (olct1DLIE M p q fLp) w * modPhase w) 2 volume := fun fLp ↦
    ((Lp.memLp (olct1DLIE M p q fLp)).norm.const_mul C).mono'
      ((Lp.aestronglyMeasurable _).mul hmod_cont.aestronglyMeasurable)
      (.of_forall fun w ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hmod_bound w) (norm_nonneg _))
  let T₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun fLp ↦
    (hT₂_mem fLp).toLp (fun w ↦ (olct1DLIE M p q fLp) w * modPhase w)
  have hT₁_cont : Continuous T₁ := by
    refine (olct1DLIE M p q).continuous.comp ?_
    rw [Metric.continuous_iff]
    intro f₀ ε hε
    let K : ℝ := ‖lctNormConst (M 0 1)‖ * ∫ t : ℝ, ‖g t‖
    have hK_nonneg : 0 ≤ K := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
    refine ⟨ε / (K + 1), by positivity, fun f₁ hf₁ ↦ ?_⟩
    rw [dist_eq_norm] at hf₁ ⊢
    have hconv1 := ae_convolutionExistsAt_two_one
      (memLp_preChirp M (Lp.memLp f₁)) (integrable_preChirp M hg)
    have hconv0 := ae_convolutionExistsAt_two_one
      (memLp_preChirp M (Lp.memLp f₀)) (integrable_preChirp M hg)
    have hsub_ae : ⇑(convLp f₁ - convLp f₀) =ᵐ[volume] olctConv1D M p (⇑(f₁ - f₀)) g := by
      filter_upwards [Lp.coeFn_sub (convLp f₁) (convLp f₀),
        (memLp_olctConv1D_two M p (Lp.memLp f₁) hg).coeFn_toLp,
        (memLp_olctConv1D_two M p (Lp.memLp f₀) hg).coeFn_toLp,
        hconv1, hconv0] with t hs h1 h0 hc1 hc0
      rw [hs, Pi.sub_apply, h1, h0, olctConv1D_eq_chirp_convolution,
        olctConv1D_eq_chirp_convolution, olctConv1D_eq_chirp_convolution]
      have hsub_ch : preChirp M ⇑(f₁ - f₀) =ᵐ[volume] preChirp M f₁ - preChirp M f₀ := by
        filter_upwards [Lp.coeFn_sub f₁ f₀] with τ hτ
        simp only [preChirp, Pi.sub_apply, hτ]; ring
      have hconv_cong :
          (preChirp M ⇑(f₁ - f₀) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g) t =
          ((preChirp M f₁ - preChirp M f₀) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            preChirp M g) t := by
        simp only [convolution_def, ContinuousLinearMap.mul_apply']
        refine integral_congr_ae ?_
        filter_upwards [hsub_ch] with τ hτ
        rw [hτ]
      have hlin :
          ((preChirp M f₁ - preChirp M f₀) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g) t =
          (preChirp M f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g) t -
            (preChirp M f₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp M g) t := by
        simp only [convolution_def, ContinuousLinearMap.mul_apply', Pi.sub_apply, sub_mul]
        exact integral_sub hc1 hc0
      rw [hconv_cong, hlin]
      ring
    have heLp : eLpNorm (convLp f₁ - convLp f₀) 2 volume ≤
        ENNReal.ofReal K * eLpNorm (f₁ - f₀) 2 volume := by
      rw [eLpNorm_congr_ae hsub_ae]
      refine (eLpNorm_olctConv1D_le M p (Lp.aestronglyMeasurable _)
        hg.aestronglyMeasurable).trans_eq ?_
      dsimp only [K]
      rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hg,
        ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    have hnorm_le : ‖convLp f₁ - convLp f₀‖ ≤ K * ‖f₁ - f₀‖ := by
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hK_nonneg, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) heLp
    calc ‖convLp f₁ - convLp f₀‖
        ≤ K * ‖f₁ - f₀‖ := hnorm_le
      _ < (K + 1) * (ε / (K + 1)) := by
          have hK1 : 0 < K + 1 := by linarith
          by_cases hf0 : ‖f₁ - f₀‖ = 0
          · rw [hf0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) hf₁ (norm_nonneg _) hK1
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hT₂_cont : Continuous T₂ := by
    rw [Metric.continuous_iff]
    intro f₀ ε hε
    refine ⟨ε / (C + 1), by positivity, fun f₁ hf₁ ↦ ?_⟩
    rw [dist_eq_norm] at hf₁ ⊢
    have hsub_ae : ⇑(T₂ f₁ - T₂ f₀) =ᵐ[volume]
        fun w ↦ (olct1DLIE M p q (f₁ - f₀)) w * modPhase w := by
      filter_upwards [Lp.coeFn_sub (T₂ f₁) (T₂ f₀), (hT₂_mem f₁).coeFn_toLp,
        (hT₂_mem f₀).coeFn_toLp,
        Lp.coeFn_sub (olct1DLIE M p q f₁) (olct1DLIE M p q f₀)] with w hs h1 h0 hlin
      rw [hs, Pi.sub_apply, h1, h0, map_sub, hlin, Pi.sub_apply]
      ring
    have heLp : eLpNorm (T₂ f₁ - T₂ f₀) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (f₁ - f₀) 2 volume := by
      rw [eLpNorm_congr_ae hsub_ae]
      have hmul : eLpNorm (fun w ↦ (olct1DLIE M p q (f₁ - f₀)) w * modPhase w) 2 volume ≤
          ENNReal.ofReal C * eLpNorm (olct1DLIE M p q (f₁ - f₀)) 2 volume := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
          ((Lp.aestronglyMeasurable _).mul hmod_cont.aestronglyMeasurable)
          (.of_forall fun w ↦ ?_)
        rw [eNorm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hmod_bound w)
      refine hmul.trans_eq ?_
      congr 1
      have hnorm_eq : (eLpNorm (olct1DLIE M p q (f₁ - f₀)) 2 volume).toReal =
          (eLpNorm (f₁ - f₀) 2 volume).toReal := by
        simpa only [Lp.norm_def] using norm_olct1DLIE M p q (f₁ - f₀)
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), hnorm_eq,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have hnorm_le : ‖T₂ f₁ - T₂ f₀‖ ≤ C * ‖f₁ - f₀‖ := by
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC_nonneg, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) heLp
    calc ‖T₂ f₁ - T₂ f₀‖
        ≤ C * ‖f₁ - f₀‖ := hnorm_le
      _ < (C + 1) * (ε / (C + 1)) := by
          have hC1 : 0 < C + 1 := by linarith
          by_cases hf0 : ‖f₁ - f₀‖ = 0
          · rw [hf0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) hf₁ (norm_nonneg _) hC1
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hT_eq : T₁ f = T₂ f := by
    refine lp2_eq_of_schwartz'' hT₁_cont hT₂_cont (fun φ ↦ ?_) f
    apply Lp.ext
    have hφ_conv : convLp (φ.toLp 2 volume) =
        (memLp_olctConv1D_two M p (φ.memLp 2 (by norm_num) volume) hg).toLp
          (olctConv1D M p φ g) := by
      apply Lp.ext
      filter_upwards [(memLp_olctConv1D_two M p (Lp.memLp (φ.toLp 2 volume)) hg).coeFn_toLp,
        (memLp_olctConv1D_two M p (φ.memLp 2 (by norm_num) volume) hg).coeFn_toLp,
        olctConv1D_congr_ae (M := M) (p := p) (φ.coeFn_toLp (p := 2) (by norm_num) volume)
          Filter.EventuallyEq.rfl] with t h1 h2 h3
      rw [h1, h2, h3]
    have hconv_int : Integrable (olctConv1D M p φ g) volume :=
      integrable_olctConv1D M p φ.integrable hg
    have hconv_mem : MemLp (olctConv1D M p φ g) 2 volume :=
      memLp_olctConv1D_two M p (φ.memLp 2 (by norm_num) volume) hg
    have h3 : ⇑(olct1DLIE M p q (φ.toLp 2 volume)) =ᵐ[volume] olct1D M p q φ := by
      rw [φ.toLp_of_ne_zero (p := 2) (by norm_num)]
      exact coeFn_olct1DLIE_toLp hb p q φ.integrable (φ.memLp 2 (by norm_num) volume)
    filter_upwards [show ⇑(T₁ (φ.toLp 2 volume)) =ᵐ[volume] olct1D M p q (olctConv1D M p φ g) by
        dsimp only [T₁]; rw [hφ_conv]; exact coeFn_olct1DLIE_toLp hb p q hconv_int hconv_mem,
      (hT₂_mem (φ.toLp 2 volume)).coeFn_toLp, h3] with w h1 h2 h3w
    dsimp only [modPhase] at h2 ⊢
    rw [h1, h2, h3w, olct1D_olctConv1D_of_integrable hb p q φ.integrable hg w, mul_assoc]
  have hT_ae : (⇑(T₁ f) : ℝ → ℂ) =ᵐ[volume] ⇑(T₂ f) := by rw [hT_eq]
  filter_upwards [hT_ae, (hT₂_mem f).coeFn_toLp] with w h1 h2
  dsimp only [T₂, modPhase] at h2 ⊢
  exact h1.trans (h2.trans (mul_assoc _ _ _).symm)

end Convolution

/-! ### Dual OLCT convolution and complex OLCT product theorem -/

section DualConvolution

/-- Dual chirp-weighted convolution associated with the one-dimensional complex OLCT:
`olctDualConv1D M p U V w =`
`star (lctNormConst (M 0 1)) * exp(-i M 1 1 * p² / (2 * M 0 1)) *`
`∫ ξ, U ξ * V (w - ξ) * exp(i M 1 1 * ξ * (w - ξ) / M 0 1)`. -/
def olctDualConv1D (M : SL(2, ℝ)) (p : ℝ) (U V : ℝ → ℂ) (w : ℝ) : ℂ :=
  star (lctNormConst (M 0 1)) *
    Complex.exp (-(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
    ∫ ξ : ℝ, U ξ * V (w - ξ) *
      Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I)

theorem olctDualConv1D_def (M : SL(2, ℝ)) (p : ℝ) (U V : ℝ → ℂ) (w : ℝ) :
    olctDualConv1D M p U V w =
      star (lctNormConst (M 0 1)) *
        Complex.exp (-(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        ∫ ξ : ℝ, U ξ * V (w - ξ) *
          Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp, grind =]
theorem olctDualConv1D_apply (M : SL(2, ℝ)) (p : ℝ) (U V : ℝ → ℂ) (w : ℝ) :
    olctDualConv1D M p U V w =
      star (lctNormConst (M 0 1)) *
        Complex.exp (-(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        ∫ ξ : ℝ, U ξ * V (w - ξ) *
          Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I) := by
  rfl

theorem olctDualConv1D_congr_ae {M : SL(2, ℝ)} {p : ℝ} {U₁ U₂ V₁ V₂ : ℝ → ℂ}
    (hU : U₁ =ᵐ[volume] U₂) (hV : V₁ =ᵐ[volume] V₂) (w : ℝ) :
    olctDualConv1D M p U₁ V₁ w = olctDualConv1D M p U₂ V₂ w := by
  rw [olctDualConv1D_def, olctDualConv1D_def]
  congr 1
  refine integral_congr_ae ?_
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ w - ξ) volume volume :=
    (volume.measurePreserving_sub_left w).quasiMeasurePreserving
  filter_upwards [hU, hqmp.ae_eq_comp hV] with ξ h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2]

/-- For `U, V ∈ L²(ℝ, ℂ)`, the dual OLCT convolution integrand
`ξ ↦ U ξ * V (w - ξ) * exp(i D ξ (w - ξ) / B)` is integrable at every `w : ℝ`. -/
theorem integrable_olctDualConv1D_integrand (M : SL(2, ℝ)) {U V : ℝ → ℂ}
    (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) (w : ℝ) :
    Integrable (fun ξ : ℝ ↦ U ξ * V (w - ξ) *
      Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I)) volume := by
  have hVw : MemLp (fun ξ : ℝ ↦ V (w - ξ)) 2 volume :=
    hV.comp_measurePreserving (volume.measurePreserving_sub_left w)
  have hprod : Integrable (fun ξ : ℝ ↦ U ξ * V (w - ξ)) volume := hU.integrable_mul hVw
  refine hprod.norm.mono'
    ((hU.aestronglyMeasurable.mul hVw.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_integral_mul_le_two {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖∫ t : ℝ, f t * g t‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hmul : MemLp (f * g) 1 volume := hf.mul hg
  have hint : Integrable (f * g) volume := memLp_one_iff_integrable.mp hmul
  calc ‖∫ t : ℝ, f t * g t‖
      ≤ ∫ t : ℝ, ‖f t * g t‖ := norm_integral_le_integral_norm _
    _ = (eLpNorm (f * g) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        rfl
    _ ≤ (eLpNorm f 2 volume * eLpNorm g 2 volume).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
        simpa only [smul_eq_mul] using
          eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := 2) (q := 2) (r := 1)
            zero_lt_one
    _ = (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := ENNReal.toReal_mul

private lemma lctNormConst_mul_inv_two_pi_mul_abs {b : ℝ} (hb : b ≠ 0) :
    lctNormConst b * ((2 * π * |b| : ℝ) : ℂ)⁻¹ =
      star (lctNormConst b) * (lctNormConst b * lctNormConst b) := by
  have hsq : star (lctNormConst b) * lctNormConst b = ((2 * π * |b| : ℝ) : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_lctNormConst hb, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv]
  rw [← hsq]
  ring

private lemma fourier_mul_schwartz (u₀ v₀ : 𝓢(ℝ, ℂ)) (η : ℝ) :
    𝓕 (fun t : ℝ ↦ u₀ t * v₀ t) η = ∫ ξ : ℝ, 𝓕 u₀ ξ * 𝓕 v₀ (η - ξ) := by
  let c : 𝓢(ℝ, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ u₀) (𝓕⁻ v₀)
  have hc : c = 𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀) := by
    rw [← FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) c]
    congr 1
    dsimp only [c]
    rw [SchwartzMap.fourier_convolution]
    simp
  have heval : c (-η) =
      (𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀) : 𝓢(ℝ, ℂ)) (-η) := by
    rw [hc]
  rw [SchwartzMap.convolution_apply,
    SchwartzMap.fourierInv_coe (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀),
    Real.fourierInv_eq_fourier_neg, neg_neg] at heval
  have hpair : (⇑(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀) : ℝ → ℂ) =
      fun t : ℝ ↦ u₀ t * v₀ t := by
    funext t
    simp [SchwartzMap.pairing_apply_apply]
  rw [hpair] at heval
  rw [← heval]
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  have hneg : ∫ ξ : ℝ, (𝓕⁻ u₀) (-ξ) * (𝓕⁻ v₀) (-η - -ξ) =
      ∫ t : ℝ, (𝓕⁻ u₀) t * (𝓕⁻ v₀) (-η - t) :=
    integral_neg_eq_self (fun t : ℝ ↦ (𝓕⁻ u₀) t * (𝓕⁻ v₀) (-η - t)) volume
  rw [← hneg]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, neg_neg,
    show -η - -ξ = -(η - ξ) by ring, neg_neg,
    ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]

private lemma olct1D_mul_chirp_schwartz {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (u v : 𝓢(ℝ, ℂ)) (w : ℝ) :
    olct1D M p q (fun t : ℝ ↦ u t * v t *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) w =
      olctDualConv1D M p (olct1DSchwartz M p q u) (olct1DSchwartz M p q v) w := by
  let u₀ : 𝓢(ℝ, ℂ) := modulateCLE (p / M 0 1) (chirpMulCLE (M 0 0 / M 0 1) u)
  let v₀ : 𝓢(ℝ, ℂ) := modulateCLE (p / M 0 1) (chirpMulCLE (M 0 0 / M 0 1) v)
  have hu₀_coe : (u₀ : ℝ → ℂ) = fun t : ℝ ↦
      Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * u t := by
    funext t
    dsimp only [u₀]
    rw [modulateCLE_apply, chirpMulCLE_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hb]; ring
  have hv₀_coe : (v₀ : ℝ → ℂ) = fun t : ℝ ↦
      Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * v t := by
    funext t
    dsimp only [v₀]
    rw [modulateCLE_apply, chirpMulCLE_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hb]; ring
  have hprod_eq : (fun t : ℝ ↦
      Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        (u t * v t *
          Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))) =
      fun t : ℝ ↦ u₀ t * v₀ t := by
    funext t
    rw [hu₀_coe, hv₀_coe]
    ring
  rw [olct1D_eq_fourier_shifted_chirp hb p q, ← lctNormConst_eq hb, hprod_eq,
    fourier_mul_schwartz u₀ v₀]
  have hscale : ∫ ξ' : ℝ, 𝓕 (u₀ : ℝ → ℂ) ξ' * 𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • (w / M 0 1) - ξ') =
      ((2 * π * |M 0 1| : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, 𝓕 (u₀ : ℝ → ℂ) ((2 * π)⁻¹ • (ξ / M 0 1)) *
          𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • ((w - ξ) / M 0 1)) := by
    have hsc := Measure.integral_comp_smul volume
      (fun ξ' : ℝ ↦ 𝓕 (u₀ : ℝ → ℂ) ξ' * 𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • (w / M 0 1) - ξ'))
      (2 * π * M 0 1)⁻¹
    have hc_abs : |(2 * π * M 0 1)⁻¹⁻¹| = 2 * π * |M 0 1| := by
      rw [inv_inv, abs_mul, abs_of_pos Real.two_pi_pos]
    rw [Module.finrank_self, pow_one, hc_abs] at hsc
    have hinv_c : ((2 * π * |M 0 1| : ℝ) : ℂ)⁻¹ *
        ((2 * π * |M 0 1|) •
          ∫ ξ' : ℝ, 𝓕 (u₀ : ℝ → ℂ) ξ' * 𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • (w / M 0 1) - ξ')) =
        ∫ ξ' : ℝ, 𝓕 (u₀ : ℝ → ℂ) ξ' * 𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • (w / M 0 1) - ξ') := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (mul_ne_zero Real.two_pi_pos.ne' (abs_ne_zero.mpr hb)),
        Complex.ofReal_one, one_mul]
    rw [← hinv_c, ← hsc]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have h1 : (2 * π * M 0 1)⁻¹ • ξ = (2 * π)⁻¹ • (ξ / M 0 1) := by
      simp only [smul_eq_mul, mul_inv]; ring
    have h2 : (2 * π)⁻¹ • (w / M 0 1) - (2 * π * M 0 1)⁻¹ • ξ =
        (2 * π)⁻¹ • ((w - ξ) / M 0 1) := by
      simp only [smul_eq_mul, mul_inv]; ring
    exact congrArg₂ (fun a b ↦ 𝓕 (u₀ : ℝ → ℂ) a * 𝓕 (v₀ : ℝ → ℂ) b) h1 h2
  simp only [SchwartzMap.fourier_coe]
  rw [hscale, olctDualConv1D_def]
  have hconst_prod : lctNormConst (M 0 1) *
      Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
        M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
      (((2 * π * |M 0 1| : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ, 𝓕 (u₀ : ℝ → ℂ) ((2 * π)⁻¹ • (ξ / M 0 1)) *
          𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • ((w - ξ) / M 0 1))) =
      star (lctNormConst (M 0 1)) *
        Complex.exp (-(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        ((lctNormConst (M 0 1) * lctNormConst (M 0 1)) *
          Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
            2 * M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          ∫ ξ : ℝ, 𝓕 (u₀ : ℝ → ℂ) ((2 * π)⁻¹ • (ξ / M 0 1)) *
            𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • ((w - ξ) / M 0 1))) := by
    have hexp_w_split :
        Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
          M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
            2 * M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (lctNormConst (M 0 1) * ((2 * π * |M 0 1| : ℝ) : ℂ)⁻¹) *
          Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
            M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          ∫ ξ : ℝ, 𝓕 (u₀ : ℝ → ℂ) ((2 * π)⁻¹ • (ξ / M 0 1)) *
            𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • ((w - ξ) / M 0 1)) := by ring
      _ = (star (lctNormConst (M 0 1)) * (lctNormConst (M 0 1) * lctNormConst (M 0 1))) *
          (Complex.exp (-(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
              2 * M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
          ∫ ξ : ℝ, 𝓕 (u₀ : ℝ → ℂ) ((2 * π)⁻¹ • (ξ / M 0 1)) *
            𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • ((w - ξ) / M 0 1)) := by
            rw [lctNormConst_mul_inv_two_pi_mul_abs hb, hexp_w_split]
      _ = _ := by ring
  rw [hconst_prod]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← olct1D_schwartz hb p q u ξ, ← olct1D_schwartz hb p q v (w - ξ),
    olct1D_eq_fourier_shifted_chirp hb p q u ξ,
    olct1D_eq_fourier_shifted_chirp hb p q v (w - ξ),
    ← lctNormConst_eq hb, ← hu₀_coe, ← hv₀_coe]
  have hexp_quad :
      Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
        2 * M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((M 1 1 * ξ ^ 2 - 2 * ξ * (M 1 1 * p - M 0 1 * q) +
          M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((M 1 1 * (w - ξ) ^ 2 - 2 * (w - ξ) * (M 1 1 * p - M 0 1 * q) +
          M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hbC : (M 0 1 : ℂ) ≠ 0 := by exact_mod_cast hb
    push_cast; field_simp [hbC]; ring
  calc (lctNormConst (M 0 1) * lctNormConst (M 0 1)) *
        Complex.exp ((((M 1 1 * w ^ 2 - 2 * w * (M 1 1 * p - M 0 1 * q) +
          2 * M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        (𝓕 (u₀ : ℝ → ℂ) ((2 * π)⁻¹ • (ξ / M 0 1)) *
          𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • ((w - ξ) / M 0 1)))
      = (lctNormConst (M 0 1) *
          Complex.exp ((((M 1 1 * ξ ^ 2 - 2 * ξ * (M 1 1 * p - M 0 1 * q) +
            M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          𝓕 (u₀ : ℝ → ℂ) ((2 * π)⁻¹ • (ξ / M 0 1))) *
        (lctNormConst (M 0 1) *
          Complex.exp ((((M 1 1 * (w - ξ) ^ 2 - 2 * (w - ξ) * (M 1 1 * p - M 0 1 * q) +
            M 1 1 * p ^ 2) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          𝓕 (v₀ : ℝ → ℂ) ((2 * π)⁻¹ • ((w - ξ) / M 0 1))) *
        Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I) := by
          rw [hexp_quad]; ring
    _ = _ := rfl

private def olctProdLHS (M : SL(2, ℝ)) (p q w : ℝ) (f g : ℝ → ℂ) : ℂ :=
  olct1D M p q (fun t : ℝ ↦ f t * g t *
    Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) w

private lemma olctProdLHS_congr_ae {M : SL(2, ℝ)} {p q w : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    olctProdLHS M p q w f₁ g₁ = olctProdLHS M p q w f₂ g₂ := by
  refine olct1D_congr_ae ?_ w
  filter_upwards [hf, hg] with t h1 h2
  rw [h1, h2]

private lemma olctProdLHS_comm (M : SL(2, ℝ)) (p q w : ℝ) (f g : ℝ → ℂ) :
    olctProdLHS M p q w f g = olctProdLHS M p q w g f := by
  dsimp only [olctProdLHS]
  rw [olct1D_def, olct1D_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  ring

private lemma continuous_olctProdLHS_right {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q w : ℝ)
    (fLp : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun gLp : Lp ℂ 2 (volume : Measure ℝ) ↦ olctProdLHS M p q w fLp gLp) := by
  let cK : ℝ := (Real.sqrt (2 * π * |M 0 1|))⁻¹
  have hcK_nonneg : 0 ≤ cK := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let kerChirp : ℝ → ℂ := fun t : ℝ ↦
    Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
      olctKernel1D M p q t w
  have hkerChirp_cont : Continuous kerChirp :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) /
      (2 * M 0 1) : ℝ) : ℂ) * Complex.I)).mul (continuous_olctKernel1D_fst M p q w)
  have hkerChirp_norm : ∀ t : ℝ, ‖kerChirp t‖ = cK := fun t ↦ by
    dsimp only [kerChirp, cK]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_olctKernel1D hb]
  have hkerChirp_mem : ∀ {g : ℝ → ℂ}, MemLp g 2 volume →
      MemLp (fun t : ℝ ↦ g t * kerChirp t) 2 volume := fun {g} hg ↦
    (hg.norm.const_mul cK).mono'
      (hg.aestronglyMeasurable.mul hkerChirp_cont.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, hkerChirp_norm t, mul_comm])
  refine continuous_of_lipschitz _ (cK * ‖fLp‖) (mul_nonneg hcK_nonneg (norm_nonneg _))
    fun g₁ g₀ ↦ ?_
  have hint1 : Integrable (fun t : ℝ ↦ fLp t * (g₁ t * kerChirp t)) volume :=
    (Lp.memLp fLp).integrable_mul (hkerChirp_mem (Lp.memLp g₁))
  have hint0 : Integrable (fun t : ℝ ↦ fLp t * (g₀ t * kerChirp t)) volume :=
    (Lp.memLp fLp).integrable_mul (hkerChirp_mem (Lp.memLp g₀))
  have hdiff : olctProdLHS M p q w fLp g₁ - olctProdLHS M p q w fLp g₀ =
      ∫ t : ℝ, fLp t * ((⇑(g₁ - g₀)) t * kerChirp t) := by
    dsimp only [olctProdLHS]
    rw [olct1D_def, olct1D_def]
    have hrew1 : (fun t : ℝ ↦ fLp t * g₁ t *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        olctKernel1D M p q t w) = fun t : ℝ ↦ fLp t * (g₁ t * kerChirp t) :=
      funext fun t ↦ by dsimp only [kerChirp]; ring
    have hrew0 : (fun t : ℝ ↦ fLp t * g₀ t *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        olctKernel1D M p q t w) = fun t : ℝ ↦ fLp t * (g₀ t * kerChirp t) :=
      funext fun t ↦ by dsimp only [kerChirp]; ring
    rw [hrew1, hrew0, ← integral_sub hint1 hint0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g₁ g₀] with t ht
    rw [ht, Pi.sub_apply]; ring
  rw [hdiff, dist_eq_norm]
  have hcs := norm_integral_mul_le_two (Lp.memLp fLp) (hkerChirp_mem (Lp.memLp (g₁ - g₀)))
  have hker_eLp : eLpNorm (fun t : ℝ ↦ (⇑(g₁ - g₀)) t * kerChirp t) 2 volume ≤
      ENNReal.ofReal cK * eLpNorm (g₁ - g₀) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
      ((Lp.aestronglyMeasurable _).mul hkerChirp_cont.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    rw [eNorm_mul, mul_comm, ← ofReal_norm, hkerChirp_norm t]
  have htoReal : (eLpNorm (fun t : ℝ ↦ (⇑(g₁ - g₀)) t * kerChirp t) 2 volume).toReal ≤
      cK * ‖g₁ - g₀‖ := by
    have hgn : (eLpNorm (g₁ - g₀) 2 volume).toReal = ‖g₁ - g₀‖ := (Lp.norm_def (g₁ - g₀)).symm
    rw [← hgn, ← ENNReal.toReal_ofReal hcK_nonneg, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hker_eLp
  have hfn : (eLpNorm fLp 2 volume).toReal = ‖fLp‖ := (Lp.norm_def fLp).symm
  calc ‖∫ t : ℝ, fLp t * ((⇑(g₁ - g₀)) t * kerChirp t)‖
      ≤ (eLpNorm fLp 2 volume).toReal *
          (eLpNorm (fun t : ℝ ↦ (⇑(g₁ - g₀)) t * kerChirp t) 2 volume).toReal := hcs
    _ ≤ ‖fLp‖ * (cK * ‖g₁ - g₀‖) := by
        rw [hfn]
        exact mul_le_mul_of_nonneg_left htoReal (norm_nonneg _)
    _ = (cK * ‖fLp‖) * ‖g₁ - g₀‖ := by ring

private lemma olctDualConv1D_symm (M : SL(2, ℝ)) (p : ℝ) (U V : ℝ → ℂ) (w : ℝ) :
    olctDualConv1D M p U V w = olctDualConv1D M p V U w := by
  dsimp only [olctDualConv1D]
  congr 1
  rw [← integral_sub_left_eq_self (μ := volume)
    (fun ξ : ℝ ↦ V ξ * U (w - ξ) *
      Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I)) w]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]
  have hexp : Complex.exp (((M 1 1 * (w - ξ) * ξ / M 0 1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I) := by
    congr 2; push_cast; ring
  rw [hexp]; ring

private lemma continuous_olctDualConv1D_right (M : SL(2, ℝ)) (p q w : ℝ)
    (fLp : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun gLp : Lp ℂ 2 (volume : Measure ℝ) ↦
      olctDualConv1D M p (olct1DLIE M p q fLp) (olct1DLIE M p q gLp) w) := by
  let cD : ℝ := ‖star (lctNormConst (M 0 1))‖
  have hcD_nonneg : 0 ≤ cD := norm_nonneg _
  let dualFactor : ℝ → ℂ := fun ξ : ℝ ↦
    Complex.exp (((M 1 1 * ξ * (w - ξ) / M 0 1 : ℝ) : ℂ) * Complex.I)
  have hdual_cont : Continuous dualFactor := by dsimp only [dualFactor]; fun_prop
  refine continuous_of_lipschitz _ (cD * ‖fLp‖) (mul_nonneg hcD_nonneg (norm_nonneg _))
    fun g₁ g₀ ↦ ?_
  let U : ℝ → ℂ := ⇑(olct1DLIE M p q fLp)
  let V₁ : ℝ → ℂ := ⇑(olct1DLIE M p q g₁)
  let V₀ : ℝ → ℂ := ⇑(olct1DLIE M p q g₀)
  let Vd : ℝ → ℂ := ⇑(olct1DLIE M p q (g₁ - g₀))
  have hint1 := integrable_olctDualConv1D_integrand M
    (Lp.memLp (olct1DLIE M p q fLp)) (Lp.memLp (olct1DLIE M p q g₁)) w
  have hint0 := integrable_olctDualConv1D_integrand M
    (Lp.memLp (olct1DLIE M p q fLp)) (Lp.memLp (olct1DLIE M p q g₀)) w
  have hVd_mem : MemLp (fun ξ : ℝ ↦ Vd (w - ξ) * dualFactor ξ) 2 volume := by
    have hcomp : MemLp (fun ξ : ℝ ↦ Vd (w - ξ)) 2 volume :=
      (Lp.memLp (olct1DLIE M p q (g₁ - g₀))).comp_measurePreserving
        (volume.measurePreserving_sub_left w)
    exact hcomp.norm.mono' (hcomp.aestronglyMeasurable.mul hdual_cont.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by
        dsimp only [dualFactor]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hVd_eLp : eLpNorm (fun ξ : ℝ ↦ Vd (w - ξ) * dualFactor ξ) 2 volume =
      eLpNorm (g₁ - g₀) 2 volume := by
    have hcomp_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ Vd (w - ξ)) volume :=
      ((Lp.memLp (olct1DLIE M p q (g₁ - g₀))).comp_measurePreserving
        (volume.measurePreserving_sub_left w)).aestronglyMeasurable
    have hnorm_eq : eLpNorm (fun ξ : ℝ ↦ Vd (w - ξ) * dualFactor ξ) 2 volume =
        eLpNorm (fun ξ : ℝ ↦ Vd (w - ξ)) 2 volume := by
      refine eLpNorm_congr_norm_ae
        (hcomp_meas.mul hdual_cont.aestronglyMeasurable) hcomp_meas (.of_forall fun ξ ↦ ?_)
      dsimp only [dualFactor]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlie_norm : (eLpNorm (olct1DLIE M p q (g₁ - g₀)) 2 volume).toReal =
        (eLpNorm (g₁ - g₀) 2 volume).toReal := by
      simpa only [Lp.norm_def] using norm_olct1DLIE M p q (g₁ - g₀)
    rw [hnorm_eq]
    change eLpNorm (Vd ∘ fun ξ : ℝ ↦ w - ξ) 2 volume = _
    rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _)
      (volume.measurePreserving_sub_left w),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), hlie_norm,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ w - ξ) volume volume :=
    (volume.measurePreserving_sub_left w).quasiMeasurePreserving
  have hV_sub : V₁ =ᵐ[volume] fun ξ ↦ V₀ ξ + Vd ξ := by
    filter_upwards [Lp.coeFn_sub (olct1DLIE M p q g₁) (olct1DLIE M p q g₀)] with ξ hξ
    rw [Pi.sub_apply] at hξ
    dsimp only [V₁, V₀, Vd]
    rw [map_sub, hξ]
    ring
  have hdiff : olctDualConv1D M p U V₁ w - olctDualConv1D M p U V₀ w =
      star (lctNormConst (M 0 1)) *
        Complex.exp (-(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        ∫ ξ : ℝ, U ξ * (Vd (w - ξ) * dualFactor ξ) := by
    dsimp only [olctDualConv1D]
    rw [← mul_sub, ← integral_sub hint1 hint0]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hqmp.ae_eq_comp hV_sub] with ξ hξ
    dsimp only [Function.comp_apply] at hξ
    change U ξ * V₁ (w - ξ) * dualFactor ξ - U ξ * V₀ (w - ξ) * dualFactor ξ =
      U ξ * (Vd (w - ξ) * dualFactor ξ)
    rw [hξ]; ring
  rw [hdiff, norm_mul, norm_mul,
    show -(((M 1 1 * p ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
      ((-(M 1 1 * p ^ 2 / (2 * M 0 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, dist_eq_norm]
  have hcs := norm_integral_mul_le_two (Lp.memLp (olct1DLIE M p q fLp)) hVd_mem
  have hU_norm : (eLpNorm U 2 volume).toReal = ‖fLp‖ := by
    have h1 : (eLpNorm (olct1DLIE M p q fLp) 2 volume).toReal = ‖fLp‖ := by
      simpa only [Lp.norm_def] using norm_olct1DLIE M p q fLp
    exact h1
  have hgn : (eLpNorm (g₁ - g₀) 2 volume).toReal = ‖g₁ - g₀‖ := (Lp.norm_def (g₁ - g₀)).symm
  calc cD * ‖∫ ξ : ℝ, U ξ * (Vd (w - ξ) * dualFactor ξ)‖
      ≤ cD * ((eLpNorm U 2 volume).toReal *
          (eLpNorm (fun ξ : ℝ ↦ Vd (w - ξ) * dualFactor ξ) 2 volume).toReal) :=
        mul_le_mul_of_nonneg_left hcs hcD_nonneg
    _ = (cD * ‖fLp‖) * ‖g₁ - g₀‖ := by
        rw [hU_norm, hVd_eLp, hgn]; ring

section DensityStep

private lemma olctProdLHS_eq (M : SL(2, ℝ)) (p q w : ℝ) (f g : ℝ → ℂ) :
    olctProdLHS M p q w f g =
      olct1D M p q (fun t : ℝ ↦ f t * g t *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) w :=
  rfl

attribute [local irreducible] olctProdLHS olctDualConv1D

private lemma olctProdLHS_schwartz_lp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q w : ℝ)
    (φ ψ : 𝓢(ℝ, ℂ)) :
    olctProdLHS M p q w (φ.toLp 2 volume) (ψ.toLp 2 volume) =
      olctDualConv1D M p (olct1DLIE M p q (φ.toLp 2 volume))
        (olct1DLIE M p q (ψ.toLp 2 volume)) w := by
  have hlie_φ : (⇑(olct1DLIE M p q (φ.toLp 2 volume)) : ℝ → ℂ) =
      ⇑((olct1DSchwartz M p q φ).toLp 2 volume) :=
    congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (⇑g : ℝ → ℂ)) (olct1DLIE_toLp M p q φ)
  have hlie_ψ : (⇑(olct1DLIE M p q (ψ.toLp 2 volume)) : ℝ → ℂ) =
      ⇑((olct1DSchwartz M p q ψ).toLp 2 volume) :=
    congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ (⇑g : ℝ → ℂ)) (olct1DLIE_toLp M p q ψ)
  rw [olctProdLHS_congr_ae (φ.coeFn_toLp (by norm_num) volume) (ψ.coeFn_toLp (by norm_num) volume),
    olctProdLHS_eq, olct1D_mul_chirp_schwartz hb p q φ ψ w,
    olctDualConv1D_congr_ae
      ((olct1DSchwartz M p q φ).coeFn_toLp (p := 2) (by norm_num) volume).symm
      ((olct1DSchwartz M p q ψ).coeFn_toLp (p := 2) (by norm_num) volume).symm w,
    ← hlie_φ, ← hlie_ψ]

/-- **Pointwise complex OLCT product theorem on `L²(ℝ, ℂ) × L²(ℝ, ℂ)`**:
for `M 0 1 ≠ 0`, `u, v ∈ L²(ℝ, ℂ)`, and every `w : ℝ`,
`olct1D M p q (fun t ↦ u t * v t * exp(i (A t² + 2 p t) / (2B))) w =`
`olctDualConv1D M p (olct1DLIE M p q (hu.toLp u)) (olct1DLIE M p q (hv.toLp v)) w`. -/
theorem olct1D_mul_chirp_eq_olctDualConv1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (w : ℝ) :
    olct1D M p q (fun t : ℝ ↦ u t * v t *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) w =
      olctDualConv1D M p (olct1DLIE M p q (hu.toLp u)) (olct1DLIE M p q (hv.toLp v)) w := by
  have hStep1 : ∀ (φ : 𝓢(ℝ, ℂ)) (gLp : Lp ℂ 2 (volume : Measure ℝ)),
      olctProdLHS M p q w (φ.toLp 2 volume) gLp =
        olctDualConv1D M p (olct1DLIE M p q (φ.toLp 2 volume)) (olct1DLIE M p q gLp) w := by
    intro φ gLp
    let T₁ : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun g ↦ olctProdLHS M p q w (φ.toLp 2 volume) g
    let T₂ : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun g ↦
      olctDualConv1D M p (olct1DLIE M p q (φ.toLp 2 volume)) (olct1DLIE M p q g) w
    exact lp2_eq_of_schwartz'' (T₁ := T₁) (T₂ := T₂)
      (continuous_olctProdLHS_right hb p q w (φ.toLp 2 volume))
      (continuous_olctDualConv1D_right M p q w (φ.toLp 2 volume))
      (olctProdLHS_schwartz_lp hb p q w φ) gLp
  have hStep2 : ∀ fLp gLp : Lp ℂ 2 (volume : Measure ℝ),
      olctProdLHS M p q w fLp gLp =
        olctDualConv1D M p (olct1DLIE M p q fLp) (olct1DLIE M p q gLp) w := by
    intro fLp gLp
    let T₁ : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun f ↦ olctProdLHS M p q w f gLp
    let T₂ : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun f ↦
      olctDualConv1D M p (olct1DLIE M p q f) (olct1DLIE M p q gLp) w
    have hL_left : Continuous T₁ := by
      dsimp only [T₁]
      simpa only [olctProdLHS_comm M p q w] using
        continuous_olctProdLHS_right hb p q w gLp
    have hR_left : Continuous T₂ := by
      dsimp only [T₂]
      simpa only [olctDualConv1D_symm M p] using
        continuous_olctDualConv1D_right M p q w gLp
    exact lp2_eq_of_schwartz'' (T₁ := T₁) (T₂ := T₂)
      hL_left hR_left (fun φ ↦ hStep1 φ gLp) fLp
  have hfin := hStep2 (hu.toLp u) (hv.toLp v)
  rw [← olctProdLHS_eq]
  exact (olctProdLHS_congr_ae hu.coeFn_toLp hv.coeFn_toLp).symm.trans hfin

end DensityStep

/-- **Pointwise complex OLCT product theorem on `(L¹ ∩ L²) × (L¹ ∩ L²)`**:
for `M 0 1 ≠ 0`, `u, v ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, and every `w : ℝ`,
`olct1D M p q (fun t ↦ u t * v t * exp(i (A t² + 2 p t) / (2B))) w =`
`olctDualConv1D M p (olct1D M p q u) (olct1D M p q v) w`. -/
theorem olct1D_mul_chirp_eq_olctDualConv1D_of_integrable {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {u v : ℝ → ℂ} (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) (w : ℝ) :
    olct1D M p q (fun t : ℝ ↦ u t * v t *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) w =
      olctDualConv1D M p (olct1D M p q u) (olct1D M p q v) w := by
  rw [olct1D_mul_chirp_eq_olctDualConv1D hb p q hu₂ hv₂ w]
  exact olctDualConv1D_congr_ae
    (coeFn_olct1DLIE_toLp hb p q hu₁ hu₂)
    (coeFn_olct1DLIE_toLp hb p q hv₁ hv₂) w

end DualConvolution

end MeasureTheory

end

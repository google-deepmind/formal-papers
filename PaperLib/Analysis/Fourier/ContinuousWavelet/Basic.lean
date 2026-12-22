/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Gabor.GaussianWindow

import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier

/-!
# Continuous Wavelet Atoms and Transform

On $\mathbb{R}$ equipped with Lebesgue measure, a mother wavelet $\psi : \mathbb{R} \to \mathbb{C}$
generates the continuous family of dilated and translated wavelet atoms
$$\psi_{a, b}(t) = |a|^{-1/2} \psi\!\left(\frac{t - b}{a}\right)
  \qquad (a \in \mathbb{R} \setminus \{0\},\; b \in \mathbb{R}),$$
and the continuous wavelet transform
$$(W_\psi f)(a, b) = \langle \psi_{a, b}, f \rangle_{L^2(\mathbb{R})}
  = \int_{\mathbb{R}} f(t)\,\overline{\psi_{a, b}(t)}\,\mathrm{d}t.$$

This module establishes:
1. Inverse Bochner–Fourier Plancherel identities on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$.
2. Pointwise and unitary $L^2(\mathbb{R})$ wavelet atoms (`cwtAtom`, `waveletAtomLp`), norm
   invariance `‖waveletAtomLp ψ a b‖ = ‖ψ‖` for $a \ne 0$, and compatibility with `MemLp.toLp`.
3. Pointwise and $L^2(\mathbb{R})$ continuous wavelet transforms (`cwt`, `cwtLp`), Cauchy–Schwarz
   bounds (`norm_cwtLp_le_mul`, `norm_cwtLp_le`), and angular-frequency formulas
   (`bochnerFourier_cwtAtom`, `cwt_eq_bochnerFourier`).
4. Positive-scale Gabor bridges (`cwtAtom_eq_translateFun_dilateFun`,
   `waveletAtomLp_eq_translateLp_dilateLp`, `cwt_eq_gabor_waveletTransform`,
   `cwtLp_toLp_eq_gabor_waveletTransform`).
5. Full-$L^2(\mathbb{R})$ Bochner–Plancherel intertwiner and frequency-kernel representation
   (`bochnerPlancherelEquiv_waveletAtomLp`, `coeFn_bochnerPlancherelEquiv_waveletAtomLp`,
   `cwtFreqKernelLp`, `integrable_cwtFreqKernelLp`, `bochnerFourierInv_cwtFreqKernelLp_eq`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.Integrable.memLp_bochnerFourierInv_two`,
  `MeasureTheory.integral_bochnerFourierInv_mul_conj`,
  `MeasureTheory.integral_norm_sq_bochnerFourierInv_eq`,
  `MeasureTheory.integral_star_mul_bochnerFourierInv_eq`:
  Plancherel and Parseval identities for `bochnerFourierInv`.
* `MeasureTheory.cwtAtom`, `MeasureTheory.waveletAtomLp`, `MeasureTheory.coeFn_waveletAtomLp`,
  `MeasureTheory.norm_waveletAtomLp`: pointwise and $L^2(\mathbb{R})$ wavelet atoms.
* `MeasureTheory.cwt`, `MeasureTheory.cwtLp`, `MeasureTheory.cwtLp_toLp_eq_cwt`,
  `MeasureTheory.norm_cwtLp_le_mul`, `MeasureTheory.norm_cwtLp_le`:
  continuous wavelet transform and $L^2$ Cauchy–Schwarz bounds.
* `MeasureTheory.bochnerFourier_cwtAtom`, `MeasureTheory.cwt_eq_bochnerFourier`:
  angular-frequency formulas for wavelet atoms and the continuous wavelet transform.
* `MeasureTheory.cwtAtom_eq_translateFun_dilateFun`,
  `MeasureTheory.waveletAtomLp_eq_translateLp_dilateLp`,
  `MeasureTheory.cwt_eq_gabor_waveletTransform`,
  `MeasureTheory.cwtLp_toLp_eq_gabor_waveletTransform`:
  positive-scale bridges to `Gabor.translateFun`, `Gabor.dilateFun`, `Gabor.translateLp`,
  `Gabor.dilateLp`, and `Gabor.waveletTransform`.
* `MeasureTheory.bochnerPlancherelEquiv_waveletAtomLp`,
  `MeasureTheory.coeFn_bochnerPlancherelEquiv_waveletAtomLp`,
  `MeasureTheory.cwtFreqKernelLp`, `MeasureTheory.cwtFreqKernelLp_def`,
  `MeasureTheory.integrable_cwtFreqKernelLp`,
  `MeasureTheory.bochnerFourierInv_cwtFreqKernelLp_eq`:
  full-$L^2(\mathbb{R})$ Fourier-CWT intertwiner and inverse-Fourier representation.

## References

* Shantia Yarahmadian, Maryam Rahmani, Michael Mazzola, *A Novel Wavelet-base Algorithm for
  Reconstruction of the Time-Domain Impulse Response from Band-limited Scattering Parameters
  with Applications*, arXiv:2412.09633 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Inverse Bochner–Fourier Plancherel Identities on `ℝ` -/

section BochnerFourierInvPlancherel

/-- The inverse angular-frequency Bochner–Fourier transform of an `L¹(ℝ) ∩ L²(ℝ)` function
belongs to `L²(ℝ)`. -/
theorem Integrable.memLp_bochnerFourierInv_two {h : ℝ → ℂ}
    (hh : Integrable h volume) (hh₂ : MemLp h 2 volume) :
    MemLp (bochnerFourierInv h) 2 volume := by
  have h1 := hh.memLp_bochnerFourier_two hh₂
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    funext (bochnerFourierInv_eq_bochnerFourier_neg h)]
  exact (eLpNorm_comp_measurePreserving h1.aestronglyMeasurable
    (Measure.measurePreserving_neg volume)).symm ▸ h1.eLpNorm_lt_top

/-- Parseval identity for `bochnerFourierInv` on `L¹(ℝ) ∩ L²(ℝ)`. -/
theorem integral_bochnerFourierInv_mul_conj {h₁ h₂ : ℝ → ℂ}
    (hh₁ : Integrable h₁ volume) (hh₁₂ : MemLp h₁ 2 volume)
    (hh₂ : Integrable h₂ volume) (hh₂₂ : MemLp h₂ 2 volume) :
    (∫ b : ℝ, bochnerFourierInv h₁ b * starRingEnd ℂ (bochnerFourierInv h₂ b)) =
      ∫ ω : ℝ, h₁ ω * starRingEnd ℂ (h₂ ω) := by
  have hneg :=
    integral_neg_eq_self (fun b : ℝ ↦ ⟪bochnerFourier h₂ b, bochnerFourier h₁ b⟫_ℂ) volume
  have h1 : (∫ b : ℝ, bochnerFourierInv h₁ b * starRingEnd ℂ (bochnerFourierInv h₂ b)) =
      ∫ b : ℝ, ⟪bochnerFourier h₂ b, bochnerFourier h₁ b⟫_ℂ := by
    rw [← hneg]
    exact integral_congr_ae (.of_forall fun b ↦ by
      simp only [bochnerFourierInv_eq_bochnerFourier_neg, RCLike.inner_apply])
  rw [h1, hh₂.integral_inner_bochnerFourier_eq hh₂₂ hh₁ hh₁₂]
  exact integral_congr_ae (.of_forall fun ω ↦ RCLike.inner_apply _ _)

/-- Plancherel `L²` norm-squared identity for `bochnerFourierInv` on `L¹(ℝ) ∩ L²(ℝ)`. -/
theorem integral_norm_sq_bochnerFourierInv_eq {h : ℝ → ℂ}
    (hh : Integrable h volume) (hh₂ : MemLp h 2 volume) :
    (∫ b : ℝ, ‖bochnerFourierInv h b‖ ^ 2) = ∫ ω : ℝ, ‖h ω‖ ^ 2 := by
  have hneg := integral_neg_eq_self (fun b : ℝ ↦ ‖bochnerFourier h b‖ ^ 2) volume
  have h1 : (∫ b : ℝ, ‖bochnerFourierInv h b‖ ^ 2) = ∫ b : ℝ, ‖bochnerFourier h (-b)‖ ^ 2 :=
    integral_congr_ae (.of_forall fun b ↦ by
      dsimp only; rw [bochnerFourierInv_eq_bochnerFourier_neg])
  rw [h1, hneg, hh.integral_norm_sq_bochnerFourier_eq hh₂]

/-- Adjoint Parseval pairing between `conj k` and `bochnerFourierInv h` on `L¹(ℝ) ∩ L²(ℝ)`. -/
theorem integral_star_mul_bochnerFourierInv_eq {k h : ℝ → ℂ}
    (hk : Integrable k volume) (hk₂ : MemLp k 2 volume)
    (hh : Integrable h volume) (hh₂ : MemLp h 2 volume) :
    (∫ b : ℝ, starRingEnd ℂ (k b) * bochnerFourierInv h b) =
      ∫ ω : ℝ, starRingEnd ℂ (bochnerFourier k ω) * h ω := by
  have hL : (∫ b : ℝ, starRingEnd ℂ (k b) * bochnerFourierInv h b) =
      ⟪hk₂.toLp k, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hh₂.toLp h)⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hk₂.coeFn_toLp, hh.coeFn_bochnerPlancherelEquiv_symm_toLp hh₂] with b hb1 hb2
    rw [hb1, hb2, RCLike.inner_apply, mul_comm]
  have hR : (∫ ω : ℝ, starRingEnd ℂ (bochnerFourier k ω) * h ω) =
      ⟪Lp.bochnerPlancherelEquiv ℝ ℂ (hk₂.toLp k), hh₂.toLp h⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_bochnerPlancherelEquiv_toLp hk₂, hh₂.coeFn_toLp] with ω hω1 hω2
    rw [hω1, hω2, RCLike.inner_apply, mul_comm]
  rw [hL, hR, LinearIsometryEquiv.inner_map_eq_flip]

end BochnerFourierInvPlancherel

/-! ### 2. Pointwise and `L²(ℝ)` Wavelet Atoms -/

section WaveletAtoms

/-- Pointwise dilated and translated wavelet atom
`ψ_{a, b}(t) = |a|^{-1/2} ψ((t - b) / a)` (totalized to `0` at `a = 0`). -/
@[expose] def cwtAtom (ψ : ℝ → ℂ) (a b t : ℝ) : ℂ :=
  (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ ((t - b) / a)

/-- Definitional unfolding of `MeasureTheory.cwtAtom`. -/
theorem cwtAtom_def (ψ : ℝ → ℂ) (a b t : ℝ) :
    cwtAtom ψ a b t = (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ ((t - b) / a) := rfl

/-- Evaluation formula for `MeasureTheory.cwtAtom`. -/
@[simp, grind =]
theorem cwtAtom_apply (ψ : ℝ → ℂ) (a b t : ℝ) :
    cwtAtom ψ a b t = (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ ((t - b) / a) := rfl

/-- At scale `a = 0`, `cwtAtom ψ 0 b t` vanishes everywhere. -/
theorem cwtAtom_zero_scale (ψ : ℝ → ℂ) (b t : ℝ) : cwtAtom ψ 0 b t = 0 := by
  simp [cwtAtom_apply]

/-- At scale `a = 1` and shift `b = 0`, `cwtAtom ψ 1 0` recovers `ψ`. -/
theorem cwtAtom_one_zero (ψ : ℝ → ℂ) (t : ℝ) : cwtAtom ψ 1 0 t = ψ t := by
  simp [cwtAtom_apply]

/-- Wavelet atoms of an `L¹(ℝ)` mother wavelet remain integrable for `a ≠ 0`. -/
theorem Integrable.cwtAtom {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable (MeasureTheory.cwtAtom ψ a b) volume := by
  have h2 : Integrable (fun t : ℝ ↦ ψ ((t - b) / a)) volume := by
    simpa only [div_eq_mul_inv] using (hψ.comp_mul_right' (inv_ne_zero ha)).comp_sub_right b
  exact (h2.const_mul (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ)).congr (.of_forall fun t ↦ by
    simp [cwtAtom_apply])

/-- Wavelet atoms of a measurable function preserve `eLpNorm · 2 volume` for `a ≠ 0`. -/
theorem eLpNorm_cwtAtom_two {ψ : ℝ → ℂ} (hψ : AEStronglyMeasurable ψ volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    eLpNorm (cwtAtom ψ a b) 2 volume = eLpNorm ψ 2 volume := by
  have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have h1 : (fun t : ℝ ↦ (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ (a⁻¹ * t)) =
      fun t : ℝ ↦ (|a⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • ψ (a⁻¹ • t) := by
    ext t
    rw [Module.finrank_self ℝ, Nat.cast_one, abs_inv, Real.sqrt_eq_rpow,
      ← Real.inv_rpow (abs_nonneg a), Complex.real_smul, smul_eq_mul]
  have hmeas1 : AEStronglyMeasurable
      (fun t : ℝ ↦ (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ (a⁻¹ * t)) volume :=
    (hψ.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha_inv)).const_mul _
  have hdil : eLpNorm (fun t : ℝ ↦ (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ (a⁻¹ * t)) 2 volume =
      eLpNorm ψ 2 volume := by rw [h1]; exact eLpNorm_unitaryDilate_two hψ ha_inv
  have hcomp : cwtAtom ψ a b =
      (fun t : ℝ ↦ (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ (a⁻¹ * t)) ∘ (fun t : ℝ ↦ t - b) := by
    ext t; simp [cwtAtom_apply, div_eq_mul_inv, mul_comm]
  rw [hcomp, eLpNorm_comp_measurePreserving hmeas1 (measurePreserving_sub_right volume b), hdil]

/-- Wavelet atoms of an `L²(ℝ)` mother wavelet belong to `L²(ℝ)` for `a ≠ 0`. -/
theorem MemLp.cwtAtom {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    MemLp (MeasureTheory.cwtAtom ψ a b) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), eLpNorm_cwtAtom_two hψ.aestronglyMeasurable ha b]
  exact hψ.eLpNorm_lt_top

/-- Unitary `L²(ℝ)` wavelet atom `ψ_{a, b} = T_b D_{a⁻¹} ψ` for `a ≠ 0` (and `0` at `a = 0`). -/
@[expose] def waveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  if ha : a = 0 then 0
  else Gabor.translateLp b (Lp.dilateLinearIsometryEquiv ℝ ℂ a⁻¹ (inv_ne_zero ha) ψ)

/-- Definitional unfolding of `MeasureTheory.waveletAtomLp`. -/
theorem waveletAtomLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    waveletAtomLp ψ a b =
      if ha : a = 0 then 0
      else Gabor.translateLp b (Lp.dilateLinearIsometryEquiv ℝ ℂ a⁻¹ (inv_ne_zero ha) ψ) := rfl

/-- At scale `a = 0`, `waveletAtomLp ψ 0 b` is `0`. -/
@[simp]
theorem waveletAtomLp_zero_scale (ψ : Lp ℂ 2 (volume : Measure ℝ)) (b : ℝ) :
    waveletAtomLp ψ 0 b = 0 := by simp [waveletAtomLp_def]

/-- For nonzero scale `a ≠ 0`, `waveletAtomLp ψ a b = T_b D_{a⁻¹} ψ`. -/
theorem waveletAtomLp_apply_of_ne_zero (ψ : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    waveletAtomLp ψ a b =
      Gabor.translateLp b (Lp.dilateLinearIsometryEquiv ℝ ℂ a⁻¹ (inv_ne_zero ha) ψ) := by
  simp [waveletAtomLp_def, ha]

/-- Almost-everywhere pointwise representative of `waveletAtomLp ψ a b`. -/
theorem coeFn_waveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    (⇑(waveletAtomLp ψ a b) : ℝ → ℂ) =ᵐ[volume] cwtAtom (ψ : ℝ → ℂ) a b := by
  by_cases ha : a = 0
  · subst ha
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
    rw [waveletAtomLp_zero_scale, ht, cwtAtom_zero_scale]; rfl
  · rw [waveletAtomLp_apply_of_ne_zero ψ ha b]
    have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving
    filter_upwards [Gabor.coeFn_translateLp b
        (Lp.dilateLinearIsometryEquiv ℝ ℂ a⁻¹ (inv_ne_zero ha) ψ),
      hqmp.ae_eq_comp
        (Lp.coeFn_dilateLinearIsometryEquiv a⁻¹ (inv_ne_zero ha) ψ)] with t ht1 ht2
    simp only [Function.comp_apply, Gabor.translateFun_apply, Module.finrank_self ℝ,
      Nat.cast_one, smul_eq_mul, Complex.real_smul] at ht1 ht2
    rw [ht1, ht2, cwtAtom_apply]
    have hcoeff : ((|a⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) := by
      congr 1; rw [abs_inv, Real.sqrt_eq_rpow, Real.inv_rpow (abs_nonneg a)]
    rw [hcoeff, div_eq_mul_inv, mul_comm (t - b) a⁻¹]

/-- Unitary `L²(ℝ)` norm preservation for `waveletAtomLp` at nonzero scales `a ≠ 0`. -/
theorem norm_waveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ‖waveletAtomLp ψ a b‖ = ‖ψ‖ := by
  rw [waveletAtomLp_apply_of_ne_zero ψ ha b, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

/-- Compatibility of `waveletAtomLp` with `MemLp.toLp`. -/
theorem waveletAtomLp_toLp {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    waveletAtomLp (hψ.toLp ψ) a b = (hψ.cwtAtom ha b).toLp (cwtAtom ψ a b) := by
  apply Lp.ext
  have hqmp_t := (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving
  have hqmp_d := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha)
  have hae_comp : (fun t : ℝ ↦ (hψ.toLp ψ) ((t - b) / a)) =ᵐ[volume]
      fun t : ℝ ↦ ψ ((t - b) / a) := by
    filter_upwards [hqmp_t.ae_eq_comp (hqmp_d.ae_eq_comp hψ.coeFn_toLp)] with t ht
    simp only [Function.comp_apply, smul_eq_mul] at ht
    simpa only [div_eq_mul_inv, mul_comm (t - b) a⁻¹] using ht
  filter_upwards [coeFn_waveletAtomLp (hψ.toLp ψ) a b,
    (hψ.cwtAtom ha b).coeFn_toLp, hae_comp] with t ht1 ht2 ht3
  rw [ht1, ht2, cwtAtom_apply, cwtAtom_apply, ht3]

end WaveletAtoms

/-! ### 3. Continuous Wavelet Transform in Time and Frequency Domains -/

section CWTDefinitions

/-- Pointwise continuous wavelet transform
`(W_ψ f)(a, b) = ∫ t, f(t) * conj(ψ_{a, b}(t))`. -/
@[expose] def cwt (ψ f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t : ℝ, f t * starRingEnd ℂ (cwtAtom ψ a b t)

/-- Definitional unfolding of `MeasureTheory.cwt`. -/
theorem cwt_def (ψ f : ℝ → ℂ) (a b : ℝ) :
    cwt ψ f a b = ∫ t : ℝ, f t * starRingEnd ℂ (cwtAtom ψ a b t) := rfl

/-- Evaluation formula for `MeasureTheory.cwt`. -/
@[simp, grind =]
theorem cwt_apply (ψ f : ℝ → ℂ) (a b : ℝ) :
    cwt ψ f a b = ∫ t : ℝ, f t * starRingEnd ℂ (cwtAtom ψ a b t) := rfl

/-- At scale `a = 0`, `cwt ψ f 0 b` vanishes. -/
theorem cwt_zero_scale (ψ f : ℝ → ℂ) (b : ℝ) : cwt ψ f 0 b = 0 := by simp [cwt_apply]

/-- Hilbert-space continuous wavelet transform on `L²(ℝ)`:
`cwtLp ψ f a b = ⟪waveletAtomLp ψ a b, f⟫_ℂ`. -/
@[expose] def cwtLp (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) : ℂ :=
  ⟪waveletAtomLp ψ a b, f⟫_ℂ

/-- Definitional unfolding of `MeasureTheory.cwtLp`. -/
theorem cwtLp_def (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    cwtLp ψ f a b = ⟪waveletAtomLp ψ a b, f⟫_ℂ := rfl

/-- Evaluation formula for `MeasureTheory.cwtLp`. -/
@[simp, grind =]
theorem cwtLp_apply (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    cwtLp ψ f a b = ⟪waveletAtomLp ψ a b, f⟫_ℂ := rfl

/-- At scale `a = 0`, `cwtLp ψ f 0 b` vanishes. -/
theorem cwtLp_zero_scale (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (b : ℝ) :
    cwtLp ψ f 0 b = 0 := by simp [cwtLp_apply]

/-- Agreement of `cwtLp` and `cwt` on `L²(ℝ)` functions. -/
theorem cwtLp_toLp_eq_cwt {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2 volume) (hf : MemLp f 2 volume)
    (a b : ℝ) :
    cwtLp (hψ.toLp ψ) (hf.toLp f) a b = cwt ψ f a b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [cwtLp_apply, waveletAtomLp_toLp hψ ha b, L2.inner_def, cwt_apply]
    refine integral_congr_ae ?_
    filter_upwards [(hψ.cwtAtom ha b).coeFn_toLp, hf.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply]

/-- General Cauchy–Schwarz bound `‖cwtLp ψ f a b‖ ≤ ‖ψ‖ * ‖f‖`. -/
theorem norm_cwtLp_le_mul (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    ‖cwtLp ψ f a b‖ ≤ ‖ψ‖ * ‖f‖ := by
  by_cases ha : a = 0
  · subst ha; simp only [cwtLp_zero_scale, norm_zero]; positivity
  · rw [cwtLp_apply, ← norm_waveletAtomLp ψ ha b]
    exact norm_inner_le_norm (waveletAtomLp ψ a b) f

/-- Cauchy–Schwarz bound for an `L²`-normalized wavelet (`‖ψ‖ = 1`):
`‖cwtLp ψ f a b‖ ≤ ‖f‖` for all `a b : ℝ`. -/
theorem norm_cwtLp_le {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : ‖ψ‖ = 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    ‖cwtLp ψ f a b‖ ≤ ‖f‖ := by
  calc ‖cwtLp ψ f a b‖ ≤ ‖ψ‖ * ‖f‖ := norm_cwtLp_le_mul ψ f a b
    _ = ‖f‖ := by rw [hψ, one_mul]

/-- Angular-frequency transform of a dilated and translated wavelet atom:
`bochnerFourier (cwtAtom ψ a b) ω = |a|^{1/2} exp(-i b ω) bochnerFourier ψ (a * ω)`. -/
theorem bochnerFourier_cwtAtom (ψ : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b ω : ℝ) :
    bochnerFourier (cwtAtom ψ a b) ω =
      (Real.sqrt |a| : ℂ) * Complex.exp (-((b * ω : ℝ) : ℂ) * Complex.I) *
        bochnerFourier ψ (a * ω) := by
  rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul,
    cwtAtom_apply]
  rw [← integral_add_right_eq_self _ b]
  have hchg := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-((ω * (t + b) : ℝ) : ℂ) * Complex.I) *
      ((((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) * ψ ((t + b - b) / a))) a
  rw [abs_inv, Complex.real_smul] at hchg
  have hmul := congrArg (((|a| : ℝ) : ℂ) * ·) hchg
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (abs_ne_zero.mpr ha),
    Complex.ofReal_one, one_mul] at hmul
  rw [← hmul]
  simp_rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have hdiv : (a * u + b - b) / a = u := by field_simp [ha]; ring
  have hsqrt : ((|a| : ℝ) : ℂ) * (((Real.sqrt |a|)⁻¹ : ℝ) : ℂ) = (Real.sqrt |a| : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    calc |a| * (Real.sqrt |a|)⁻¹ = (Real.sqrt |a| * Real.sqrt |a|) * (Real.sqrt |a|)⁻¹ := by
          rw [Real.mul_self_sqrt (abs_nonneg a)]
      _ = Real.sqrt |a| := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (abs_pos.mpr ha)).ne' _
  have hexp : Complex.exp (-((ω * (a * u + b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((b * ω : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((a * ω * u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  dsimp only; rw [hdiv, hexp, ← hsqrt]; ring

/-- Angular-frequency representation of the continuous wavelet transform for `f, ψ ∈ L¹(ℝ) ∩ L²(ℝ)`
and `a ≠ 0`. -/
theorem cwt_eq_bochnerFourier {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hψ₂ : MemLp ψ 2 volume)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    cwt ψ f a b =
      ∫ ω : ℝ, bochnerFourier f ω * (Real.sqrt |a| : ℂ) *
        Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
        starRingEnd ℂ (bochnerFourier ψ (a * ω)) := by
  have hparseval := (hψ.cwtAtom ha b).integral_inner_bochnerFourier_eq
    (hψ₂.cwtAtom ha b) hf hf₂
  rw [cwt_apply]
  have hL : ∫ t : ℝ, ⟪cwtAtom ψ a b t, f t⟫_ℂ =
      ∫ t : ℝ, f t * starRingEnd ℂ (cwtAtom ψ a b t) :=
    integral_congr_ae (.of_forall fun t ↦ RCLike.inner_apply _ _)
  rw [← hL, ← hparseval]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, bochnerFourier_cwtAtom ψ ha b ω, map_mul, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-((b * ω : ℝ) : ℂ) * Complex.I) =
      ((b * ω : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj]; ring

end CWTDefinitions

/-! ### 4. Positive-Scale Gabor Bridges -/

section GaborBridges

/-- At positive scale `0 < a`, `cwtAtom ψ a b` coincides pointwise with
`Gabor.translateFun b (Gabor.dilateFun a ψ)`. -/
theorem cwtAtom_eq_translateFun_dilateFun (ψ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cwtAtom ψ a b = Gabor.translateFun b (Gabor.dilateFun a ψ) := by
  ext t
  simp [cwtAtom_apply, Gabor.translateFun_apply, Gabor.dilateFun_apply, abs_of_pos ha]

/-- At positive scale `0 < a`, `waveletAtomLp ψ a b` coincides with
`Gabor.translateLp b (Gabor.dilateLp a ha ψ)`. -/
theorem waveletAtomLp_eq_translateLp_dilateLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    waveletAtomLp ψ a b = Gabor.translateLp b (Gabor.dilateLp a ha ψ) := by
  rw [waveletAtomLp_apply_of_ne_zero ψ ha.ne' b, Gabor.dilateLp_def]

/-- At positive scale `0 < a`, `cwt ψ f a b` agrees with `Gabor.waveletTransform ψ f b a`
(note the swapped `(a, b)` vs. `(b, a)` argument order). -/
theorem cwt_eq_gabor_waveletTransform (ψ f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cwt ψ f a b = Gabor.waveletTransform ψ f b a := by
  rw [cwt_apply, Gabor.waveletTransform_apply, cwtAtom_eq_translateFun_dilateFun ψ ha b]
  rfl

/-- At positive scale `0 < a`, `cwtLp` on `toLp` representatives agrees with
`Gabor.waveletTransform ψ f b a`. -/
theorem cwtLp_toLp_eq_gabor_waveletTransform {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    (hf : MemLp f 2 volume) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cwtLp (hψ.toLp ψ) (hf.toLp f) a b = Gabor.waveletTransform ψ f b a := by
  rw [cwtLp_toLp_eq_cwt hψ hf a b, cwt_eq_gabor_waveletTransform ψ f ha b]

end GaborBridges

/-! ### 5. Full `L²(ℝ)` Fourier-CWT Kernel and Representation -/

section L2FourierCWT

/-- Unitary intertwiner identity on `L²(ℝ)`: the Bochner–Plancherel transform sends the wavelet
atom `waveletAtomLp ψ a b` to a frequency modulation of the inverse dilation of
`Lp.bochnerPlancherelEquiv ℝ ℂ ψ`. -/
theorem bochnerPlancherelEquiv_waveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Lp.bochnerPlancherelEquiv ℝ ℂ (waveletAtomLp ψ a b) =
      Gabor.modulateLp (-b / (2 * Real.pi))
        (Lp.dilateLinearIsometryEquiv ℝ ℂ a ha (Lp.bochnerPlancherelEquiv ℝ ℂ ψ)) := by
  let L : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun g ↦ Lp.bochnerPlancherelEquiv ℝ ℂ
      (Gabor.translateLp b (Lp.dilateLinearIsometryEquiv ℝ ℂ a⁻¹ (inv_ne_zero ha) g))
  let R : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun g ↦ Gabor.modulateLp (-b / (2 * Real.pi))
      (Lp.dilateLinearIsometryEquiv ℝ ℂ a ha (Lp.bochnerPlancherelEquiv ℝ ℂ g))
  have hL_cont : Continuous L :=
    (Lp.bochnerPlancherelEquiv ℝ ℂ).continuous.comp
      ((Gabor.translateLp b).continuous.comp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ a⁻¹ (inv_ne_zero ha)).continuous)
  have hR_cont : Continuous R :=
    (Gabor.modulateLp (-b / (2 * Real.pi))).continuous.comp
      ((Lp.dilateLinearIsometryEquiv ℝ ℂ a ha).continuous.comp
        (Lp.bochnerPlancherelEquiv ℝ ℂ).continuous)
  have heq : L ψ = R ψ := by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := (2 : ℝ≥0∞))
      ENNReal.ofNat_ne_top (μ := (volume : Measure ℝ))
    refine hdense.induction_on ψ (isClosed_eq hL_cont hR_cont) fun φ ↦ ?_
    dsimp only [L, R]
    have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
    have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 (by norm_num) volume
    have htoLp : SchwartzMap.toLpCLM ℝ ℂ 2 volume φ = hφ2.toLp (φ : ℝ → ℂ) := by
      rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_of_ne_zero _ (by norm_num)]
    rw [htoLp, ← waveletAtomLp_apply_of_ne_zero (hφ2.toLp (φ : ℝ → ℂ)) ha b,
      waveletAtomLp_toLp hφ2 ha b]
    apply Lp.ext
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha
    have haeL := (hφ1.cwtAtom ha b).coeFn_bochnerPlancherelEquiv_toLp (hφ2.cwtAtom ha b)
    have haeR1 := Gabor.coeFn_modulateLp (-b / (2 * Real.pi))
      (Lp.dilateLinearIsometryEquiv ℝ ℂ a ha (Lp.bochnerPlancherelEquiv ℝ ℂ (hφ2.toLp (φ : ℝ → ℂ))))
    have haeR2 := Lp.coeFn_dilateLinearIsometryEquiv a ha
      (Lp.bochnerPlancherelEquiv ℝ ℂ (hφ2.toLp (φ : ℝ → ℂ)))
    have haeR3 := hqmp.ae_eq_comp (hφ1.coeFn_bochnerPlancherelEquiv_toLp hφ2)
    filter_upwards [haeL, haeR1, haeR2, haeR3] with ω hωL hωR1 hωR2 hωR3
    simp only [Function.comp_apply, Gabor.modulateFun_apply, Module.finrank_self ℝ, Nat.cast_one,
      smul_eq_mul, Complex.real_smul] at hωR1 hωR2 hωR3
    rw [hωL, hωR1, hωR2, hωR3, bochnerFourier_cwtAtom (φ : ℝ → ℂ) ha b ω]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-b / (2 * Real.pi) : ℝ) : ℂ) * (ω : ℂ)) =
        Complex.exp (-((b * ω : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; field_simp [hpi]
    have hsqrt : ((|a| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = (Real.sqrt |a| : ℂ) := by
      congr 1; exact (Real.sqrt_eq_rpow |a|).symm
    rw [hexp, hsqrt]; ring
  simpa only [L, R, waveletAtomLp_apply_of_ne_zero ψ ha b] using heq

/-- Almost-everywhere angular-frequency formula for `Lp.bochnerPlancherelEquiv ℝ ℂ` applied to
`waveletAtomLp ψ a b`, valid for every `ψ : Lp ℂ 2 volume` without any `L¹` hypothesis. -/
theorem coeFn_bochnerPlancherelEquiv_waveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ (waveletAtomLp ψ a b)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦
        (Real.sqrt |a| : ℂ) * Complex.exp (-((b * ω : ℝ) : ℂ) * Complex.I) *
          (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ ψ) : ℝ → ℂ) (a * ω) := by
  rw [bochnerPlancherelEquiv_waveletAtomLp ψ ha b]
  filter_upwards [Gabor.coeFn_modulateLp (-b / (2 * Real.pi))
      (Lp.dilateLinearIsometryEquiv ℝ ℂ a ha (Lp.bochnerPlancherelEquiv ℝ ℂ ψ)),
    Lp.coeFn_dilateLinearIsometryEquiv a ha (Lp.bochnerPlancherelEquiv ℝ ℂ ψ)] with ω hω1 hω2
  simp only [Gabor.modulateFun_apply, Module.finrank_self ℝ, Nat.cast_one, smul_eq_mul,
    Complex.real_smul] at hω1 hω2
  rw [hω1, hω2]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * ((-b / (2 * Real.pi) : ℝ) : ℂ) * (ω : ℂ)) =
        Complex.exp (-((b * ω : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; field_simp [hpi]
  have hsqrt : ((|a| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = (Real.sqrt |a| : ℂ) := by
    congr 1; exact (Real.sqrt_eq_rpow |a|).symm
  rw [hexp, hsqrt]; ring

/-- Angular-frequency CWT kernel on full `L²(ℝ)`:
`cwtFreqKernelLp ψ f a ω = (2π)^{1/2} |a|^{1/2} (Φ_B f)(ω) conj((Φ_B ψ)(a * ω))`. -/
@[expose] def cwtFreqKernelLp (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (a ω : ℝ) : ℂ :=
  (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
    (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω *
    starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω))

/-- Definitional unfolding of `MeasureTheory.cwtFreqKernelLp`. -/
theorem cwtFreqKernelLp_def (ψ f : Lp ℂ 2 (volume : Measure ℝ)) (a ω : ℝ) :
    cwtFreqKernelLp ψ f a ω =
      (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) ω *
        starRingEnd ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) := rfl

/-- For any `ψ, f ∈ L²(ℝ)` and nonzero scale `a ≠ 0`, `cwtFreqKernelLp ψ f a` is integrable. -/
theorem integrable_cwtFreqKernelLp (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : a ≠ 0) :
    Integrable (cwtFreqKernelLp ψ f a) volume := by
  have hFf : MemLp (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) 2 volume := Lp.memLp _
  have hFψ : MemLp (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) 2 volume := Lp.memLp _
  have hFψ_dil :
      MemLp (fun ω : ℝ ↦ (Lp.bochnerPlancherelEquiv ℝ ℂ ψ : ℝ → ℂ) (a * ω)) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]; simp_rw [← smul_eq_mul]
    rw [eLpNorm_comp_smul_two hFψ.aestronglyMeasurable ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFψ.eLpNorm_lt_top
  refine ((hFf.integrable_mul hFψ_dil.star).const_mul
    (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ)).congr (.of_forall fun ω ↦ ?_)
  rw [cwtFreqKernelLp_def]; simp [mul_assoc]

/-- Inverse Bochner–Fourier transform of `cwtFreqKernelLp ψ f a` recovers `cwtLp ψ f a b` for
all `ψ, f ∈ L²(ℝ)`, `a ≠ 0`, and `b ∈ ℝ` without any `L¹` assumption. -/
theorem bochnerFourierInv_cwtFreqKernelLp_eq (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    bochnerFourierInv (cwtFreqKernelLp ψ f a) b = cwtLp ψ f a b := by
  rw [cwtLp_apply, ← Lp.inner_bochnerPlancherelEquiv (waveletAtomLp ψ a b) f, L2.inner_def,
    bochnerFourierInv_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bochnerPlancherelEquiv_waveletAtomLp ψ ha b] with ω hω
  rw [cwtFreqKernelLp_def, hω, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-((b * ω : ℝ) : ℂ) * Complex.I) =
      ((b * ω : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  have hpi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hcoeff : (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt |a| : ℝ) : ℂ) = (Real.sqrt |a| : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_assoc, hpi, one_mul]
  rw [hconj, ← hcoeff]; ring

end L2FourierCWT

end MeasureTheory

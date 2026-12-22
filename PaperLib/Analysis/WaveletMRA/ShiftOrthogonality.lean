module

public import PaperLib.Analysis.Gabor.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Shift Orthogonality, Spectral Periodization, and QMF Identities

Reusable Fourier-domain theory of integer-shift orthonormal systems in
$L^2(\mathbb{R}, \mathbb{C})$, $2\pi$-periodization of integrable functions, Mallat–Meyer
spectral periodization brackets, two-scale refinement and quadrature mirror filter (QMF)
identities, canonical QMF polyphase matrices and high-pass filters, anti-periodic Fourier
coefficient vanishing, and concrete Haar scaling and QMF witnesses.

## Main declarations

* **Angular-frequency translation law**:
  `MeasureTheory.bochnerPlancherelEquiv_translateLp`,
  `MeasureTheory.inner_translateLp_translateLp`,
  `MeasureTheory.inner_translateLp_eq_integral`.
* **$2\pi$-periodization & spectral brackets**:
  `MeasureTheory.periodizeTwoPi`, `MeasureTheory.periodizeTwoPi_def`,
  `MeasureTheory.periodizeTwoPi_apply`, `MeasureTheory.periodizeTwoPi_add_two_pi`,
  `MeasureTheory.periodizeTwoPi_periodic`, `MeasureTheory.ae_summable_norm_periodizeTwoPi`,
  `MeasureTheory.ae_summable_periodizeTwoPi`, `MeasureTheory.integrableOn_periodizeTwoPi_Ioc`,
  `MeasureTheory.integral_periodizeTwoPi_Ioc`,
  `MeasureTheory.integral_exp_mul_periodizeTwoPi_Ioc`,
  `MeasureTheory.spectralPeriodization`, `MeasureTheory.spectralPeriodizationNormSq`,
  `MeasureTheory.spectralPeriodization_self`, `MeasureTheory.fourierCoeffOn_spectralPeriodization`.
* **Mallat–Meyer shift orthogonality & orthonormality**:
  `MeasureTheory.forall_inner_translateLp_eq_zero_iff`,
  `MeasureTheory.orthonormal_translateLp_iff_spectralPeriodizationNormSq`,
  `MeasureTheory.orthonormal_translateLp_iff_fourierTransform`.
* **Two-scale refinement, QMF identities & anti-periodic Fourier coefficients**:
  `MeasureTheory.qmf_norm_sq_add_shift_pi`,
  `MeasureTheory.qmf_cross_orthogonality_iff`,
  `MeasureTheory.qmf_wavelet_orthonormal_iff`,
  `MeasureTheory.qmfPolyphaseMatrix`,
  `MeasureTheory.qmfPolyphaseMatrix_mul_conjTranspose_eq_one_iff`,
  `MeasureTheory.canonicalHighPass`, `MeasureTheory.canonicalHighPass_periodic`,
  `MeasureTheory.canonicalHighPass_qmf_unitary`,
  `MeasureTheory.fourierCoeffOn_two_mul_eq_zero_of_antiperiodic`.
* **Concrete non-vacuity witnesses**:
  `MeasureTheory.haarScalingLp`, `MeasureTheory.orthonormal_translateLp_haarScalingLp`,
  `MeasureTheory.spectralPeriodizationNormSq_haarScalingLp`,
  `MeasureTheory.not_orthonormal_translateLp_zero`,
  `MeasureTheory.haarLowPassFilter`, `MeasureTheory.haarLowPassFilter_qmf_unitary`.

## References

* Vikash K. Sahu, Waseem Z. Lone, Amit K. Verma, *Special-Affine Wavelets: Multi-Resolution
  Analysis and Function Approximation in L^2(R)*, arXiv:2510.09612 (2025) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Matrix ComplexConjugate

namespace MeasureTheory

/-! ### Private partition, parity-splitting, and periodicity helpers -/

section Helpers

private lemma iUnion_Ioc_two_pi :
    (⋃ k : ℤ, Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))) = Set.univ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ?_⟩
  refine ⟨⌈x / (2 * Real.pi)⌉ - 1, ?_, ?_⟩
  · push_cast
    have hlt : (⌈x / (2 * Real.pi)⌉ : ℝ) - 1 < x / (2 * Real.pi) := by
      linarith [Int.ceil_lt_add_one (x / (2 * Real.pi))]
    exact (lt_div_iff₀' h2pi).mp hlt
  · push_cast
    rw [sub_add_cancel]
    exact (div_le_iff₀' h2pi).mp (Int.le_ceil (x / (2 * Real.pi)))

private lemma pairwiseDisjoint_Ioc_two_pi :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : (j : ℝ) < (k : ℝ) + 1 := by nlinarith
  have h2 : (k : ℝ) < (j : ℝ) + 1 := by nlinarith
  have h1' : j < k + 1 := by exact_mod_cast h1
  have h2' : k < j + 1 := by exact_mod_cast h2
  omega

private lemma preimage_add_two_pi_Ioc (k : ℤ) :
    (fun ξ : ℝ ↦ ξ + 2 * Real.pi * (k : ℝ)) ⁻¹'
        Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)) =
      Set.Ioc 0 (2 * Real.pi) := by
  ext ξ
  simp only [mem_preimage, mem_Ioc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma setLIntegral_Ioc_two_pi_shift (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)), f x ∂volume =
      ∫⁻ ξ in Set.Ioc 0 (2 * Real.pi), f (ξ + 2 * Real.pi * (k : ℝ)) ∂volume := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * (k : ℝ))
  have hemb := (MeasurableEquiv.addRight (2 * Real.pi * (k : ℝ))).measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hemb f, preimage_add_two_pi_Ioc]

private lemma setIntegral_Ioc_two_pi_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℤ) :
    ∫ x in Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)), f x ∂volume =
      ∫ ξ in Set.Ioc 0 (2 * Real.pi), f (ξ + 2 * Real.pi * (k : ℝ)) ∂volume := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * (k : ℝ))
  have hemb := (MeasurableEquiv.addRight (2 * Real.pi * (k : ℝ))).measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb f, preimage_add_two_pi_Ioc]

private lemma integrableOn_Ioc_two_pi_shift {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Integrable f volume) (k : ℤ) :
    IntegrableOn (fun ξ : ℝ ↦ f (ξ + 2 * Real.pi * (k : ℝ))) (Set.Ioc 0 (2 * Real.pi)) volume := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * (k : ℝ))
  have hemb := (MeasurableEquiv.addRight (2 * Real.pi * (k : ℝ))).measurableEmbedding
  rw [← preimage_add_two_pi_Ioc k]
  exact (hmp.integrableOn_comp_preimage hemb).mpr hf.integrableOn

private lemma aemeasurable_enorm_shift {h : ℝ → ℂ} (hh : Integrable h volume) (k : ℤ) :
    AEMeasurable (fun ξ : ℝ ↦ ‖h (ξ + 2 * Real.pi * (k : ℝ))‖ₑ)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
  (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_add_right (volume : Measure ℝ)
      (2 * Real.pi * (k : ℝ))).quasiMeasurePreserving).restrict.eNorm

private lemma ae_of_ae_restrict_Ioc_two_pi {P : ℝ → Prop}
    (hper : ∀ (ξ : ℝ) (m : ℤ), P (ξ + 2 * Real.pi * (m : ℝ)) ↔ P ξ)
    (hI : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), P ξ) :
    ∀ᵐ ξ ∂volume, P ξ := by
  rw [ae_iff] at hI ⊢
  have hsub : {ξ : ℝ | ¬ P ξ} =
      ⋃ m : ℤ, ({ξ : ℝ | ¬ P ξ} ∩
        Set.Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) := by
    rw [← Set.inter_iUnion, iUnion_Ioc_two_pi, Set.inter_univ]
  rw [hsub]
  refine measure_iUnion_null fun m ↦ ?_
  have hpre : (fun ξ : ℝ ↦ ξ + 2 * Real.pi * (m : ℝ)) ⁻¹'
      ({ξ : ℝ | ¬ P ξ} ∩ Set.Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) =
      {ξ : ℝ | ¬ P ξ} ∩ Set.Ioc 0 (2 * Real.pi) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨hn, h1, h2⟩
      exact ⟨fun h ↦ hn ((hper ξ m).mpr h), by linarith, by linarith⟩
    · rintro ⟨hn, h1, h2⟩
      exact ⟨fun h ↦ hn ((hper ξ m).mp h), by linarith, by linarith⟩
  rw [← measure_preimage_add_right (volume : Measure ℝ) (2 * Real.pi * (m : ℝ)), hpre,
    ← Measure.restrict_apply' measurableSet_Ioc]
  exact hI

private lemma periodic_add_two_pi_mul_int {α : Type*} {f : ℝ → α}
    (hf : Function.Periodic f (2 * Real.pi)) (ξ : ℝ) (k : ℤ) :
    f (ξ + 2 * Real.pi * (k : ℝ)) = f ξ := by
  have hz := hf.int_mul k ξ
  simpa only [mul_comm (k : ℝ) (2 * Real.pi)] using hz

private lemma exp_I_mul_int_add_two_pi (m k : ℤ) (ξ : ℝ) :
    Complex.exp ((((m : ℝ) * (ξ + 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by
  have hexp :
      ((((m : ℝ) * (ξ + 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I) +
          ((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma ae_iff_ae_comp_mul_left {c : ℝ} (hc : c ≠ 0) {P : ℝ → Prop} :
    (∀ᵐ η ∂volume, P η) ↔ ∀ᵐ ξ ∂volume, P (c * ξ) := by
  constructor
  · intro h
    simpa only [smul_eq_mul] using
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae h
  · intro h
    have hinv :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)).ae h
    filter_upwards [hinv] with η hη
    simpa only [smul_eq_mul, mul_inv_cancel_left₀ hc] using hη

private lemma tsum_int_even_odd {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' r : ℤ, f (2 * r)) + ∑' r : ℤ, f (2 * r + 1) := by
  let eEven : ℤ ≃ {k : ℤ | k % 2 = 0} :=
    ⟨fun r ↦ ⟨2 * r, by simp [Set.mem_ofPred_eq]⟩, fun k ↦ k.val / 2, fun r ↦ by dsimp; omega,
      fun ⟨k, hk⟩ ↦ Subtype.ext (by simp only [Set.mem_ofPred_eq] at hk; dsimp; omega)⟩
  let eOdd : ℤ ≃ {k : ℤ | k % 2 ≠ 0} :=
    ⟨fun r ↦ ⟨2 * r + 1, by simp [Set.mem_ofPred_eq]⟩, fun k ↦ (k.val - 1) / 2,
      fun r ↦ by dsimp; omega,
      fun ⟨k, hk⟩ ↦ Subtype.ext (by simp only [Set.mem_ofPred_eq] at hk; dsimp; omega)⟩
  have h1 : Summable (fun r : ℤ ↦ f (2 * r)) :=
    hf.comp_injective fun a b hab ↦ by omega
  have h2 : Summable (fun r : ℤ ↦ f (2 * r + 1)) :=
    hf.comp_injective fun a b hab ↦ by omega
  have hEv : HasSum ({k : ℤ | k % 2 = 0}.indicator f) (∑' r : ℤ, f (2 * r)) :=
    (hasSum_subtype_iff_indicator (s := {k : ℤ | k % 2 = 0})).mp
      (eEven.hasSum_iff.mp h1.hasSum)
  have hOd : HasSum ({k : ℤ | k % 2 ≠ 0}.indicator f) (∑' r : ℤ, f (2 * r + 1)) :=
    (hasSum_subtype_iff_indicator (s := {k : ℤ | k % 2 ≠ 0})).mp
      (eOdd.hasSum_iff.mp h2.hasSum)
  refine ((hEv.add hOd).congr_fun fun k ↦ ?_).tsum_eq
  by_cases hk : k % 2 = 0
  · rw [Set.indicator_of_mem hk, Set.indicator_of_notMem (not_not.mpr hk), add_zero]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_mem hk, zero_add]

private lemma ae_eq_zero_of_periodic_of_forall_fourierCoeffOn_eq_zero {F : ℝ → ℂ}
    (hper : Function.Periodic F (2 * Real.pi))
    (hint : IntegrableOn F (Set.Ioc 0 (2 * Real.pi)) volume)
    (hcoeff : ∀ n : ℤ, AddCircle.fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) F n = 0) :
    F =ᵐ[volume] 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hF1 : MemLp F 1 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
    rw [zero_add, memLp_one_iff_integrable]
    exact hint
  have hlift_int : Integrable (AddCircle.liftIoc (2 * Real.pi) 0 F) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp hF1.memLp_liftIoc.haarAddCircle
  have hlift_coeff : ∀ n : ℤ, AddCircle.fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 F) n =
      0 := by
    intro n
    rw [AddCircle.fourierCoeff_liftIoc_eq]
    simpa only [zero_add] using hcoeff n
  have hlift_zero_haar :
      AddCircle.liftIoc (2 * Real.pi) 0 F =ᵐ[AddCircle.haarAddCircle] 0 :=
    hlift_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hlift_coeff
  have hlift_zero_vol :
      AddCircle.liftIoc (2 * Real.pi) 0 F =ᵐ[(volume : Measure (AddCircle (2 * Real.pi)))] 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    change ∀ᵐ x ∂(ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle),
      AddCircle.liftIoc (2 * Real.pi) 0 F x = 0
    have hnull : AddCircle.haarAddCircle {a | ¬AddCircle.liftIoc (2 * Real.pi) 0 F a = 0} = 0 :=
      ae_iff.mp (hlift_zero_haar.mono fun _ ha ↦ ha)
    rw [ae_iff, smul_apply, smul_eq_mul, hnull, mul_zero]
  have hmk := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).quasiMeasurePreserving
  have hIoc_zero : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), F ξ = 0 := by
    have hcomp := hmk.ae_eq_comp hlift_zero_vol
    rw [zero_add] at hcomp
    filter_upwards [hcomp, ae_restrict_mem measurableSet_Ioc] with ξ hξ hmem
    simpa only [Function.comp_apply, Pi.zero_apply, AddCircle.liftIoc_zero_coe_apply hmem] using hξ
  exact ae_of_ae_restrict_Ioc_two_pi (P := fun ξ ↦ F ξ = 0)
    (fun ξ m ↦ by rw [periodic_add_two_pi_mul_int hper ξ m]) hIoc_zero

end Helpers

/-! ### 1. Angular-frequency Fourier action on translations -/

section FourierTranslation

/-- Angular-frequency Bochner–Plancherel action on `L²` translations:
`(𝓕_B (T_a f))(ξ) = exp (-i a ξ) * (𝓕_B f)(ξ)` almost everywhere on `ℝ`. -/
theorem bochnerPlancherelEquiv_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.bochnerPlancherelEquiv ℝ ℂ (Gabor.translateLp a f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-(((a * ξ : ℝ) : ℂ) * Complex.I)) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := inv_ne_zero hpi
  have htr : Gabor.translateLp a f = Gabor.timeFreqShiftLp a 0 f := by
    rw [Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
  have hFT : Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp a f) =
      Gabor.timeFreqShiftLp 0 (-a) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
    rw [htr, Gabor.fourierTransform_timeFreqShiftLp]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hBP : Lp.bochnerPlancherelEquiv ℝ ℂ (Gabor.translateLp a f) =
      Gabor.modulateLp ((2 * Real.pi)⁻¹ * (-a)) (Lp.bochnerPlancherelEquiv ℝ ℂ f) := by
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply, hFT,
      Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp hc, zero_div,
      Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero]
    rfl
  rw [hBP]
  filter_upwards [Gabor.coeFn_modulateLp ((2 * Real.pi)⁻¹ * (-a))
    (Lp.bochnerPlancherelEquiv ℝ ℂ f)] with ξ hξ
  rw [hξ, Gabor.modulateFun_apply]
  congr 2
  push_cast
  have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  field_simp [hpiC]

/-- Translation invariance of the `L²(ℝ, ℂ)` inner product under integer shifts:
`⟪T_n f, T_m g⟫ = ⟪T_{n - m} f, g⟫`. -/
theorem inner_translateLp_translateLp (f g : Lp ℂ 2 (volume : Measure ℝ)) (n m : ℤ) :
    ⟪Gabor.translateLp (n : ℝ) f, Gabor.translateLp (m : ℝ) g⟫_ℂ =
      ⟪Gabor.translateLp (((n - m : ℤ) : ℝ)) f, g⟫_ℂ := by
  have hn : Gabor.translateLp (n : ℝ) f =
      Gabor.translateLp (m : ℝ) (Gabor.translateLp (((n - m : ℤ) : ℝ)) f) := by
    rw [← Gabor.translateLp_add,
      show (m : ℝ) + ((n - m : ℤ) : ℝ) = (n : ℝ) by push_cast; ring]
  rw [hn, (Gabor.translateLp (m : ℝ)).inner_map_map]

/-- Spectral inner-product formula for integer translations in `L²(ℝ, ℂ)`:
`⟪T_m f, g⟫ = ∫ ξ, exp (i m ξ) * (conj (𝓕_B f)(ξ) * (𝓕_B g)(ξ))`. -/
theorem inner_translateLp_eq_integral (f g : Lp ℂ 2 (volume : Measure ℝ)) (m : ℤ) :
    ⟪Gabor.translateLp (m : ℝ) f, g⟫_ℂ =
      ∫ ξ : ℝ, Complex.exp ((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
        (star ((Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ g) ξ) := by
  rw [← Lp.inner_bochnerPlancherelEquiv, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bochnerPlancherelEquiv_translateLp (m : ℝ) f] with ξ hξ
  rw [RCLike.inner_apply', hξ, map_mul, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I)) =
      ((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I) := by
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  rw [hconj, RCLike.star_def, mul_assoc]

end FourierTranslation

/-! ### 2. `2π`-Periodization of `L¹(ℝ, ℂ)` functions and spectral periodization -/

section Periodization

/-- The `2π`-periodization of `h : ℝ → ℂ`, given by `ξ ↦ ∑' k : ℤ, h (ξ + 2π k)`. -/
def periodizeTwoPi (h : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∑' k : ℤ, h (ξ + 2 * Real.pi * (k : ℝ))

/-- Definitional unfolding of `periodizeTwoPi`. -/
theorem periodizeTwoPi_def (h : ℝ → ℂ) (ξ : ℝ) :
    periodizeTwoPi h ξ = ∑' k : ℤ, h (ξ + 2 * Real.pi * (k : ℝ)) := by
  rfl

/-- Evaluation formula for `periodizeTwoPi`. -/
@[simp, grind =]
theorem periodizeTwoPi_apply (h : ℝ → ℂ) (ξ : ℝ) :
    periodizeTwoPi h ξ = ∑' k : ℤ, h (ξ + 2 * Real.pi * (k : ℝ)) := by
  rfl

/-- Translation invariance of `periodizeTwoPi h` by `2π`. -/
theorem periodizeTwoPi_add_two_pi (h : ℝ → ℂ) (ξ : ℝ) :
    periodizeTwoPi h (ξ + 2 * Real.pi) = periodizeTwoPi h ξ := by
  rw [periodizeTwoPi_def, periodizeTwoPi_def, ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Equiv.coe_addRight]
  congr 1
  push_cast
  ring

/-- `periodizeTwoPi h` is `2π`-periodic on `ℝ`. -/
theorem periodizeTwoPi_periodic (h : ℝ → ℂ) : Function.Periodic (periodizeTwoPi h) (2 * Real.pi) :=
  periodizeTwoPi_add_two_pi h

private lemma lintegral_tsum_enorm_Ioc_two_pi {h : ℝ → ℂ} (hh : Integrable h volume) :
    ∫⁻ ξ in Set.Ioc 0 (2 * Real.pi),
        ∑' k : ℤ, ‖h (ξ + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume =
      ∫⁻ x : ℝ, ‖h x‖ₑ ∂volume := by
  rw [lintegral_tsum (aemeasurable_enorm_shift hh)]
  simp_rw [← setLIntegral_Ioc_two_pi_shift (fun x ↦ ‖h x‖ₑ)]
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwiseDisjoint_Ioc_two_pi,
    iUnion_Ioc_two_pi, setLIntegral_univ]

/-- For every integrable `h : ℝ → ℂ`, the `2π`-periodization series converges absolutely almost
everywhere on `ℝ`. -/
theorem ae_summable_norm_periodizeTwoPi {h : ℝ → ℂ} (hh : Integrable h volume) :
    ∀ᵐ ξ ∂volume, Summable (fun k : ℤ ↦ ‖h (ξ + 2 * Real.pi * (k : ℝ))‖) := by
  have hlt : ∫⁻ ξ in Set.Ioc 0 (2 * Real.pi),
      ∑' k : ℤ, ‖h (ξ + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume ≠ ⊤ := by
    rw [lintegral_tsum_enorm_Ioc_two_pi hh]
    exact hh.2.ne
  have hI : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      Summable (fun k : ℤ ↦ ‖h (ξ + 2 * Real.pi * (k : ℝ))‖) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum (aemeasurable_enorm_shift hh)) hlt] with ξ hξ
    have hnn : Summable (fun k : ℤ ↦ (‖h (ξ + 2 * Real.pi * (k : ℝ))‖₊ : ℝ)) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
      simpa only [eNorm_eq_nnNorm] using hξ.ne
    simpa only [coe_nnNorm] using hnn
  refine ae_of_ae_restrict_Ioc_two_pi (fun ξ m ↦ ?_) hI
  rw [← (Equiv.addLeft m).summable_iff (f := fun k : ℤ ↦ ‖h (ξ + 2 * Real.pi * (k : ℝ))‖)]
  refine summable_congr fun k ↦ ?_
  dsimp only [Function.comp_apply, Equiv.coe_addLeft]
  congr 2
  push_cast
  ring

/-- For every integrable `h : ℝ → ℂ`, the `2π`-periodization series is summable almost everywhere
on `ℝ`. -/
theorem ae_summable_periodizeTwoPi {h : ℝ → ℂ} (hh : Integrable h volume) :
    ∀ᵐ ξ ∂volume, Summable (fun k : ℤ ↦ h (ξ + 2 * Real.pi * (k : ℝ))) :=
  (ae_summable_norm_periodizeTwoPi hh).mono fun _ hsum ↦ hsum.of_norm

/-- The `2π`-periodization of an integrable function on `ℝ` is integrable on `(0, 2π]`. -/
theorem integrableOn_periodizeTwoPi_Ioc {h : ℝ → ℂ} (hh : Integrable h volume) :
    IntegrableOn (periodizeTwoPi h) (Set.Ioc 0 (2 * Real.pi)) volume := by
  have hsum_norm : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      Summable (fun k : ℤ ↦ ‖h (ξ + 2 * Real.pi * (k : ℝ))‖) :=
    ae_restrict_of_ae (ae_summable_norm_periodizeTwoPi hh)
  have hmeas_sum : AEStronglyMeasurable (periodizeTwoPi h)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (N : ℕ) (ξ : ℝ) ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, h (ξ + 2 * Real.pi * (k : ℝ)))
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (integrableOn_Ioc_two_pi_shift hh k).aestronglyMeasurable) ?_
    filter_upwards [hsum_norm] with ξ hξ
    have hhs := hξ.of_norm.hasSum
    refine hhs.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦ ?_⟩)
    have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨hmeas_sum, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    ∫⁻ ξ in Set.Ioc 0 (2 * Real.pi), ‖periodizeTwoPi h ξ‖ₑ ∂volume
        ≤ ∫⁻ ξ in Set.Ioc 0 (2 * Real.pi),
            ∑' k : ℤ, ‖h (ξ + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsum_norm] with ξ hξ
          have hle : ‖periodizeTwoPi h ξ‖ ≤ ∑' k : ℤ, ‖h (ξ + 2 * Real.pi * (k : ℝ))‖ :=
            norm_tsum_le_tsum_norm hξ
          have htsum_eq : ENNReal.ofReal (∑' k : ℤ, ‖h (ξ + 2 * Real.pi * (k : ℝ))‖) =
              ∑' k : ℤ, ‖h (ξ + 2 * Real.pi * (k : ℝ))‖ₑ := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hξ]
            exact tsum_congr fun k ↦ ofReal_norm _
          rw [← ofReal_norm, ← htsum_eq]
          exact ENNReal.ofReal_le_ofReal hle
    _ = ∫⁻ x : ℝ, ‖h x‖ₑ ∂volume := lintegral_tsum_enorm_Ioc_two_pi hh
    _ < ⊤ := hh.2

/-- Folding identity: the integral of `periodizeTwoPi h` over `(0, 2π]` equals the global integral
of `h` over `ℝ`. -/
theorem integral_periodizeTwoPi_Ioc {h : ℝ → ℂ} (hh : Integrable h volume) :
    ∫ ξ in Set.Ioc 0 (2 * Real.pi), periodizeTwoPi h ξ = ∫ ξ : ℝ, h ξ := by
  have hsum_norm :
      Summable (fun k : ℤ ↦ ∫ ξ in Set.Ioc 0 (2 * Real.pi), ‖h (ξ + 2 * Real.pi * (k : ℝ))‖) := by
    have hs := (hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc) pairwiseDisjoint_Ioc_two_pi
      (by rw [iUnion_Ioc_two_pi]; exact hh.norm.integrableOn)).summable
    exact hs.congr fun k ↦ setIntegral_Ioc_two_pi_shift (fun x ↦ ‖h x‖) k
  simp_rw [periodizeTwoPi_def]
  rw [← integral_tsum_of_summable_integral_norm
    (fun k ↦ integrableOn_Ioc_two_pi_shift hh k) hsum_norm]
  simp_rw [← setIntegral_Ioc_two_pi_shift h]
  rw [← integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc) pairwiseDisjoint_Ioc_two_pi
    (by rw [iUnion_Ioc_two_pi]; exact hh.integrableOn), iUnion_Ioc_two_pi, setIntegral_univ]

/-- Modulated folding identity: for `h ∈ L¹(ℝ, ℂ)` and `m : ℤ`, integrating `exp (i m ξ) * h ξ`
over `ℝ` equals integrating `exp (i m ξ) * periodizeTwoPi h ξ` over `(0, 2π]`. -/
theorem integral_exp_mul_periodizeTwoPi_Ioc {h : ℝ → ℂ} (hh : Integrable h volume) (m : ℤ) :
    ∫ ξ in Set.Ioc 0 (2 * Real.pi),
        Complex.exp ((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I) * periodizeTwoPi h ξ =
      ∫ ξ : ℝ, Complex.exp ((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I) * h ξ := by
  have hmul : Integrable (fun ξ : ℝ ↦
      Complex.exp ((((m : ℝ) * ξ : ℝ) : ℂ) * Complex.I) * h ξ) volume := by
    refine hh.norm.mono'
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_periodizeTwoPi_Ioc hmul]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  rw [periodizeTwoPi_apply, periodizeTwoPi_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [exp_I_mul_int_add_two_pi]

/-- The spectral periodization bracket `[f, g]_B(ξ) = ∑' k : ℤ, conj (𝓕_B f)(ξ + 2π k) *
(𝓕_B g)(ξ + 2π k)` of two functions `f, g ∈ L²(ℝ, ℂ)`. -/
def spectralPeriodization (f g : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) : ℂ :=
  periodizeTwoPi (fun t ↦
    star ((Lp.bochnerPlancherelEquiv ℝ ℂ f) t) * (Lp.bochnerPlancherelEquiv ℝ ℂ g) t) ξ

/-- Definitional unfolding of `spectralPeriodization`. -/
theorem spectralPeriodization_def (f g : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    spectralPeriodization f g ξ =
      periodizeTwoPi (fun t ↦
        star ((Lp.bochnerPlancherelEquiv ℝ ℂ f) t) * (Lp.bochnerPlancherelEquiv ℝ ℂ g) t) ξ := by
  rfl

/-- Evaluation formula for `spectralPeriodization`. -/
@[simp, grind =]
theorem spectralPeriodization_apply (f g : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    spectralPeriodization f g ξ =
      ∑' k : ℤ, star ((Lp.bochnerPlancherelEquiv ℝ ℂ f) (ξ + 2 * Real.pi * (k : ℝ))) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ g) (ξ + 2 * Real.pi * (k : ℝ)) := by
  rfl

/-- `spectralPeriodization f g` is `2π`-periodic. -/
theorem spectralPeriodization_add_two_pi (f g : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    spectralPeriodization f g (ξ + 2 * Real.pi) = spectralPeriodization f g ξ :=
  periodizeTwoPi_add_two_pi _ ξ

/-- The spectral product `t ↦ star ((𝓕_B f) t) * (𝓕_B g) t` is integrable on `ℝ`. -/
theorem integrable_star_mul_bochnerPlancherelEquiv (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun t : ℝ ↦
      star ((Lp.bochnerPlancherelEquiv ℝ ℂ f) t) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ g) t) volume := by
  have h := L2.integrable_inner (𝕜 := ℂ) (Lp.bochnerPlancherelEquiv ℝ ℂ f)
    (Lp.bochnerPlancherelEquiv ℝ ℂ g)
  refine h.congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply', RCLike.star_def]

/-- `spectralPeriodization f g` is integrable on `(0, 2π]`. -/
theorem integrableOn_spectralPeriodization_Ioc (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (spectralPeriodization f g) (Set.Ioc 0 (2 * Real.pi)) volume :=
  integrableOn_periodizeTwoPi_Ioc (integrable_star_mul_bochnerPlancherelEquiv f g)

/-- The `n`-th Fourier coefficient of `spectralPeriodization f g` on `(0, 2π]` equals
`(2π)⁻¹ * ⟪T_{-n} f, g⟫`. -/
theorem fourierCoeffOn_spectralPeriodization (f g : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    AddCircle.fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (spectralPeriodization f g) n =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ⟪Gabor.translateLp ((-n : ℤ) : ℝ) f, g⟫_ℂ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    inner_translateLp_eq_integral, ← integral_exp_mul_periodizeTwoPi_Ioc
      (integrable_star_mul_bochnerPlancherelEquiv f g) (-n)]
  rw [one_div, Complex.real_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  rw [smul_eq_mul, AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  field_simp [hpiC]

/-- The real-valued periodized squared-spectrum sum
`ξ ↦ ∑' k : ℤ, ‖(𝓕_B φ)(ξ + 2π k)‖ ^ 2` for `φ ∈ L²(ℝ, ℂ)`. -/
def spectralPeriodizationNormSq (φ : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) : ℝ :=
  ∑' k : ℤ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + 2 * Real.pi * (k : ℝ))‖ ^ 2

/-- Definitional unfolding of `spectralPeriodizationNormSq`. -/
theorem spectralPeriodizationNormSq_def (φ : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    spectralPeriodizationNormSq φ ξ =
      ∑' k : ℤ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + 2 * Real.pi * (k : ℝ))‖ ^ 2 := by
  rfl

/-- Evaluation formula for `spectralPeriodizationNormSq`. -/
@[simp, grind =]
theorem spectralPeriodizationNormSq_apply (φ : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    spectralPeriodizationNormSq φ ξ =
      ∑' k : ℤ, ‖(Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + 2 * Real.pi * (k : ℝ))‖ ^ 2 := by
  rfl

/-- `spectralPeriodizationNormSq φ` is nonnegative everywhere. -/
theorem spectralPeriodizationNormSq_nonneg (φ : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    0 ≤ spectralPeriodizationNormSq φ ξ :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- `spectralPeriodizationNormSq φ` is `2π`-periodic. -/
theorem spectralPeriodizationNormSq_add_two_pi (φ : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    spectralPeriodizationNormSq φ (ξ + 2 * Real.pi) = spectralPeriodizationNormSq φ ξ := by
  rw [spectralPeriodizationNormSq_def, spectralPeriodizationNormSq_def,
    ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Equiv.coe_addRight]
  congr 3
  push_cast
  ring

/-- The diagonal spectral periodization bracket equals the real periodized squared-spectrum sum
coerced to `ℂ`: `spectralPeriodization φ φ ξ = (spectralPeriodizationNormSq φ ξ : ℂ)`. -/
theorem spectralPeriodization_self (φ : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    spectralPeriodization φ φ ξ = (spectralPeriodizationNormSq φ ξ : ℂ) := by
  rw [spectralPeriodization_apply, spectralPeriodizationNormSq_apply, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

end Periodization

/-! ### 3. Mallat–Meyer characterization of shift orthogonality and orthonormality -/

section ShiftOrthogonality

/-- **Mallat–Meyer cross-orthogonality characterization**: the integer translates of `f` and `g`
are mutually orthogonal in `L²(ℝ, ℂ)` if and only if their spectral periodization bracket
`spectralPeriodization f g` vanishes almost everywhere on `ℝ`. -/
theorem forall_inner_translateLp_eq_zero_iff (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ n m : ℤ, ⟪Gabor.translateLp (n : ℝ) f, Gabor.translateLp (m : ℝ) g⟫_ℂ = 0) ↔
      ∀ᵐ ξ ∂volume, spectralPeriodization f g ξ = 0 := by
  constructor
  · intro horth
    refine ae_eq_zero_of_periodic_of_forall_fourierCoeffOn_eq_zero
      (spectralPeriodization_add_two_pi f g)
      (integrableOn_spectralPeriodization_Ioc f g) fun k ↦ ?_
    rw [fourierCoeffOn_spectralPeriodization]
    have h0 := horth (-k) 0
    rw [Int.cast_zero, Gabor.translateLp_zero] at h0
    rw [h0, mul_zero]
  · intro hae n m
    rw [inner_translateLp_translateLp, inner_translateLp_eq_integral,
      ← integral_exp_mul_periodizeTwoPi_Ioc (integrable_star_mul_bochnerPlancherelEquiv f g)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with ξ hξ
    rw [Pi.zero_apply, show periodizeTwoPi (fun t ↦ star ((Lp.bochnerPlancherelEquiv ℝ ℂ f) t) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ g) t) ξ = 0 from hξ, mul_zero]

/-- **Mallat–Meyer orthonormality characterization** (angular-frequency form): the integer shifts
`n ↦ T_n φ` form an orthonormal system in `L²(ℝ, ℂ)` if and only if
`spectralPeriodizationNormSq φ ξ = (2π)⁻¹` almost everywhere on `ℝ`. -/
theorem orthonormal_translateLp_iff_spectralPeriodizationNormSq
    (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ) ↔
      ∀ᵐ ξ ∂volume, spectralPeriodizationNormSq φ ξ = (2 * Real.pi)⁻¹ := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_inv_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero hpi_pos.ne')
  let F : ℝ → ℂ := fun ξ ↦ spectralPeriodization φ φ ξ - (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  have hF_per : Function.Periodic F (2 * Real.pi) := fun ξ ↦ by
    simp only [F, spectralPeriodization_add_two_pi]
  have hF_int : IntegrableOn F (Set.Ioc 0 (2 * Real.pi)) volume :=
    (integrableOn_spectralPeriodization_Ioc φ φ).sub
      (integrableOn_const (hs := by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top))
  have hconst_coeff : ∀ k : ℤ,
      AddCircle.fourierCoeffOn hpi_pos (fun _ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) k =
        if k = 0 then (((2 * Real.pi)⁻¹ : ℝ) : ℂ) else 0 := fun k ↦ by
    have : Fact (0 < 2 * Real.pi) := ⟨hpi_pos⟩
    have hlift : AddCircle.liftIoc (2 * Real.pi) 0 (fun _ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) =
        fun _ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := rfl
    have hfc : AddCircle.fourierCoeff
          (AddCircle.liftIoc (2 * Real.pi) 0 (fun _ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ))) k =
        AddCircle.fourierCoeffOn hpi_pos (fun _ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) k := by
      simpa only [zero_add] using AddCircle.fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0)
        (fun _ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) k
    rw [← hfc, hlift, AddCircle.fourierCoeff_const, Pi.single_apply]
  have hF_coeff : ∀ k : ℤ, AddCircle.fourierCoeffOn hpi_pos F k =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ⟪Gabor.translateLp ((-k : ℤ) : ℝ) φ, φ⟫_ℂ -
        (if k = 0 then (((2 * Real.pi)⁻¹ : ℝ) : ℂ) else 0) := fun k ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hpi_pos.le]
    have h1 : IntegrableOn
        (fun ξ : ℝ ↦
          AddCircle.fourier (-k) (ξ : AddCircle (2 * Real.pi)) • spectralPeriodization φ φ ξ)
        (Set.Ioc 0 (2 * Real.pi)) volume := by
      refine (integrableOn_spectralPeriodization_Ioc φ φ).norm.mono'
        (((AddCircle.fourier (-k)).continuous.comp
          (AddCircle.continuous_mk' _)).aestronglyMeasurable.smul
          (integrableOn_spectralPeriodization_Ioc φ φ).aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have h2 : IntegrableOn
        (fun ξ : ℝ ↦
          AddCircle.fourier (-k) (ξ : AddCircle (2 * Real.pi)) • (((2 * Real.pi)⁻¹ : ℝ) : ℂ))
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      (((AddCircle.fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)).smul
        continuous_const).integrableOn_Ioc
    have hsub : (fun ξ : ℝ ↦ AddCircle.fourier (-k) (ξ : AddCircle (2 * Real.pi)) • F ξ) =
        fun ξ : ℝ ↦
          AddCircle.fourier (-k) (ξ : AddCircle (2 * Real.pi)) • spectralPeriodization φ φ ξ -
            AddCircle.fourier (-k) (ξ : AddCircle (2 * Real.pi)) •
              (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      ext ξ
      simp only [F, smul_sub]
    rw [hsub, integral_sub h1 h2, smul_sub]
    have hterm1 : (1 / (2 * Real.pi)) •
        ∫ ξ in Set.Ioc 0 (2 * Real.pi),
          AddCircle.fourier (-k) (ξ : AddCircle (2 * Real.pi)) • spectralPeriodization φ φ ξ =
        AddCircle.fourierCoeffOn hpi_pos (spectralPeriodization φ φ) k := by
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero,
        intervalIntegral.integral_of_le hpi_pos.le]
    have hterm2 : (1 / (2 * Real.pi)) •
        ∫ ξ in Set.Ioc 0 (2 * Real.pi),
          AddCircle.fourier (-k) (ξ : AddCircle (2 * Real.pi)) • (((2 * Real.pi)⁻¹ : ℝ) : ℂ) =
        AddCircle.fourierCoeffOn hpi_pos (fun _ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) k := by
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero,
        intervalIntegral.integral_of_le hpi_pos.le]
    rw [hterm1, hterm2, fourierCoeffOn_spectralPeriodization, hconst_coeff]
  constructor
  · intro horth
    rw [orthonormal_iff_ite] at horth
    have hzero : F =ᵐ[volume] 0 :=
      ae_eq_zero_of_periodic_of_forall_fourierCoeffOn_eq_zero hF_per hF_int fun k ↦ by
        rw [hF_coeff]
        have hk := horth (-k) 0
        rw [Int.cast_zero, Gabor.translateLp_zero] at hk
        rw [hk]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp [hk0]
    filter_upwards [hzero] with ξ hξ
    have hsub0 : (spectralPeriodizationNormSq φ ξ : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 0 := by
      simpa only [F, spectralPeriodization_self, Pi.zero_apply] using hξ
    exact Complex.ofReal_injective (sub_eq_zero.mp hsub0)
  · intro hae
    rw [orthonormal_iff_ite]
    intro n m
    rw [inner_translateLp_translateLp]
    have hk_eq : AddCircle.fourierCoeffOn hpi_pos F (-(n - m)) = 0 := by
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le
          hpi_pos.le]
      have hzero : ∫ ξ in Set.Ioc 0 (2 * Real.pi),
          AddCircle.fourier (-( -(n - m))) (ξ : AddCircle (2 * Real.pi)) • F ξ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae hae] with ξ hξ
        simp only [F, spectralPeriodization_self, hξ, sub_self, smul_zero, Pi.zero_apply]
      rw [hzero, smul_zero]
    rw [hF_coeff, neg_neg] at hk_eq
    have h1 := sub_eq_zero.mp hk_eq
    by_cases hnm : n = m
    · subst hnm
      simp only [sub_self, neg_zero, ↓reduceIte] at h1 ⊢
      exact mul_left_cancel₀ hpi_inv_ne (by simpa only [mul_one] using h1)
    · have hne : -(n - m) ≠ 0 := by omega
      simp only [hne, hnm, ↓reduceIte] at h1 ⊢
      exact (mul_eq_zero.mp h1).resolve_left hpi_inv_ne

/-- **Mallat–Meyer orthonormality characterization** (ordinary-frequency `Lp.fourierTransformₗᵢ`
form): the integer shifts `n ↦ T_n φ` form an orthonormal system in `L²(ℝ, ℂ)` if and only if
`∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) (ν + k)‖ ^ 2 = 1` almost everywhere on `ℝ`. -/
theorem orthonormal_translateLp_iff_fourierTransform (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ) ↔
      ∀ᵐ ν ∂volume, ∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) (ν + (k : ℝ))‖ ^ 2 = 1 := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := inv_ne_zero hpi_ne
  have hdil : (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ φ) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi)⁻¹ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ φ) ((2 * Real.pi)⁻¹ * ξ) := by
    have h := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (Lp.fourierTransformₗᵢ ℝ ℂ φ)
    filter_upwards [h] with ξ hξ
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    change (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc
      (Lp.fourierTransformₗᵢ ℝ ℂ φ))) ξ = _
    rw [hξ, Module.finrank_self, Nat.cast_one, abs_of_pos (inv_pos.mpr hpi_pos),
      Complex.real_smul, smul_eq_mul]
  have hshift : ∀ᵐ ξ ∂volume, ∀ k : ℤ,
      ‖(Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + 2 * Real.pi * (k : ℝ))‖ ^ 2 =
        (2 * Real.pi)⁻¹ *
          ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) ((2 * Real.pi)⁻¹ * ξ + (k : ℝ))‖ ^ 2 := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hqmp := (measurePreserving_add_right (volume : Measure ℝ)
      (2 * Real.pi * (k : ℝ))).quasiMeasurePreserving
    filter_upwards [hqmp.ae_eq_comp hdil] with ξ hξ
    dsimp only [Function.comp_apply] at hξ
    rw [hξ, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hpi_pos.le) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hpi_pos.le),
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      show (2 * Real.pi)⁻¹ * (ξ + 2 * Real.pi * (k : ℝ)) = (2 * Real.pi)⁻¹ * ξ + (k : ℝ) by
        field_simp [hpi_ne]]
  have hbridge : ∀ᵐ ξ ∂volume,
      spectralPeriodizationNormSq φ ξ =
        (2 * Real.pi)⁻¹ *
          ∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) ((2 * Real.pi)⁻¹ * ξ + (k : ℝ))‖ ^ 2 := by
    filter_upwards [hshift] with ξ hξ
    rw [spectralPeriodizationNormSq_apply, ← tsum_mul_left]
    exact tsum_congr hξ
  rw [orthonormal_translateLp_iff_spectralPeriodizationNormSq]
  have hcancel :
      (∀ᵐ ξ ∂volume, spectralPeriodizationNormSq φ ξ = (2 * Real.pi)⁻¹) ↔
        ∀ᵐ ξ ∂volume,
          ∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) ((2 * Real.pi)⁻¹ * ξ + (k : ℝ))‖ ^ 2 = 1 := by
    constructor <;> intro h
    · filter_upwards [h, hbridge] with ξ h1 h2
      rw [h2] at h1
      exact mul_left_cancel₀ hc (by simpa only [mul_one] using h1)
    · filter_upwards [h, hbridge] with ξ h1 h2
      rw [h2, h1, mul_one]
  exact hcancel.trans (ae_iff_ae_comp_mul_left
    (P := fun ν ↦ ∑' k : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ φ) (ν + (k : ℝ))‖ ^ 2 = 1) hc).symm

end ShiftOrthogonality

/-! ### 4. Two-scale refinement, QMF identities, and anti-periodic Fourier coefficients -/

section QMF

private lemma ae_refinement_shift {φ ψ : Lp ℂ 2 (volume : Measure ℝ)} {m : ℝ → ℂ}
    (hm : Function.Periodic m (2 * Real.pi))
    (href : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (2 * ξ) = m ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ)
    (c : ℝ) :
    ∀ᵐ ξ ∂volume, ∀ r : ℤ,
      (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
        m (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ)) := by
  refine ae_all_iff.mpr fun r ↦ ?_
  have hq := (measurePreserving_add_right (volume : Measure ℝ)
    (c + 2 * Real.pi * (r : ℝ))).quasiMeasurePreserving
  filter_upwards [hq.ae href] with ξ hξ
  rw [← add_assoc] at hξ
  rwa [periodic_add_two_pi_mul_int hm] at hξ

private lemma ae_spectralPeriodization_two_mul_of_refinement
    {φ φ₁ φ₂ : Lp ℂ 2 (volume : Measure ℝ)} {m₁ m₂ : ℝ → ℂ}
    (hφ : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ))
    (hm₁ : Function.Periodic m₁ (2 * Real.pi))
    (hm₂ : Function.Periodic m₂ (2 * Real.pi))
    (h1 : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * ξ) = m₁ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ)
    (h2 : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * ξ) = m₂ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ) :
    ∀ᵐ ξ ∂volume, spectralPeriodization φ₁ φ₂ (2 * ξ) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (star (m₁ ξ) * m₂ ξ + star (m₁ (ξ + Real.pi)) * m₂ (ξ + Real.pi)) := by
  have hφ_spec : ∀ᵐ η ∂volume, spectralPeriodizationNormSq φ η = (2 * Real.pi)⁻¹ :=
    (orthonormal_translateLp_iff_spectralPeriodizationNormSq φ).mp hφ
  have hφ_spec_pi : ∀ᵐ ξ ∂volume,
      spectralPeriodizationNormSq φ (ξ + Real.pi) = (2 * Real.pi)⁻¹ :=
    (measurePreserving_add_right (volume : Measure ℝ) Real.pi).quasiMeasurePreserving.ae hφ_spec
  have h12_sum : ∀ᵐ ξ ∂volume, Summable (fun k : ℤ ↦
      star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * ξ + 2 * Real.pi * (k : ℝ))) *
        (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * ξ + 2 * Real.pi * (k : ℝ))) :=
    (ae_iff_ae_comp_mul_left two_ne_zero).mp
      (ae_summable_periodizeTwoPi (integrable_star_mul_bochnerPlancherelEquiv φ₁ φ₂))
  filter_upwards [hφ_spec, hφ_spec_pi, h12_sum, ae_refinement_shift hm₁ h1 0,
      ae_refinement_shift hm₁ h1 Real.pi, ae_refinement_shift hm₂ h2 0,
      ae_refinement_shift hm₂ h2 Real.pi] with ξ hsp hsp_pi hsum h1e h1o h2e h2o
  rw [spectralPeriodization_apply, tsum_int_even_odd hsum]
  have hbranch : ∀ (c : ℝ) (hc : spectralPeriodizationNormSq φ (ξ + c) = (2 * Real.pi)⁻¹),
      (∀ r : ℤ, (Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
          m₁ (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ))) →
      (∀ r : ℤ, (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
          m₂ (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ))) →
      (∑' r : ℤ,
          star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * (ξ + c + 2 * Real.pi * (r : ℝ)))) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * (ξ + c + 2 * Real.pi * (r : ℝ)))) =
        (star (m₁ (ξ + c)) * m₂ (ξ + c)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    intro c hc hf1 hf2
    have hterm : ∀ r : ℤ,
        star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * (ξ + c + 2 * Real.pi * (r : ℝ)))) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * (ξ + c + 2 * Real.pi * (r : ℝ))) =
          (star (m₁ (ξ + c)) * m₂ (ξ + c)) *
            ((‖(Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + c + 2 * Real.pi * (r : ℝ))‖ ^ 2 : ℝ) :
              ℂ) := fun r ↦ by
      rw [hf1 r, hf2 r, star_mul', RCLike.star_def,
        show (starRingEnd ℂ) (m₁ (ξ + c)) * (starRingEnd ℂ) ((Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) *
            (m₂ (ξ + c) * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) =
          ((starRingEnd ℂ) (m₁ (ξ + c)) * m₂ (ξ + c)) *
            ((starRingEnd ℂ) ((Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) *
              (Lp.bochnerPlancherelEquiv ℝ ℂ φ) _) by ring,
        Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hterm]
    rw [tsum_mul_left, ← Complex.ofReal_tsum, ← spectralPeriodizationNormSq_apply, hc]
  have heven :
      (∑' r : ℤ,
          star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁) (2 * ξ + 2 * Real.pi * ((2 * r : ℤ) : ℝ))) *
            (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂) (2 * ξ + 2 * Real.pi * ((2 * r : ℤ) : ℝ))) =
        (star (m₁ ξ) * m₂ ξ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    have h0 := hbranch 0 (by simpa only [add_zero] using hsp) h1e h2e
    simpa only [add_zero] using (tsum_congr fun r ↦ by
      have harg : 2 * ξ + 2 * Real.pi * ((2 * r : ℤ) : ℝ) =
          2 * (ξ + 0 + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
      rw [harg]).trans h0
  have hodd :
      (∑' r : ℤ,
          star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ₁)
            (2 * ξ + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ φ₂)
            (2 * ξ + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))) =
        (star (m₁ (ξ + Real.pi)) * m₂ (ξ + Real.pi)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    have hpi := hbranch Real.pi hsp_pi h1o h2o
    exact (tsum_congr fun r ↦ by
      have harg : 2 * ξ + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ) =
          2 * (ξ + Real.pi + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
      rw [harg]).trans hpi
  rw [heven, hodd]
  ring

/-- **QMF wavelet orthonormality characterization**: given an orthonormal-shift scaling function `φ`
and a wavelet `ψ` with `2π`-periodic high-pass filter `m₁` satisfying
`(𝓕_B ψ)(2ξ) = m₁(ξ) (𝓕_B φ)(ξ)` a.e., the integer shifts of `ψ` form an orthonormal system in
`L²(ℝ, ℂ)` iff `‖m₁ ξ‖ ^ 2 + ‖m₁ (ξ + π)‖ ^ 2 = 1` almost everywhere on `ℝ`. -/
theorem qmf_wavelet_orthonormal_iff {φ ψ : Lp ℂ 2 (volume : Measure ℝ)} {m₁ : ℝ → ℂ}
    (hφ : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ))
    (hm₁ : ∀ ξ : ℝ, m₁ (ξ + 2 * Real.pi) = m₁ ξ)
    (href₁ : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (2 * ξ) =
        m₁ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ) :
    Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) ψ) ↔
      ∀ᵐ ξ ∂volume, ‖m₁ ξ‖ ^ 2 + ‖m₁ (ξ + Real.pi)‖ ^ 2 = 1 := by
  have hpi_inv_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have htwo := ae_spectralPeriodization_two_mul_of_refinement hφ hm₁ hm₁ href₁ href₁
  rw [orthonormal_translateLp_iff_spectralPeriodizationNormSq, ae_iff_ae_comp_mul_left two_ne_zero]
  constructor <;> intro h
  · filter_upwards [h, htwo] with ξ h1 h2
    rw [spectralPeriodization_self, h1] at h2
    have hsum_eq : (((‖m₁ ξ‖ ^ 2 + ‖m₁ (ξ + Real.pi)‖ ^ 2 : ℝ) : ℂ)) =
        star (m₁ ξ) * m₁ ξ + star (m₁ (ξ + Real.pi)) * m₁ (ξ + Real.pi) := by
      push_cast
      rw [RCLike.star_def, Complex.conj_mul', Complex.conj_mul']
    have hmul : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (((‖m₁ ξ‖ ^ 2 + ‖m₁ (ξ + Real.pi)‖ ^ 2 : ℝ) : ℂ)) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * 1 := by
      rw [mul_one, hsum_eq, ← h2]
    have hcancel := mul_left_cancel₀ hpi_inv_ne hmul
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using hcancel)
  · filter_upwards [h, htwo] with ξ h1 h2
    rw [spectralPeriodization_self] at h2
    have hsum : star (m₁ ξ) * m₁ ξ + star (m₁ (ξ + Real.pi)) * m₁ (ξ + Real.pi) = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, ← Complex.ofReal_add, h1, Complex.ofReal_one]
    rw [hsum, mul_one] at h2
    exact Complex.ofReal_injective h2

/-- **QMF identity for a refinable scaling function**: if `φ` has orthonormal integer shifts,
`m₀ : ℝ → ℂ` is `2π`-periodic, and `(𝓕_B φ)(2ξ) = m₀(ξ) * (𝓕_B φ)(ξ)` a.e., then
`‖m₀ ξ‖ ^ 2 + ‖m₀ (ξ + π)‖ ^ 2 = 1` almost everywhere on `ℝ`. -/
theorem qmf_norm_sq_add_shift_pi {φ : Lp ℂ 2 (volume : Measure ℝ)} {m₀ : ℝ → ℂ}
    (hφ : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ))
    (hm₀ : ∀ ξ : ℝ, m₀ (ξ + 2 * Real.pi) = m₀ ξ)
    (href : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (2 * ξ) =
        m₀ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ) :
    ∀ᵐ ξ ∂volume, ‖m₀ ξ‖ ^ 2 + ‖m₀ (ξ + Real.pi)‖ ^ 2 = 1 :=
  (qmf_wavelet_orthonormal_iff hφ hm₀ href).mp hφ

/-- **QMF cross-orthogonality characterization**: given an orthonormal-shift scaling function `φ`
with `2π`-periodic low-pass filter `m₀` and a wavelet `ψ` with `2π`-periodic high-pass filter `m₁`
satisfying `(𝓕_B φ)(2ξ) = m₀(ξ) (𝓕_B φ)(ξ)` and `(𝓕_B ψ)(2ξ) = m₁(ξ) (𝓕_B φ)(ξ)` a.e.,
the integer shifts of `φ` and `ψ` are mutually orthogonal iff
`star (m₀ ξ) * m₁ ξ + star (m₀ (ξ + π)) * m₁ (ξ + π) = 0` almost everywhere on `ℝ`. -/
theorem qmf_cross_orthogonality_iff {φ ψ : Lp ℂ 2 (volume : Measure ℝ)} {m₀ m₁ : ℝ → ℂ}
    (hφ : Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) φ))
    (hm₀ : ∀ ξ : ℝ, m₀ (ξ + 2 * Real.pi) = m₀ ξ)
    (hm₁ : ∀ ξ : ℝ, m₁ (ξ + 2 * Real.pi) = m₁ ξ)
    (href₀ : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (2 * ξ) =
        m₀ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ)
    (href₁ : ∀ᵐ ξ ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ ψ) (2 * ξ) =
        m₁ ξ * (Lp.bochnerPlancherelEquiv ℝ ℂ φ) ξ) :
    (∀ n m : ℤ, ⟪Gabor.translateLp (n : ℝ) φ, Gabor.translateLp (m : ℝ) ψ⟫_ℂ = 0) ↔
      ∀ᵐ ξ ∂volume, star (m₀ ξ) * m₁ ξ + star (m₀ (ξ + Real.pi)) * m₁ (ξ + Real.pi) = 0 := by
  have hpi_inv_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have htwo := ae_spectralPeriodization_two_mul_of_refinement hφ hm₀ hm₁ href₀ href₁
  rw [forall_inner_translateLp_eq_zero_iff, ae_iff_ae_comp_mul_left two_ne_zero]
  constructor <;> intro h
  · filter_upwards [h, htwo] with ξ h1 h2
    rw [h1] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hpi_inv_ne
  · filter_upwards [h, htwo] with ξ h1 h2
    rw [h2, h1, mul_zero]

/-- The `2 × 2` QMF polyphase modulation matrix
`H(ξ) = [[m₀ ξ, m₀ (ξ + π)], [m₁ ξ, m₁ (ξ + π)]]` associated with filters `m₀, m₁ : ℝ → ℂ`. -/
def qmfPolyphaseMatrix (m₀ m₁ : ℝ → ℂ) (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then m₀ ξ else m₀ (ξ + Real.pi)
    else
      if j = 0 then m₁ ξ else m₁ (ξ + Real.pi)

/-- Definitional unfolding of `qmfPolyphaseMatrix`. -/
theorem qmfPolyphaseMatrix_def (m₀ m₁ : ℝ → ℂ) (ξ : ℝ) :
    qmfPolyphaseMatrix m₀ m₁ ξ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then m₀ ξ else m₀ (ξ + Real.pi)
        else
          if j = 0 then m₁ ξ else m₁ (ξ + Real.pi) := by
  rfl

/-- Entrywise evaluation of `qmfPolyphaseMatrix`. -/
@[simp, grind =]
theorem qmfPolyphaseMatrix_apply (m₀ m₁ : ℝ → ℂ) (ξ : ℝ) (i j : Fin 2) :
    qmfPolyphaseMatrix m₀ m₁ ξ i j =
      if i = 0 then
        if j = 0 then m₀ ξ else m₀ (ξ + Real.pi)
      else
        if j = 0 then m₁ ξ else m₁ (ξ + Real.pi) := by
  rfl

/-- Unitarity characterization for the `2 × 2` QMF polyphase matrix:
`H(ξ) * H(ξ)ᴴ = 1` iff `‖m₀ ξ‖² + ‖m₀ (ξ + π)‖² = 1`, `‖m₁ ξ‖² + ‖m₁ (ξ + π)‖² = 1`, and
`m₀ ξ * star (m₁ ξ) + m₀ (ξ + π) * star (m₁ (ξ + π)) = 0`. -/
theorem qmfPolyphaseMatrix_mul_conjTranspose_eq_one_iff (m₀ m₁ : ℝ → ℂ) (ξ : ℝ) :
    qmfPolyphaseMatrix m₀ m₁ ξ * (qmfPolyphaseMatrix m₀ m₁ ξ)ᴴ = 1 ↔
      ‖m₀ ξ‖ ^ 2 + ‖m₀ (ξ + Real.pi)‖ ^ 2 = 1 ∧
        ‖m₁ ξ‖ ^ 2 + ‖m₁ (ξ + Real.pi)‖ ^ 2 = 1 ∧
        m₀ ξ * star (m₁ ξ) + m₀ (ξ + Real.pi) * star (m₁ (ξ + Real.pi)) = 0 := by
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have h00 : (qmfPolyphaseMatrix m₀ m₁ ξ * (qmfPolyphaseMatrix m₀ m₁ ξ)ᴴ) 0 0 =
      ((‖m₀ ξ‖ ^ 2 + ‖m₀ (ξ + Real.pi)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      qmfPolyphaseMatrix_apply, ↓reduceIte, h10_ne, RCLike.star_def, RCLike.mul_conj]
    push_cast
    rfl
  have h11 : (qmfPolyphaseMatrix m₀ m₁ ξ * (qmfPolyphaseMatrix m₀ m₁ ξ)ᴴ) 1 1 =
      ((‖m₁ ξ‖ ^ 2 + ‖m₁ (ξ + Real.pi)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      qmfPolyphaseMatrix_apply, ↓reduceIte, h10_ne, RCLike.star_def, RCLike.mul_conj]
    push_cast
    rfl
  have h01 : (qmfPolyphaseMatrix m₀ m₁ ξ * (qmfPolyphaseMatrix m₀ m₁ ξ)ᴴ) 0 1 =
      m₀ ξ * star (m₁ ξ) + m₀ (ξ + Real.pi) * star (m₁ (ξ + Real.pi)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      qmfPolyphaseMatrix_apply, ↓reduceIte, h10_ne]
  have h10 : (qmfPolyphaseMatrix m₀ m₁ ξ * (qmfPolyphaseMatrix m₀ m₁ ξ)ᴴ) 1 0 =
      star (m₀ ξ * star (m₁ ξ) + m₀ (ξ + Real.pi) * star (m₁ (ξ + Real.pi))) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      qmfPolyphaseMatrix_apply, ↓reduceIte, h10_ne, star_add, star_mul', star_star]
    ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have e00 := congr_fun (congr_fun h 0) 0
      rw [h00, Matrix.one_apply_eq] at e00
      exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using e00)
    · have e11 := congr_fun (congr_fun h 1) 1
      rw [h11, Matrix.one_apply_eq] at e11
      exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using e11)
    · have e01 := congr_fun (congr_fun h 0) 1
      rw [h01, Matrix.one_apply_ne h01_ne] at e01
      exact e01
  · rintro ⟨hm0, hm1, hcross⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, h00, hm0, Complex.ofReal_one, Matrix.one_apply_eq]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h01, hcross]
      exact (Matrix.one_apply_ne h01_ne).symm
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, h10, hcross, star_zero]
      exact (Matrix.one_apply_ne h10_ne).symm
    · simp only [Fin.mk_one, Fin.isValue, h11, hm1, Complex.ofReal_one, Matrix.one_apply_eq]

/-- The canonical quadrature mirror high-pass filter associated with a low-pass filter `m₀`:
`m₁(ξ) = exp (-i ξ) * star (m₀ (ξ + π))`. -/
def canonicalHighPass (m₀ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  Complex.exp (-(ξ : ℂ) * Complex.I) * star (m₀ (ξ + Real.pi))

/-- Definitional unfolding of `canonicalHighPass`. -/
theorem canonicalHighPass_def (m₀ : ℝ → ℂ) (ξ : ℝ) :
    canonicalHighPass m₀ ξ = Complex.exp (-(ξ : ℂ) * Complex.I) * star (m₀ (ξ + Real.pi)) := by
  rfl

/-- Evaluation formula for `canonicalHighPass`. -/
@[simp, grind =]
theorem canonicalHighPass_apply (m₀ : ℝ → ℂ) (ξ : ℝ) :
    canonicalHighPass m₀ ξ = Complex.exp (-(ξ : ℂ) * Complex.I) * star (m₀ (ξ + Real.pi)) := by
  rfl

/-- If `m₀` is `2π`-periodic, then `canonicalHighPass m₀` is also `2π`-periodic. -/
theorem canonicalHighPass_periodic {m₀ : ℝ → ℂ} (hm₀ : Function.Periodic m₀ (2 * Real.pi)) :
    Function.Periodic (canonicalHighPass m₀) (2 * Real.pi) := by
  intro ξ
  rw [canonicalHighPass_apply, canonicalHighPass_apply]
  have hexp : Complex.exp (-((ξ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(ξ : ℂ) * Complex.I) := by
    rw [show -((ξ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(ξ : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harg : ξ + 2 * Real.pi + Real.pi = (ξ + Real.pi) + 2 * Real.pi := by ring
  rw [hexp, harg, hm₀ (ξ + Real.pi)]

/-- **Canonical QMF unitarity**: if `m₀` is `2π`-periodic and satisfies the QMF condition
`‖m₀ ξ‖² + ‖m₀ (ξ + π)‖² = 1` at `ξ`, then the polyphase matrix formed by `m₀` and
`canonicalHighPass m₀` is unitary at `ξ`. -/
theorem canonicalHighPass_qmf_unitary {m₀ : ℝ → ℂ} {ξ : ℝ}
    (hm₀ : Function.Periodic m₀ (2 * Real.pi))
    (hqmf : ‖m₀ ξ‖ ^ 2 + ‖m₀ (ξ + Real.pi)‖ ^ 2 = 1) :
    qmfPolyphaseMatrix m₀ (canonicalHighPass m₀) ξ *
        (qmfPolyphaseMatrix m₀ (canonicalHighPass m₀) ξ)ᴴ = 1 := by
  rw [qmfPolyphaseMatrix_mul_conjTranspose_eq_one_iff]
  have h2pi : ξ + Real.pi + Real.pi = ξ + 2 * Real.pi := by ring
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := fun t ↦ by
    rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hstar_exp : ∀ t : ℝ, star (Complex.exp (-(t : ℂ) * Complex.I)) =
      Complex.exp ((t : ℂ) * Complex.I) := fun t ↦ by
    rw [RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  refine ⟨hqmf, ?_, ?_⟩
  · simp only [canonicalHighPass_apply, norm_mul, hnorm_exp, one_mul, norm_star, h2pi, hm₀ ξ]
    linarith
  · simp only [canonicalHighPass_apply, star_mul', star_star, hstar_exp, h2pi, hm₀ ξ]
    have hshift_exp : Complex.exp (((ξ + Real.pi : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((ξ : ℂ) * Complex.I) := by
      rw [show ((ξ + Real.pi : ℝ) : ℂ) * Complex.I =
          (ξ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hshift_exp]
    ring

/-- **Even-mode vanishing for `π`-antiperiodic functions**: if `ρ : ℝ → ℂ` is integrable on
`(0, 2π]` and satisfies `ρ (ξ + π) = -ρ ξ` for all `ξ : ℝ`, then all even Fourier coefficients
`fourierCoeffOn _ ρ (2 * k)` (`k : ℤ`) vanish. -/
theorem fourierCoeffOn_two_mul_eq_zero_of_antiperiodic {ρ : ℝ → ℂ}
    (hρ_int : IntegrableOn ρ (Set.Ioc 0 (2 * Real.pi)) volume)
    (hanti : ∀ ξ : ℝ, ρ (ξ + Real.pi) = -ρ ξ) (k : ℤ) :
    AddCircle.fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) ρ (2 * k) = 0 := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  have h2piC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_ne
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  let F : ℝ → ℂ := fun ξ ↦ AddCircle.fourier (-(2 * k)) (ξ : AddCircle (2 * Real.pi)) • ρ ξ
  have hF_Ioc : IntegrableOn F (Set.Ioc 0 (2 * Real.pi)) volume := by
    refine hρ_int.norm.mono'
      (((AddCircle.fourier (-(2 * k))).continuous.comp
        (AddCircle.continuous_mk' _)).aestronglyMeasurable.smul
        hρ_int.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
  have hF_0pi : IntervalIntegrable F volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_pos.le).mpr
      (hF_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
  have hF_pi2pi : IntervalIntegrable F volume Real.pi (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hF_Ioc.mono_set (Set.Ioc_subset_Ioc_left hpi_pos.le))
  have hF_anti : ∀ ξ : ℝ, F (ξ + Real.pi) = -F ξ := fun ξ ↦ by
    simp only [F, smul_eq_mul, AddCircle.fourier_coe_apply, hanti ξ, mul_neg]
    congr 2
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * (-(2 * k) : ℤ) * ((ξ + Real.pi : ℝ) : ℂ) /
            ((2 * Real.pi : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (-(2 * k) : ℤ) * (ξ : ℂ) /
            ((2 * Real.pi : ℝ) : ℂ) +
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [h2piC]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsplit : (∫ ξ in (0 : ℝ)..(2 * Real.pi), F ξ) =
      (∫ ξ in (0 : ℝ)..Real.pi, F ξ) + ∫ ξ in Real.pi..(2 * Real.pi), F ξ :=
    (intervalIntegral.integral_add_adjacent_intervals hF_0pi hF_pi2pi).symm
  have hshift : (∫ ξ in Real.pi..(2 * Real.pi), F ξ) = -(∫ ξ in (0 : ℝ)..Real.pi, F ξ) := by
    have hcomp := intervalIntegral.integral_comp_add_right F Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at hcomp
    rw [← hcomp]
    simp_rw [hF_anti, intervalIntegral.integral_neg]
  change (1 / (2 * Real.pi)) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), F ξ = 0
  rw [hsplit, hshift, add_neg_cancel, smul_zero]

end QMF

/-! ### 5. Concrete non-vacuity witnesses (Haar scaling function & Haar QMF filter) -/

section HaarWitness

/-- The Haar scaling function `1_{[0, 1)}` as an element of `L²(ℝ, ℂ)`. -/
def haarScalingLp : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

/-- Definitional unfolding of `haarScalingLp`. -/
theorem haarScalingLp_def :
    haarScalingLp =
      indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
        (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ) := by
  rfl

/-- Almost-everywhere representative of `haarScalingLp`. -/
theorem coeFn_haarScalingLp :
    (haarScalingLp : ℝ → ℂ) =ᵐ[volume] (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) :=
  indicatorConstLp_coeFn

/-- `haarScalingLp` has unit `L²` norm. -/
theorem norm_haarScalingLp : ‖haarScalingLp‖ = 1 := by
  rw [haarScalingLp_def, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real, Real.volume_Ico]

/-- **Concrete non-vacuity witness**: the integer translates of the Haar scaling function
`1_{[0, 1)}` form an orthonormal system in `L²(ℝ, ℂ)`. -/
theorem orthonormal_translateLp_haarScalingLp :
    Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) haarScalingLp) := by
  rw [orthonormal_iff_ite]
  intro n m
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map,
      norm_haarScalingLp, map_one, one_pow]
  · simp only [hnm, ↓reduceIte]
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have htr : ∀ k : ℤ, (Gabor.translateLp (k : ℝ) haarScalingLp : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) (x - (k : ℝ)) := fun k ↦ by
      filter_upwards [Gabor.coeFn_translateLp (k : ℝ) haarScalingLp,
        (measurePreserving_sub_right (volume : Measure ℝ)
          (k : ℝ)).quasiMeasurePreserving.ae_eq_comp coeFn_haarScalingLp] with x hx1 hx2
      rw [hx1, Gabor.translateFun_apply]
      exact hx2
    filter_upwards [htr n, htr m] with x hxn hxm
    rw [RCLike.inner_apply', hxn, hxm, Pi.zero_apply]
    by_cases hn : x - (n : ℝ) ∈ Set.Ico (0 : ℝ) 1
    · have hm : x - (m : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
        rintro ⟨hm1, hm2⟩
        have h1 : (n : ℝ) < (m : ℝ) + 1 := by linarith [hn.1]
        have h2 : (m : ℝ) < (n : ℝ) + 1 := by linarith [hn.2]
        have h1' : n < m + 1 := by exact_mod_cast h1
        have h2' : m < n + 1 := by exact_mod_cast h2
        omega
      simp [Set.indicator_of_mem hn, Set.indicator_of_notMem hm]
    · simp [Set.indicator_of_notMem hn]

/-- **Concrete spectral periodization witness**: the Haar scaling function satisfies
`spectralPeriodizationNormSq haarScalingLp ξ = (2π)⁻¹` almost everywhere on `ℝ`. -/
theorem spectralPeriodizationNormSq_haarScalingLp :
    ∀ᵐ ξ ∂volume, spectralPeriodizationNormSq haarScalingLp ξ = (2 * Real.pi)⁻¹ :=
  (orthonormal_translateLp_iff_spectralPeriodizationNormSq haarScalingLp).mp
    orthonormal_translateLp_haarScalingLp

/-- **Negative witness**: the zero `L²` function does not generate an orthonormal integer-shift
system. -/
theorem not_orthonormal_translateLp_zero :
    ¬ Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) (0 : Lp ℂ 2 (volume : Measure ℝ))) := by
  intro h
  have h0 := h.norm_eq_one 0
  simp at h0

/-- The Haar low-pass scaling filter `m₀(ξ) = (1 + exp (-i ξ)) / 2`. -/
def haarLowPassFilter (ξ : ℝ) : ℂ :=
  (1 + Complex.exp (-(ξ : ℂ) * Complex.I)) / 2

/-- Definitional unfolding of `haarLowPassFilter`. -/
theorem haarLowPassFilter_def (ξ : ℝ) :
    haarLowPassFilter ξ = (1 + Complex.exp (-(ξ : ℂ) * Complex.I)) / 2 := by
  rfl

/-- Evaluation formula for `haarLowPassFilter`. -/
@[simp, grind =]
theorem haarLowPassFilter_apply (ξ : ℝ) :
    haarLowPassFilter ξ = (1 + Complex.exp (-(ξ : ℂ) * Complex.I)) / 2 := by
  rfl

/-- `haarLowPassFilter` is `2π`-periodic. -/
theorem haarLowPassFilter_periodic : Function.Periodic haarLowPassFilter (2 * Real.pi) := by
  intro ξ
  rw [haarLowPassFilter_apply, haarLowPassFilter_apply]
  congr 2
  rw [show -((ξ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      -(ξ : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Concrete QMF filter witness**: `haarLowPassFilter` satisfies the QMF identity
`‖m₀ ξ‖² + ‖m₀ (ξ + π)‖² = 1` at every `ξ : ℝ`. -/
theorem haarLowPassFilter_qmf (ξ : ℝ) :
    ‖haarLowPassFilter ξ‖ ^ 2 + ‖haarLowPassFilter (ξ + Real.pi)‖ ^ 2 = 1 := by
  have hshift : Complex.exp (-((ξ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (-(ξ : ℂ) * Complex.I) := by
    rw [show -((ξ + Real.pi : ℝ) : ℂ) * Complex.I =
        -(ξ : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hnorm : ‖Complex.exp (-(ξ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(ξ : ℂ) * Complex.I = ((-ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine Complex.ofReal_injective ?_
  push_cast
  rw [← Complex.conj_mul', ← Complex.conj_mul', haarLowPassFilter_apply, haarLowPassFilter_apply,
    hshift]
  have hprod : (starRingEnd ℂ) (Complex.exp (-(ξ : ℂ) * Complex.I)) *
      Complex.exp (-(ξ : ℂ) * Complex.I) = 1 := by
    rw [Complex.conj_mul', hnorm, Complex.ofReal_one, one_pow]
  simp only [map_div₀, map_add, map_one, map_neg, map_ofNat]
  linear_combination (1 / 2 : ℂ) * hprod

/-- **Concrete QMF polyphase unitarity witness**: the Haar low-pass filter paired with its
canonical high-pass filter yields a unitary `2 × 2` QMF polyphase matrix at every `ξ : ℝ`. -/
theorem haarLowPassFilter_qmf_unitary (ξ : ℝ) :
    qmfPolyphaseMatrix haarLowPassFilter (canonicalHighPass haarLowPassFilter) ξ *
        (qmfPolyphaseMatrix haarLowPassFilter (canonicalHighPass haarLowPassFilter) ξ)ᴴ = 1 :=
  canonicalHighPass_qmf_unitary haarLowPassFilter_periodic (haarLowPassFilter_qmf ξ)

end HaarWitness

end MeasureTheory

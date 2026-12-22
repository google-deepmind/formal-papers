module

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Gabor Analysis: Reflection, Conjugation Symmetries, STFT Covariance, and Translate Independence

Spatial reflection and pointwise complex conjugation symmetries on $L^2(\mathbb{R}, \mathbb{C})$,
their commutation laws with translations, modulations, time-frequency shifts, and the $L^2$ Fourier
transform, time-frequency covariance, decay at infinity, and uniform continuity of the short-time
Fourier transform, linear independence of nonzero $L^2$ translates, and Hermite/Gaussian witnesses.

## Main declarations

- Reflection (`Gabor`): `reflectFun`, `reflectFun_def`, `reflectFun_apply`, `reflectFun_neg`,
  `reflectFun_reflectFun`, `reflectLp`, `reflectLp_def`, `coeFn_reflectLp`, `coeFn_reflectLp_toLp`,
  `reflectLp_reflectLp`, `reflectLp_symm`, `lpPhaseEquiv_reflectLp_iff`, `translateLp_reflectLp`,
  `modulateLp_reflectLp`, `timeFreqShiftLp_reflectLp`, `fourierTransform_reflectLp`,
  `fourierInv_eq_reflectLp_fourierTransform`, `fourierTransform_fourierTransform_eq_reflectLp`,
  `fourierInv_translateLp`, `fourierInv_modulateLp`.
- Conjugation and real-valued signals (`Gabor`): `IsRealValuedLp`, `isRealValuedLp_def`,
  `isRealValuedLp_iff`, `isRealValuedLp_iff_star_eq_self`, `isRealValuedLp_zero`,
  `IsRealValuedLp.add`, `IsRealValuedLp.sub`, `IsRealValuedLp.neg`, `IsRealValuedLp.smul_real`,
  `IsRealValuedLp.smul_ofReal`, `isRealValuedLp_translateLp_iff`, `isRealValuedLp_reflectLp_iff`,
  `star_translateLp`, `star_modulateLp`, `star_timeFreqShiftLp`, `star_reflectLp`,
  `star_fourierTransform`, `star_fourier_apply`.
- STFT covariance and uniform continuity (`Gabor`): `stft_translateLp_modulateLp`,
  `stft_modulateLp_translateLp`, `norm_stft_timeFreqShiftLp`, `tendsto_stft_cocompact`,
  `uniformContinuous_stft`.
- Linear independence of translates (`Gabor`): `linearIndependent_translateLp`,
  `linearIndependent_translateLp_scaled`.
- Witnesses (`Gabor`): `reflectLp_gaussianWindowLp`, `reflectLp_hermiteWindowOneLp`,
  `isRealValuedLp_gaussianWindowLp`, `not_isRealValuedLp_I_smul_gaussianWindowLp`,
  `linearIndependent_translateLp_gaussianWindowLp`.

## References

* Philipp Grohs, Lukas Liehr, *On foundational discretization barriers in STFT phase retrieval*,
  arXiv:2111.02227 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap
  LineDeriv

namespace Gabor

/-! ### 1. Spatial reflection on `ℝ` and `L²(ℝ, ℂ)` -/

/-- Pointwise spatial reflection `(R f)(x) = f (-x)` on `ℝ → ℂ`. -/
def reflectFun (f : ℝ → ℂ) (x : ℝ) : ℂ := f (-x)

/-- Definitional unfolding of `Gabor.reflectFun`. -/
theorem reflectFun_def (f : ℝ → ℂ) : reflectFun f = fun x ↦ f (-x) := by rfl

/-- Pointwise evaluation of `Gabor.reflectFun`. -/
@[simp, grind =]
theorem reflectFun_apply (f : ℝ → ℂ) (x : ℝ) : reflectFun f x = f (-x) := by rfl

/-- Evaluating a reflected function at `-x` recovers `f x`. -/
theorem reflectFun_neg (f : ℝ → ℂ) (x : ℝ) : reflectFun f (-x) = f x := by
  simp only [reflectFun_apply, neg_neg]

/-- Pointwise reflection is an involution on `ℝ → ℂ`. -/
theorem reflectFun_reflectFun (f : ℝ → ℂ) : reflectFun (reflectFun f) = f :=
  funext fun x ↦ by simp only [reflectFun_apply, neg_neg]

/-- Unitary spatial reflection `R : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` acting a.e. by `f ↦ f (-·)`. -/
def reflectLp : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Measure.measurePreserving_neg (volume : Measure ℝ)) (.of_eq (funext neg_neg))

/-- Definitional unfolding of `Gabor.reflectLp`. -/
theorem reflectLp_def :
    reflectLp = Lp.compMeasurePreservingₗᵢEquiv ℂ
      (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Measure.measurePreserving_neg (volume : Measure ℝ)) (.of_eq (funext neg_neg)) := by rfl

/-- Almost-everywhere evaluation formula for `Gabor.reflectLp`. -/
theorem coeFn_reflectLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(reflectLp f) : ℝ → ℂ) =ᵐ[volume] reflectFun f := by
  simpa only [reflectLp_def, reflectFun_def, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (Measure.measurePreserving_neg (volume : Measure ℝ))
      (Measure.measurePreserving_neg (volume : Measure ℝ)) (.of_eq (funext neg_neg)) f

/-- Almost-everywhere evaluation of `reflectLp` on `hg.toLp g`. -/
theorem coeFn_reflectLp_toLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(reflectLp (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] reflectFun g :=
  (coeFn_reflectLp (hg.toLp g)).trans
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp)

/-- `reflectLp` is an involution on `L²(ℝ, ℂ)`. -/
@[simp, grind =]
theorem reflectLp_reflectLp (f : Lp ℂ 2 (volume : Measure ℝ)) : reflectLp (reflectLp f) = f :=
  Lp.ext (by
    filter_upwards [coeFn_reflectLp (reflectLp f),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_reflectLp f)] with x h1 h2
    simp only [Function.comp_apply, reflectFun_apply] at h1 h2
    rw [h1, h2, neg_neg])

/-- `reflectLp` is self-inverse as a linear isometry equivalence. -/
@[simp, grind =]
theorem reflectLp_symm : reflectLp.symm = reflectLp :=
  LinearIsometryEquiv.ext fun f ↦ reflectLp.injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, reflectLp_reflectLp])

/-- Spatial reflection preserves and reflects global phase equivalence `LpPhaseEquiv`. -/
theorem lpPhaseEquiv_reflectLp_iff (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    LpPhaseEquiv (reflectLp f) (reflectLp g) ↔ LpPhaseEquiv f g := by
  rw [lpPhaseEquiv_iff, lpPhaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, reflectLp.injective (by simpa only [map_smul] using hθ)⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ, map_smul reflectLp _ g⟩

/-- Reflection intertwines translations by negating the shift:
`T_τ (R f) = R (T_{-τ} f)`. -/
theorem translateLp_reflectLp (τ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp τ (reflectLp f) = reflectLp (translateLp (-τ) f) :=
  Lp.ext (by
    have hqmp_t := (measurePreserving_sub_right (volume : Measure ℝ) τ).quasiMeasurePreserving
    have hqmp_n := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [coeFn_translateLp τ (reflectLp f), hqmp_t.ae_eq_comp (coeFn_reflectLp f),
      coeFn_reflectLp (translateLp (-τ) f), hqmp_n.ae_eq_comp (coeFn_translateLp (-τ) f)]
      with x h1 h2 h3 h4
    simp only [Function.comp_apply, translateFun_apply, reflectFun_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg])

/-- Reflection intertwines modulations by negating the frequency:
`M_ν (R f) = R (M_{-ν} f)`. -/
theorem modulateLp_reflectLp (ν : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modulateLp ν (reflectLp f) = reflectLp (modulateLp (-ν) f) :=
  Lp.ext (by
    have hqmp_n := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [coeFn_modulateLp ν (reflectLp f), coeFn_reflectLp f,
      coeFn_reflectLp (modulateLp (-ν) f), hqmp_n.ae_eq_comp (coeFn_modulateLp (-ν) f)]
      with x h1 h2 h3 h4
    simp only [Function.comp_apply, modulateFun_apply, reflectFun_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    congr 2
    push_cast
    ring)

/-- Reflection intertwines time-frequency shifts:
`M_ν T_τ (R f) = R (M_{-ν} T_{-τ} f)`. -/
theorem timeFreqShiftLp_reflectLp (τ ν : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp τ ν (reflectLp f) = reflectLp (timeFreqShiftLp (-τ) (-ν) f) := by
  rw [timeFreqShiftLp_apply, timeFreqShiftLp_apply, translateLp_reflectLp, modulateLp_reflectLp]

private lemma fourier_reflectFun (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (reflectFun f) ξ = reflectFun (𝓕 f) ξ := by
  simp only [Real.fourier_eq', reflectFun_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [neg_neg]
  congr 2
  push_cast
  ring

/-- Spatial reflection commutes with the `L²` Fourier transform:
`𝓕 (R f) = R (𝓕 f)`. -/
theorem fourierTransform_reflectLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (reflectLp f) = reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      Lp.fourierTransformₗᵢ ℝ ℂ (reflectLp g) = reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have hr1 : Integrable (reflectFun (φ : ℝ → ℂ)) volume := by
    simpa only [reflectFun_def] using hφ1.comp_neg
  have hr2 : MemLp (reflectFun (φ : ℝ → ℂ)) 2 volume :=
    hφ2.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  apply Lp.ext
  rw [SchwartzMap.toLp_of_ne_zero φ two_ne_zero,
    Lp.ext ((coeFn_reflectLp_toLp hφ2).trans hr2.coeFn_toLp.symm),
    show Lp.fourierTransformₗᵢ ℝ ℂ (hφ2.toLp φ) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ)) from
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)]
  filter_upwards [hr1.coeFn_fourier_toLp hr2,
    coeFn_reflectLp_toLp (hφ1.memLp_fourier_two hφ2)] with ξ h1 h2
  change ⇑(𝓕 (hr2.toLp (reflectFun φ)) : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  rw [h1, h2, fourier_reflectFun]

/-- The inverse `L²` Fourier transform equals reflection composed with the forward transform:
`𝓕⁻¹ f = R (𝓕 f)`. -/
theorem fourierInv_eq_reflectLp_fourierTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm f = reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm g = reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  change 𝓕⁻ (φ.toLp 2 volume) = reflectLp (𝓕 (φ.toLp 2 volume))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕⁻ φ).coeFn_toLp (p := 2) two_ne_zero volume,
    coeFn_reflectLp ((𝓕 φ).toLp 2 volume),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume)] with ξ h1 h2 h3
  simp only [Function.comp_apply, reflectFun_apply] at h2 h3
  rw [h1, h2, h3, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg]

/-- Applying the `L²` Fourier transform twice yields spatial reflection: `𝓕 (𝓕 f) = R f`. -/
theorem fourierTransform_fourierTransform_eq_reflectLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ f) = reflectLp f := by
  have h := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ)
    (fourierInv_eq_reflectLp_fourierTransform f).symm
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply, fourierTransform_reflectLp] at h
  exact (reflectLp_reflectLp _).symm.trans (congrArg reflectLp h)

/-- Inverse `L²` Fourier intertwining with translation:
`𝓕⁻¹ (T_τ f) = M_τ (𝓕⁻¹ f)`. -/
theorem fourierInv_translateLp (τ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm (translateLp τ f) =
      modulateLp τ ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply, fourierTransform_modulateLp,
    (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]

/-- Inverse `L²` Fourier intertwining with modulation:
`𝓕⁻¹ (M_ν f) = T_{-ν} (𝓕⁻¹ f)`. -/
theorem fourierInv_modulateLp (ν : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm (modulateLp ν f) =
      translateLp (-ν) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply, fourierTransform_translateLp, neg_neg,
    (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]

/-! ### 2. Complex conjugation and real-valued `L²` signals -/

private lemma star_exp_two_pi_I_mul_sym (a b : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((-a : ℝ) : ℂ) * (b : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Conjugation intertwines translations: `star (T_τ f) = T_τ (star f)`. -/
theorem star_translateLp (τ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    star (translateLp τ f) = translateLp τ (star f) :=
  Lp.ext (by
    have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) τ).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_star (translateLp τ f), coeFn_translateLp τ f,
      coeFn_translateLp τ (star f), hqmp.ae_eq_comp (Lp.coeFn_star f)] with x h1 h2 h3 h4
    simp only [Pi.star_apply, Function.comp_apply, translateFun_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4])

/-- Conjugation intertwines modulations by negating the frequency:
`star (M_ν f) = M_{-ν} (star f)`. -/
theorem star_modulateLp (ν : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    star (modulateLp ν f) = modulateLp (-ν) (star f) :=
  Lp.ext (by
    filter_upwards [Lp.coeFn_star (modulateLp ν f), coeFn_modulateLp ν f,
      coeFn_modulateLp (-ν) (star f), Lp.coeFn_star f] with x h1 h2 h3 h4
    simp only [Pi.star_apply, modulateFun_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, star_mul', star_exp_two_pi_I_mul_sym, mul_comm])

/-- Conjugation intertwines time-frequency shifts:
`star (M_ν T_τ f) = M_{-ν} T_τ (star f)`. -/
theorem star_timeFreqShiftLp (τ ν : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    star (timeFreqShiftLp τ ν f) = timeFreqShiftLp τ (-ν) (star f) := by
  rw [timeFreqShiftLp_apply, timeFreqShiftLp_apply, star_modulateLp, star_translateLp]

/-- Conjugation commutes with spatial reflection: `star (R f) = R (star f)`. -/
theorem star_reflectLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    star (reflectLp f) = reflectLp (star f) :=
  Lp.ext (by
    have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_star (reflectLp f), coeFn_reflectLp f,
      coeFn_reflectLp (star f), hqmp.ae_eq_comp (Lp.coeFn_star f)] with x h1 h2 h3 h4
    simp only [Pi.star_apply, Function.comp_apply, reflectFun_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4])

/-- Pointwise conjugation symmetry of the Fourier integral:
`star (𝓕 f ξ) = reflectFun (𝓕 (fun t ↦ star (f t))) ξ`. -/
theorem star_fourier_apply (f : ℝ → ℂ) (ξ : ℝ) :
    star (𝓕 f ξ) = reflectFun (𝓕 (fun t ↦ star (f t))) ξ := by
  simp only [Real.fourier_eq', reflectFun_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [Complex.star_def, ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.conjCLE_apply, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Conjugation intertwines the `L²` Fourier transform with reflection:
`star (𝓕 f) = R (𝓕 (star f))`. -/
theorem star_fourierTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    star (Lp.fourierTransformₗᵢ ℝ ℂ f) = reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ (star f)) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      star (Lp.fourierTransformₗᵢ ℝ ℂ g) = reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ (star g)))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (continuous_star.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
      (reflectLp.continuous.comp ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp continuous_star)))
    fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  let φ_conj : 𝓢(ℝ, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hstar_sch : star (φ.toLp 2 (volume : Measure ℝ)) = φ_conj.toLp 2 (volume : Measure ℝ) :=
    Lp.ext (by
      filter_upwards [Lp.coeFn_star (φ.toLp 2 (volume : Measure ℝ)),
        φ.coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ),
        φ_conj.coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ)]
        with t h1 h2 h3
      rw [h1, Pi.star_apply, h2, h3]
      rfl)
  change star (𝓕 (φ.toLp 2 (volume : Measure ℝ))) =
    reflectLp (𝓕 (star (φ.toLp 2 (volume : Measure ℝ))))
  rw [hstar_sch, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((𝓕 φ).toLp 2 (volume : Measure ℝ)),
    (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ),
    coeFn_reflectLp ((𝓕 φ_conj).toLp 2 volume),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ_conj).coeFn_toLp (p := 2) two_ne_zero (volume : Measure ℝ))] with ξ h1 h2 h3 h4
  simp only [Pi.star_apply, Function.comp_apply, reflectFun_apply] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, star_fourier_apply]
  rfl

/-- Predicate that an `L²(ℝ, ℂ)` element is almost everywhere real-valued. -/
def IsRealValuedLp (f : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ t ∂volume, ((f : ℝ → ℂ) t).im = 0

/-- Definitional unfolding of `Gabor.IsRealValuedLp`. -/
theorem isRealValuedLp_def (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsRealValuedLp f = ∀ᵐ t ∂volume, ((f : ℝ → ℂ) t).im = 0 := by rfl

/-- Characterization of `Gabor.IsRealValuedLp`. -/
@[simp, grind =]
theorem isRealValuedLp_iff {f : Lp ℂ 2 (volume : Measure ℝ)} :
    IsRealValuedLp f ↔ ∀ᵐ t ∂volume, ((f : ℝ → ℂ) t).im = 0 := by rfl

/-- An `L²(ℝ, ℂ)` function is almost everywhere real-valued if and only if `star f = f`. -/
theorem isRealValuedLp_iff_star_eq_self (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsRealValuedLp f ↔ star f = f := by
  constructor
  · intro hf
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star f, hf] with t ht him
    rw [ht, Pi.star_apply, Complex.star_def, Complex.conj_eq_iff_im.mpr him]
  · intro hstar
    rw [isRealValuedLp_iff]
    filter_upwards [Lp.coeFn_star f] with t ht
    have hpt : star ((f : ℝ → ℂ) t) = (f : ℝ → ℂ) t := by
      rw [← Pi.star_apply, ← ht, hstar]
    exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hpt)

/-- The zero `L²` function is real-valued. -/
theorem isRealValuedLp_zero : IsRealValuedLp (0 : Lp ℂ 2 (volume : Measure ℝ)) :=
  (isRealValuedLp_iff_star_eq_self 0).mpr (star_zero _)

/-- Real-valued `L²` functions are closed under addition. -/
theorem IsRealValuedLp.add {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsRealValuedLp f) (hg : IsRealValuedLp g) : IsRealValuedLp (f + g) := by
  rw [isRealValuedLp_iff_star_eq_self] at hf hg ⊢
  rw [star_add, hf, hg]

/-- Real-valued `L²` functions are closed under subtraction. -/
theorem IsRealValuedLp.sub {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsRealValuedLp f) (hg : IsRealValuedLp g) : IsRealValuedLp (f - g) := by
  rw [isRealValuedLp_iff_star_eq_self] at hf hg ⊢
  rw [star_sub, hf, hg]

/-- Real-valued `L²` functions are closed under negation. -/
theorem IsRealValuedLp.neg {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsRealValuedLp f) : IsRealValuedLp (-f) := by
  rw [isRealValuedLp_iff_star_eq_self] at hf ⊢
  rw [star_neg, hf]

/-- Real-valued `L²` functions are closed under real scalar multiplication `r • f`. -/
theorem IsRealValuedLp.smul_real {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsRealValuedLp f) (r : ℝ) : IsRealValuedLp (r • f) := by
  rw [isRealValuedLp_iff_star_eq_self] at hf ⊢
  rw [star_smul, star_trivial, hf]

/-- Real-valued `L²` functions are closed under scalar multiplication `(r : ℂ) • f`. -/
theorem IsRealValuedLp.smul_ofReal {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsRealValuedLp f) (r : ℝ) : IsRealValuedLp ((r : ℂ) • f) := by
  rw [isRealValuedLp_iff_star_eq_self] at hf ⊢
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, hf]

/-- Translation preserves and reflects real-valuedness on `L²(ℝ, ℂ)`. -/
theorem isRealValuedLp_translateLp_iff (τ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsRealValuedLp (translateLp τ f) ↔ IsRealValuedLp f := by
  simp only [isRealValuedLp_iff_star_eq_self, star_translateLp, (translateLp τ).injective.eq_iff]

/-- Spatial reflection preserves and reflects real-valuedness on `L²(ℝ, ℂ)`. -/
theorem isRealValuedLp_reflectLp_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    IsRealValuedLp (reflectLp f) ↔ IsRealValuedLp f := by
  simp only [isRealValuedLp_iff_star_eq_self, star_reflectLp, reflectLp.injective.eq_iff]

/-! ### 3. STFT covariance, decay at infinity, and uniform continuity -/

/-- Time-frequency covariance of the STFT under `translateLp τ (modulateLp ν f)`:
`V_g (T_τ M_ν f) (x, ω) = exp (-2π i τ ω) * V_g f (x - τ, ω - ν)`. -/
theorem stft_translateLp_modulateLp (g f : Lp ℂ 2 (volume : Measure ℝ)) (τ ν x ω : ℝ) :
    stft g (translateLp τ (modulateLp ν f)) x ω =
      Complex.exp (-2 * Real.pi * Complex.I * τ * ω) * stft g f (x - τ) (ω - ν) := by
  rw [stft_apply, stft_apply, ← (translateLp τ).symm.inner_map_map,
    (translateLp τ).symm_apply_apply, translateLp_symm,
    ← (modulateLp ν).symm.inner_map_map, (modulateLp ν).symm_apply_apply, modulateLp_symm,
    timeFreqShiftLp_apply, translateLp_modulateLp_comm, map_smul, inner_smul_left,
    timeFreqShiftLp_apply, ← modulateLp_add, ← translateLp_add, ← timeFreqShiftLp_apply,
    show -ν + ω = ω - ν by ring, show -τ + x = x - τ by ring]
  congr 1
  rw [starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Time-frequency covariance of the STFT under `modulateLp b (translateLp a f)`:
`V_g (M_b T_a f) (a + x, b + ω) = exp (-2π i a ω) * V_g f (x, ω)`. -/
theorem stft_modulateLp_translateLp (g f : Lp ℂ 2 (volume : Measure ℝ)) (a b x ω : ℝ) :
    stft g (modulateLp b (translateLp a f)) (a + x) (b + ω) =
      Complex.exp (-2 * Real.pi * Complex.I * a * ω) * stft g f x ω := by
  rw [stft_apply, stft_apply, timeFreqShiftLp_apply, ← (modulateLp b).symm.inner_map_map,
    (modulateLp b).symm_apply_apply, modulateLp_symm, ← modulateLp_add,
    show -b + (b + ω) = ω by ring, ← (translateLp a).symm.inner_map_map,
    (translateLp a).symm_apply_apply, translateLp_symm, translateLp_modulateLp_comm,
    inner_smul_left, timeFreqShiftLp_apply, ← translateLp_add,
    show -a + (a + x) = x by ring, ← timeFreqShiftLp_apply]
  congr 1
  rw [starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Time-frequency shifts shift the STFT modulus without changing its amplitude:
`‖V_g (M_b T_a f) (a + x, b + ω)‖ = ‖V_g f (x, ω)‖`. -/
theorem norm_stft_timeFreqShiftLp (g f : Lp ℂ 2 (volume : Measure ℝ)) (a b x ω : ℝ) :
    ‖stft g (timeFreqShiftLp a b f) (a + x) (b + ω)‖ = ‖stft g f x ω‖ := by
  rw [timeFreqShiftLp_apply, stft_modulateLp_translateLp, norm_mul,
    show -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (ω : ℂ) =
      ((-2 * Real.pi * a * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_stftFun_schwartz_le_spatial (φ ψ : 𝓢(ℝ, ℂ)) (x ω : ℝ) :
    (1 + |x|) * ‖stftFun (φ : ℝ → ℂ) (ψ : ℝ → ℂ) x ω‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 1 0 φ) *
        ∫ t : ℝ, (1 + |t|) * ‖ψ t‖ := by
  let Cφ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 1 0 φ
  have hCφ_nonneg : 0 ≤ Cφ := by positivity
  have hint_t : Integrable (fun t : ℝ ↦ (1 + |t|) * ‖ψ t‖) volume := by
    have h0 := ψ.integrable_pow_mul (volume : Measure ℝ) 0
    have h1 := ψ.integrable_pow_mul (volume : Measure ℝ) 1
    refine (h0.add h1).congr (.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, pow_zero, pow_one, one_mul, Real.norm_eq_abs]
    ring
  have hbd_φ : ∀ u : ℝ, (1 + |u|) * ‖φ u‖ ≤ Cφ := fun u ↦ by
    have h0 : ‖φ u‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
      simpa using φ.norm_le_seminorm ℝ u
    have h1 : |u| * ‖φ u‖ ≤ SchwartzMap.seminorm ℝ 1 0 φ := by
      simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 1 0 φ u
    calc (1 + |u|) * ‖φ u‖ = ‖φ u‖ + |u| * ‖φ u‖ := by ring
      _ ≤ SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 1 0 φ := add_le_add h0 h1
  have hint_prod : Integrable (fun t : ℝ ↦ ‖ψ t‖ * ‖φ (t - x)‖) volume :=
    ((ψ.integrable.norm).const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
      (ψ.continuous.norm.mul (φ.continuous.comp (continuous_id.sub continuous_const)).norm
        ).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa using φ.norm_le_seminorm ℝ (t - x))
          (norm_nonneg _))
  have hnorm_stft : ‖stftFun (φ : ℝ → ℂ) (ψ : ℝ → ℂ) x ω‖ ≤ ∫ t : ℝ, ‖ψ t‖ * ‖φ (t - x)‖ := by
    rw [stftFun_apply]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hint_prod (.of_forall fun t ↦ ?_))
    dsimp only
    rw [norm_mul, norm_mul, norm_star,
      show -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ω : ℂ) =
        ((-2 * Real.pi * t * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc (1 + |x|) * ‖stftFun (φ : ℝ → ℂ) (ψ : ℝ → ℂ) x ω‖
      ≤ (1 + |x|) * ∫ t : ℝ, ‖ψ t‖ * ‖φ (t - x)‖ :=
        mul_le_mul_of_nonneg_left hnorm_stft (by positivity)
    _ = ∫ t : ℝ, (1 + |x|) * (‖ψ t‖ * ‖φ (t - x)‖) := (integral_const_mul _ _).symm
    _ ≤ ∫ t : ℝ, ((1 + |t|) * ‖ψ t‖) * Cφ := by
        refine integral_mono (hint_prod.const_mul _) (hint_t.mul_const Cφ) fun t ↦ ?_
        have hx_le : 1 + |x| ≤ (1 + |t|) * (1 + |t - x|) := by
          have htri : |x| ≤ |t| + |t - x| := by
            simpa [sub_sub_cancel] using abs_sub t (t - x)
          nlinarith [abs_nonneg t, abs_nonneg (t - x)]
        calc (1 + |x|) * (‖ψ t‖ * ‖φ (t - x)‖)
            ≤ ((1 + |t|) * (1 + |t - x|)) * (‖ψ t‖ * ‖φ (t - x)‖) :=
              mul_le_mul_of_nonneg_right hx_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ((1 + |t|) * ‖ψ t‖) * ((1 + |t - x|) * ‖φ (t - x)‖) := by ring
          _ ≤ ((1 + |t|) * ‖ψ t‖) * Cφ :=
              mul_le_mul_of_nonneg_left (hbd_φ (t - x)) (by positivity)
    _ = Cφ * ∫ t : ℝ, (1 + |t|) * ‖ψ t‖ := by rw [integral_mul_const, mul_comm]

private lemma norm_stftFun_schwartz_le_freq (φ ψ : 𝓢(ℝ, ℂ)) (x ω : ℝ) :
    2 * Real.pi * |ω| * ‖stftFun (φ : ℝ → ℂ) (ψ : ℝ → ℂ) x ω‖ ≤
      SchwartzMap.seminorm ℝ 0 0 φ * (∫ t : ℝ, ‖(∂_{(1 : ℝ)} ψ) t‖) +
        SchwartzMap.seminorm ℝ 0 0 (∂_{(1 : ℝ)} φ) * (∫ t : ℝ, ‖ψ t‖) := by
  let h : ℝ → ℂ := fun t ↦ ψ t * star (φ (t - x))
  have hstft_eq : stftFun (φ : ℝ → ℂ) (ψ : ℝ → ℂ) x ω = 𝓕 h ω := by
    rw [stftFun_apply, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, h]
    rw [show ↑(-2 * Real.pi * (ω * t)) * Complex.I =
      -2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ) by push_cast; ring]
    ring
  have hφ_deriv : ∀ u : ℝ, deriv (φ : ℝ → ℂ) u = (∂_{(1 : ℝ)} φ) u := fun u ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hψ_deriv : ∀ t : ℝ, deriv (ψ : ℝ → ℂ) t = (∂_{(1 : ℝ)} ψ) t := fun t ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hh_deriv_formula : ∀ t : ℝ,
      HasDerivAt h ((∂_{(1 : ℝ)} ψ) t * star (φ (t - x)) + ψ t * star ((∂_{(1 : ℝ)} φ) (t - x)))
        t := fun t ↦ by
    have hdψ : HasDerivAt (ψ : ℝ → ℂ) ((∂_{(1 : ℝ)} ψ) t) t := by
      rw [← hψ_deriv t]
      exact ψ.differentiableAt.hasDerivAt
    have hdφ_sub : HasDerivAt (fun s : ℝ ↦ (φ : ℝ → ℂ) (s - x)) ((∂_{(1 : ℝ)} φ) (t - x)) t := by
      have hdφ : HasDerivAt (φ : ℝ → ℂ) ((∂_{(1 : ℝ)} φ) (t - x)) (t - x) := by
        rw [← hφ_deriv (t - x)]
        exact φ.differentiableAt.hasDerivAt
      simpa only [Function.comp_def, one_smul] using hdφ.scomp t ((hasDerivAt_id' t).sub_const x)
    have hdφ_star : HasDerivAt (fun s : ℝ ↦ star ((φ : ℝ → ℂ) (s - x)))
        (star ((∂_{(1 : ℝ)} φ) (t - x))) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdφ_sub
    exact hdψ.mul hdφ_star
  have hh_diff : Differentiable ℝ h := fun t ↦ (hh_deriv_formula t).differentiableAt
  have hh_deriv_eq : deriv h = fun t ↦
      (∂_{(1 : ℝ)} ψ) t * star (φ (t - x)) + ψ t * star ((∂_{(1 : ℝ)} φ) (t - x)) :=
    funext fun t ↦ (hh_deriv_formula t).deriv
  have hh_int : Integrable h volume :=
    ((ψ.integrable.norm).const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
      (ψ.continuous.mul (continuous_star.comp
        (φ.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 φ)]
        exact mul_le_mul_of_nonneg_left (by simpa using φ.norm_le_seminorm ℝ (t - x))
          (norm_nonneg _))
  have hh_deriv_int : Integrable (deriv h) volume := by
    rw [hh_deriv_eq]
    refine (((∂_{(1 : ℝ)} ψ).integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).add
      ((ψ.integrable.norm).const_mul (SchwartzMap.seminorm ℝ 0 0 (∂_{(1 : ℝ)} φ)))).mono'
      (by fun_prop : Continuous (fun t ↦ (∂_{(1 : ℝ)} ψ) t * star (φ (t - x)) +
        ψ t * star ((∂_{(1 : ℝ)} φ) (t - x)))).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · dsimp only
      rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 φ)]
      exact mul_le_mul_of_nonneg_left (by simpa using φ.norm_le_seminorm ℝ (t - x))
        (norm_nonneg _)
    · dsimp only
      rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 (∂_{(1 : ℝ)} φ))]
      exact mul_le_mul_of_nonneg_left (by simpa using (∂_{(1 : ℝ)} φ).norm_le_seminorm ℝ (t - x))
        (norm_nonneg _)
  have hfderiv := congrFun (Real.fourier_deriv hh_int hh_diff hh_deriv_int) ω
  have hnorm_eq : ‖𝓕 (deriv h) ω‖ = 2 * Real.pi * |ω| * ‖stftFun (φ : ℝ → ℂ) (ψ : ℝ → ℂ) x ω‖ := by
    rw [hfderiv, smul_eq_mul, ← hstft_eq, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_eq]
  refine (Real.norm_fourier_le_integral_norm (deriv h) ω).trans ?_
  have hint_bd : Integrable (fun t : ℝ ↦
      SchwartzMap.seminorm ℝ 0 0 φ * ‖(∂_{(1 : ℝ)} ψ) t‖ +
        SchwartzMap.seminorm ℝ 0 0 (∂_{(1 : ℝ)} φ) * ‖ψ t‖) volume :=
    ((∂_{(1 : ℝ)} ψ).integrable.norm.const_mul _).add (ψ.integrable.norm.const_mul _)
  refine (integral_mono hh_deriv_int.norm hint_bd fun t ↦ ?_).trans_eq ?_
  · dsimp only
    rw [hh_deriv_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 φ)]
      exact mul_le_mul_of_nonneg_left (by simpa using φ.norm_le_seminorm ℝ (t - x))
        (norm_nonneg _)
    · rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 (∂_{(1 : ℝ)} φ))]
      exact mul_le_mul_of_nonneg_left (by simpa using (∂_{(1 : ℝ)} φ).norm_le_seminorm ℝ (t - x))
        (norm_nonneg _)
  · rw [integral_add ((∂_{(1 : ℝ)} ψ).integrable.norm.const_mul _) (ψ.integrable.norm.const_mul _),
      integral_const_mul, integral_const_mul]

private lemma tendsto_stft_cocompact_schwartz (φ ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun p : ℝ × ℝ ↦ stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2)
      (cocompact (ℝ × ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M₁ : ℝ := (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 1 0 φ) *
    ∫ t : ℝ, (1 + |t|) * ‖ψ t‖
  let M₂ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ * (∫ t : ℝ, ‖(∂_{(1 : ℝ)} ψ) t‖) +
    SchwartzMap.seminorm ℝ 0 0 (∂_{(1 : ℝ)} φ) * (∫ t : ℝ, ‖ψ t‖)
  let R : ℝ := max (max (M₁ / ε) (M₂ / (2 * Real.pi * ε))) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ × ℝ) R, isCompact_closedBall 0 R,
    fun p hp ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def,
    lt_max_iff] at hp
  change dist (stft (φ.toLp 2 (volume : Measure ℝ)) (ψ.toLp 2 (volume : Measure ℝ)) p.1 p.2) 0 < ε
  rw [dist_zero_right, SchwartzMap.toLp_of_ne_zero φ two_ne_zero,
    SchwartzMap.toLp_of_ne_zero ψ two_ne_zero,
    stft_toLp_eq_stftFun (φ.memLp 2 two_ne_zero volume) (ψ.memLp 2 two_ne_zero volume)]
  rcases hp with hxp | hωp
  · have h1x : R < 1 + |p.1| := by
      have : R < ‖p.1‖ := hxp
      rw [Real.norm_eq_abs] at this
      linarith
    have hM1_lt : M₁ < (1 + |p.1|) * ε := by
      have hle : M₁ / ε ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      calc M₁ = (M₁ / ε) * ε := by field_simp [hε.ne']
        _ ≤ R * ε := mul_le_mul_of_nonneg_right hle hε.le
        _ < (1 + |p.1|) * ε := mul_lt_mul_of_pos_right h1x hε
    have hbd := (norm_stftFun_schwartz_le_spatial φ ψ p.1 p.2).trans_lt hM1_lt
    exact (lt_of_mul_lt_mul_left hbd (by positivity))
  · have hω_pos : 0 < |p.2| := lt_of_lt_of_le hR_pos (by simpa [Real.norm_eq_abs] using hωp.le)
    have hM2_lt : M₂ < 2 * Real.pi * |p.2| * ε := by
      have hle : M₂ / (2 * Real.pi * ε) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      have hω_lt : R < |p.2| := by simpa [Real.norm_eq_abs] using hωp
      have hpiε : 0 < 2 * Real.pi * ε := by positivity
      calc M₂ = (M₂ / (2 * Real.pi * ε)) * (2 * Real.pi * ε) := by field_simp [hpiε.ne']
        _ ≤ R * (2 * Real.pi * ε) := mul_le_mul_of_nonneg_right hle hpiε.le
        _ < |p.2| * (2 * Real.pi * ε) := mul_lt_mul_of_pos_right hω_lt hpiε
        _ = 2 * Real.pi * |p.2| * ε := by ring
    have hbd := (norm_stftFun_schwartz_le_freq φ ψ p.1 p.2).trans_lt hM2_lt
    exact (lt_of_mul_lt_mul_left hbd (by positivity))

/-- The short-time Fourier transform of any `g, f ∈ L²(ℝ, ℂ)` vanishes at infinity on `ℝ × ℝ`:
`stft g f p.1 p.2 → 0` along `cocompact (ℝ × ℝ)`. -/
theorem tendsto_stft_cocompact (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun p : ℝ × ℝ ↦ stft g f p.1 p.2) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hdense g) ((ε / 3) / (‖f‖ + 1))
    (by positivity)
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := Metric.mem_closure_iff.mp (hdense f)
    ((ε / 3) / (‖φ.toLp 2 (volume : Measure ℝ)‖ + 1)) (by positivity)
  have hsch := Metric.tendsto_nhds.mp (tendsto_stft_cocompact_schwartz φ ψ) (ε / 3) (by positivity)
  filter_upwards [hsch] with p hp
  have hsplit : stft g f p.1 p.2 =
      stft (g - φ.toLp 2 volume) f p.1 p.2 +
        stft (φ.toLp 2 volume) (f - ψ.toLp 2 volume) p.1 p.2 +
        stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2 := by
    rw [stft_sub_left, stft_sub_right]
    ring
  have h1 : ‖stft (g - φ.toLp 2 volume) f p.1 p.2‖ < ε / 3 := by
    calc ‖stft (g - φ.toLp 2 volume) f p.1 p.2‖
        ≤ ‖g - φ.toLp 2 volume‖ * ‖f‖ := norm_stft_le _ f p.1 p.2
      _ ≤ ‖g - φ.toLp 2 volume‖ * (‖f‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ((ε / 3) / (‖f‖ + 1)) * (‖f‖ + 1) := by
          gcongr
          simpa [dist_eq_norm, norm_sub_rev] using hφ
      _ = ε / 3 := div_mul_cancel₀ _ (by positivity)
  have h2 : ‖stft (φ.toLp 2 volume) (f - ψ.toLp 2 volume) p.1 p.2‖ < ε / 3 := by
    calc ‖stft (φ.toLp 2 volume) (f - ψ.toLp 2 volume) p.1 p.2‖
        ≤ ‖φ.toLp 2 volume‖ * ‖f - ψ.toLp 2 volume‖ := norm_stft_le _ _ p.1 p.2
      _ ≤ (‖φ.toLp 2 volume‖ + 1) * ‖f - ψ.toLp 2 volume‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖φ.toLp 2 volume‖ + 1) * ((ε / 3) / (‖φ.toLp 2 volume‖ + 1)) := by
          gcongr
          simpa [dist_eq_norm, norm_sub_rev] using hψ
      _ = ε / 3 := mul_div_cancel₀ _ (by positivity)
  have h3 : ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ < ε / 3 := by
    simpa only [dist_zero_right] using hp
  rw [dist_zero_right, hsplit]
  calc ‖stft (g - φ.toLp 2 volume) f p.1 p.2 +
          stft (φ.toLp 2 volume) (f - ψ.toLp 2 volume) p.1 p.2 +
          stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖
      ≤ ‖stft (g - φ.toLp 2 volume) f p.1 p.2 +
            stft (φ.toLp 2 volume) (f - ψ.toLp 2 volume) p.1 p.2‖ +
          ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ := norm_add_le _ _
    _ ≤ ‖stft (g - φ.toLp 2 volume) f p.1 p.2‖ +
          ‖stft (φ.toLp 2 volume) (f - ψ.toLp 2 volume) p.1 p.2‖ +
          ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

/-- The short-time Fourier transform `(x, ω) ↦ stft g f x ω` is uniformly continuous on `ℝ × ℝ`
for all `g, f ∈ L²(ℝ, ℂ)`. -/
theorem uniformContinuous_stft (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    UniformContinuous (fun p : ℝ × ℝ ↦ stft g f p.1 p.2) :=
  (continuous_stft g f).uniformContinuous_of_tendsto_cocompact (tendsto_stft_cocompact g f)

/-! ### 4. Linear independence of `L²` translates -/

private lemma countable_zeros_of_differentiable_ne_zero {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hne : H ≠ 0) : ({ζ : ℂ | H ζ = 0}).Countable := by
  have hA : AnalyticOnNhd ℂ H univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hH
  have hisol : ∀ z ∈ {ζ : ℂ | H ζ = 0}, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, H w = 0 → w = z := by
    intro z _
    rcases (hA z trivial).eventually_eq_zero_or_eventually_ne_zero with hzero | hne_loc
    · exact False.elim (hne (funext fun w ↦
        hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero
          (mem_univ w)))
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_loc
      obtain ⟨r, hr, hball⟩ := hne_loc
      refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun w hw hHw ↦ ?_⟩
      by_contra hne_wz
      exact hball (Metric.mem_ball.mp hw) hne_wz hHw
  rw [show ({ζ : ℂ | H ζ = 0}) = ⋃ k : ℕ, ({ζ : ℂ | H ζ = 0} ∩ Metric.closedBall 0 k) by
    ext ζ
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ ⟨Nat.ceil ‖ζ‖, h, Nat.le_ceil ‖ζ‖⟩, fun ⟨_, h, _⟩ ↦ h⟩]
  refine Set.countable_iUnion fun k ↦ ?_
  have hK_comp : IsCompact ({ζ : ℂ | H ζ = 0} ∩ Metric.closedBall 0 k) :=
    (isCompact_closedBall (0 : ℂ) k).inter_left (isClosed_eq hH.continuous continuous_const)
  choose U hU_open hzU hU_uniq using hisol
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun z : {ζ : ℂ | H ζ = 0} ↦ U z.val z.property)
    (fun z ↦ hU_open z.val z.property) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz.1⟩, hzU z hz.1⟩)
  exact ((t.finite_toSet.image Subtype.val).subset fun w hw ↦ by
    obtain ⟨z, hz_mem, hwU⟩ := mem_iUnion₂.mp (ht hw)
    exact ⟨z, hz_mem, (hU_uniq z.val z.property w hwU hw.1).symm⟩).countable

private lemma coeFn_sum_smul_modulateLp (s : Finset ℝ) (c : ℝ → ℂ)
    (w : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(∑ a ∈ s, c a • modulateLp (-a) w) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (∑ a ∈ s, c a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (ξ : ℂ))) *
        w ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • modulateLp (-a) w) (∑ b ∈ s, c b • modulateLp (-b) w),
      Lp.coeFn_smul (c a) (modulateLp (-a) w), coeFn_modulateLp (-a) w, ih]
      with ξ hadd hsmul hmod hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmod, modulateFun_apply, hsum,
      Finset.sum_insert ha, add_mul,
      show Complex.exp (2 * Real.pi * Complex.I * ↑(-a : ℝ) * (ξ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (ξ : ℂ)) by
          congr 1; push_cast; ring]
    ring

private lemma exp_trig_sum_ne_zero {s : Finset ℝ} (hs : s.Nonempty) {c : ℝ → ℂ}
    (hc : ∀ a ∈ s, c a ≠ 0) :
    (fun z : ℂ ↦ ∑ a ∈ s, c a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * z)) ≠ 0 := by
  let aMax : ℝ := s.max' hs
  have haMax_mem : aMax ∈ s := Finset.max'_mem s hs
  have hlim : Tendsto (fun y : ℝ ↦
      Complex.exp (-(2 * Real.pi * aMax * y : ℝ)) *
        ∑ a ∈ s, c a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (Complex.I * (y : ℂ))))
      atTop (𝓝 (c aMax)) := by
    have hrewrite : ∀ y : ℝ,
        Complex.exp (-(2 * Real.pi * aMax * y : ℝ)) *
          ∑ a ∈ s, c a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (Complex.I * (y : ℂ))) =
        c aMax + ∑ a ∈ s.erase aMax,
          c a * Complex.exp ((2 * Real.pi * (a - aMax) * y : ℝ) : ℂ) := fun y ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase s _ haMax_mem]
      congr 1
      · rw [mul_left_comm, ← Complex.exp_add,
          show (-(2 * Real.pi * aMax * y : ℝ) : ℂ) +
              (-2 * Real.pi * Complex.I * (aMax : ℂ) * (Complex.I * (y : ℂ))) = 0 by
            push_cast
            linear_combination -2 * (Real.pi : ℂ) * (aMax : ℂ) * (y : ℂ) * Complex.I_sq,
          Complex.exp_zero, mul_one]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        linear_combination -2 * (Real.pi : ℂ) * (a : ℂ) * (y : ℂ) * Complex.I_sq
    simp_rw [hrewrite]
    rw [show 𝓝 (c aMax) = 𝓝 (c aMax + ∑ _ ∈ s.erase aMax, (0 : ℂ)) by simp]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun a ha ↦ ?_)
    have ha_lt : a < aMax :=
      lt_of_le_of_ne (Finset.le_max' s a (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha)
    have hcoeff_neg : 2 * Real.pi * (a - aMax) < 0 := by nlinarith [Real.pi_pos]
    have hexp_real : Tendsto (fun y : ℝ ↦ Real.exp (2 * Real.pi * (a - aMax) * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hcoeff_neg tendsto_id)
    have hexp_c : Tendsto (fun y : ℝ ↦ Complex.exp ((2 * Real.pi * (a - aMax) * y : ℝ) : ℂ))
        atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hexp_real).congr (fun y ↦ by
        simp only [Function.comp_apply, Complex.ofReal_exp]) |>.trans (by simp)
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp_c
  obtain ⟨y, hy⟩ := (hlim.eventually_ne (hc aMax haMax_mem)).exists
  intro hzero
  have hval := congrFun hzero (Complex.I * (y : ℂ))
  simp only [Pi.zero_apply] at hval
  rw [hval, mul_zero] at hy
  exact hy rfl

/-- **Linear independence of `L²` translates** (Christensen): for any nonzero
`v ∈ L²(ℝ, ℂ)`, the family `{T_a v}_{a ∈ ℝ}` is `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_translateLp {v : Lp ℂ 2 (volume : Measure ℝ)} (hv : v ≠ 0) :
    LinearIndependent ℂ (fun a : ℝ ↦ translateLp a v) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl_ne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl_ne
  have hl_sum : ∑ a ∈ l.support, l a • translateLp a v = 0 := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hF_sum : ∑ a ∈ l.support, l a • modulateLp (-a) (Lp.fourierTransformₗᵢ ℝ ℂ v) = 0 := by
    have h := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ) hl_sum
    rw [map_sum, map_zero] at h
    refine (Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) h)
    rw [map_smul, fourierTransform_translateLp]
  let H : ℂ → ℂ := fun z ↦
    ∑ a ∈ l.support, l a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * z)
  have hH_diff : Differentiable ℂ H := by
    change Differentiable ℂ (fun z : ℂ ↦
      ∑ a ∈ l.support, l a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * z))
    fun_prop
  have hH_ne : H ≠ 0 :=
    exp_trig_sum_ne_zero hsupp fun a ha ↦ Finsupp.mem_support_iff.mp ha
  have hzeros_count : ({ξ : ℝ | H (ξ : ℂ) = 0}).Countable :=
    (countable_zeros_of_differentiable_ne_zero hH_diff hH_ne).preimage Complex.ofReal_injective
  have hH_ae_ne : ∀ᵐ ξ : ℝ ∂volume, H (ξ : ℂ) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hzeros_count.measure_zero (volume : Measure ℝ)
  have hprod_ae : ∀ᵐ ξ : ℝ ∂volume,
      H (ξ : ℂ) * (Lp.fourierTransformₗᵢ ℝ ℂ v : ℝ → ℂ) ξ = 0 := by
    have h0 : (⇑(∑ a ∈ l.support, l a • modulateLp (-a) (Lp.fourierTransformₗᵢ ℝ ℂ v)) : ℝ → ℂ)
        =ᵐ[volume] (0 : ℝ → ℂ) := by
      rw [hF_sum]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
    filter_upwards [coeFn_sum_smul_modulateLp l.support l (Lp.fourierTransformₗᵢ ℝ ℂ v), h0]
      with ξ h1 h2
    simpa only [H, Pi.zero_apply] using h1.symm.trans h2
  have hvHat_zero : Lp.fourierTransformₗᵢ ℝ ℂ v = 0 := Lp.ext (by
    filter_upwards [hprod_ae, hH_ae_ne, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
      with ξ hprod hne h0
    rw [h0]
    exact (mul_eq_zero.mp hprod).resolve_left hne)
  exact hv ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (by simpa only [map_zero] using hvHat_zero))

/-- For any nonzero `v ∈ L²(ℝ, ℂ)` and `s ≠ 0`, the discrete lattice translates
`{T_{s k} v}_{k ∈ ℤ}` are `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_translateLp_scaled {v : Lp ℂ 2 (volume : Measure ℝ)} (hv : v ≠ 0)
    {s : ℝ} (hs : s ≠ 0) :
    LinearIndependent ℂ (fun k : ℤ ↦ translateLp (s * k) v) :=
  (linearIndependent_translateLp hv).comp (fun k : ℤ ↦ s * (k : ℝ))
    fun _ _ hk ↦ Int.cast_injective (mul_left_cancel₀ hs hk)

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Evenness witness: `gaussianWindowLp` is fixed by spatial reflection. -/
theorem reflectLp_gaussianWindowLp : reflectLp gaussianWindowLp = gaussianWindowLp := by
  apply Lp.ext
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_reflectLp gaussianWindowLp, coeFn_gaussianWindowLp,
    hqmp.ae_eq_comp coeFn_gaussianWindowLp] with x h1 h2 h3
  simp only [Function.comp_apply, reflectFun_apply] at h1 h3
  rw [h1, h3, h2, gaussianWindow_neg]

/-- Oddness witness: `hermiteWindowOneLp` is an eigenfunction of `reflectLp` with
eigenvalue `-1`. -/
theorem reflectLp_hermiteWindowOneLp : reflectLp hermiteWindowOneLp = -hermiteWindowOneLp := by
  apply Lp.ext
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_reflectLp hermiteWindowOneLp, Lp.coeFn_neg hermiteWindowOneLp,
    coeFn_hermiteWindowOneLp, hqmp.ae_eq_comp coeFn_hermiteWindowOneLp] with x h1 h2 h3 h4
  simp only [Function.comp_apply, reflectFun_apply, Pi.neg_apply] at h1 h2 h4
  rw [h1, h4, h2, h3, hermiteWindowOne_apply, hermiteWindowOne_apply,
    show -(Real.pi * ((-x : ℝ) : ℂ) ^ 2) = -(Real.pi * (x : ℂ) ^ 2) by push_cast; ring]
  push_cast
  ring

/-- Positive reality witness: `gaussianWindowLp` is almost everywhere real-valued. -/
theorem isRealValuedLp_gaussianWindowLp : IsRealValuedLp gaussianWindowLp := by
  rw [isRealValuedLp_iff_star_eq_self]
  apply Lp.ext
  filter_upwards [Lp.coeFn_star gaussianWindowLp, coeFn_gaussianWindowLp] with t h1 h2
  rw [h1, Pi.star_apply, h2, star_gaussianWindow]

/-- Negative reality witness: `I • gaussianWindowLp` is not real-valued. -/
theorem not_isRealValuedLp_I_smul_gaussianWindowLp :
    ¬ IsRealValuedLp (Complex.I • gaussianWindowLp) := by
  intro hreal
  rw [isRealValuedLp_iff_star_eq_self] at hreal
  have hstar_self : star gaussianWindowLp = gaussianWindowLp :=
    (isRealValuedLp_iff_star_eq_self _).mp isRealValuedLp_gaussianWindowLp
  rw [star_smul, Complex.star_def, Complex.conj_I, hstar_self] at hreal
  have hzero : (2 * Complex.I) • gaussianWindowLp = 0 := by
    calc (2 * Complex.I) • gaussianWindowLp
        = Complex.I • gaussianWindowLp - (-Complex.I) • gaussianWindowLp := by
          rw [← sub_smul, sub_neg_eq_add, two_mul]
      _ = 0 := by rw [← hreal, sub_self]
  rcases smul_eq_zero.mp hzero with hI | hg0
  · exact mul_ne_zero two_ne_zero Complex.I_ne_zero hI
  · exact gaussianWindowLp_ne_zero hg0

/-- Non-vacuity witness: the translates of `gaussianWindowLp` are `ℂ`-linearly independent. -/
theorem linearIndependent_translateLp_gaussianWindowLp :
    LinearIndependent ℂ (fun a : ℝ ↦ translateLp a gaussianWindowLp) :=
  linearIndependent_translateLp gaussianWindowLp_ne_zero

end Gabor

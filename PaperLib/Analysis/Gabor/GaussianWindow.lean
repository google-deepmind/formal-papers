module

public import PaperLib.Analysis.Gabor.Basic

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Gaussian Window, Dilation--Modulation--Convolution Calculus, and Wavelet Transforms

Positive-scale unitary dilation $D_s f(x) = s^{-1/2} f(x / s)$ on $\mathbb{R}$ and
$L^2(\mathbb{R})$, modulation--dilation--Fourier intertwining laws, $L^2$-convolution calculus
(integrability, Cauchy--Schwarz bound, commutativity, continuity, modulation/dilation identities,
and Fourier inversion on $L^2 \times (L^1 \cap L^2)$), the canonical $L^2$-normalized Gaussian
window $\phi(x) = 2^{1/4} e^{-\pi x^2}$ (pointwise and in $\mathcal{S}(\mathbb{R}, \mathbb{C})$),
the continuous wavelet transform $\mathcal{W}_\psi f(b, a)$, and global phase equivalence.

## Main declarations

- Positive-scale dilation and Fourier intertwining (`Gabor`): `dilateFun`, `dilateFun_eq_rpow`,
  `dilateFun_one`, `dilateFun_mul`, `dilateFun_inv_comp`, `dilateFun_comp_inv`, `dilateLp`,
  `coeFn_dilateLp`, `coeFn_dilateLp_toLp`, `dilateLp_one`, `dilateLp_mul`, `dilateLp_symm`,
  `continuous_translateLp`, `modulateFun_dilateFun`, `modulateLp_dilateLp`,
  `fourier_translateFun`, `fourier_modulateFun`, `fourier_dilateFun`,
  `fourierTransform_translateLp`, `fourierTransform_modulateLp`, `fourierTransform_dilateLp`.
- $L^2$-convolution calculus (`Gabor`): `integrable_mul_sub`, `norm_conv_le`, `conv_comm`,
  `conv_continuous`, `conv_modulateFun`, `conv_dilateFun`, `conv_eq_fourier_integral`.
- Canonical $L^2$-normalized Gaussian window (`Gabor`): `gaussianWindow`,
  `gaussianWindowSchwartz`, `coe_gaussianWindowSchwartz`, `gaussianWindow_neg`,
  `star_gaussianWindow`, `gaussianWindow_ne_zero`, `integrable_gaussianWindow`,
  `memLp_two_gaussianWindow`, `memWienerShiftSpace_gaussianWindow`, `fourier_gaussianWindow`,
  `fourierInv_gaussianWindow`, `eLpNorm_gaussianWindow_two`, `conv_gaussianWindow_eq_inner`.
- Continuous wavelet transform and global phase equivalence (`Gabor`): `waveletTransform`,
  `waveletTransform_eq_inner`, `waveletTransform_add`, `waveletTransform_smul`,
  `waveletTransform_smul_left`, `waveletTransform_add_left`, `norm_waveletTransform_phase_mul`,
  `waveletTransform_gaussianWindow_eq_conv`, `waveletTransform_eq_fourier_integral`,
  `PhaseEquiv`, `LpPhaseEquiv`, `equivalence_phaseEquiv`, `equivalence_lpPhaseEquiv`,
  `lpPhaseEquiv_iff_ae_phaseEquiv`, `phaseEquiv_of_const_mul_unit_norm`,
  `lpPhaseEquiv_of_const_smul_unit_norm`, `lpPhaseEquiv_translateLp_iff`,
  `lpPhaseEquiv_modulateLp_iff`, `lpPhaseEquiv_dilateLp_iff`,
  `lpPhaseEquiv_fourierTransform_iff`, and positive/negative non-vacuity witnesses.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Convolution SchwartzMap

namespace Gabor

private lemma star_exp_mod_neg (a ξ : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * ↑(-a : ℝ) * ξ)) =
      Complex.exp (2 * Real.pi * Complex.I * a * ξ) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-! ### Positive-scale dilation on `ℝ` and `L²(ℝ, ℂ)` -/

/-- Positive-scale pointwise dilation `(D_s f)(x) = (√s)⁻¹ * f (x / s)` on `ℝ → ℂ`. -/
def dilateFun (s : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x ↦ ((Real.sqrt s)⁻¹ : ℂ) * f (x / s)

theorem dilateFun_def (s : ℝ) (f : ℝ → ℂ) :
    dilateFun s f = fun x ↦ ((Real.sqrt s)⁻¹ : ℂ) * f (x / s) := by rfl

@[simp, grind =]
theorem dilateFun_apply (s : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dilateFun s f x = ((Real.sqrt s)⁻¹ : ℂ) * f (x / s) := by rfl

/-- For `s > 0`, `dilateFun s f x` equals `(s ^ (-(1 / 2 : ℝ)) : ℂ) * f (x / s)`. -/
theorem dilateFun_eq_rpow {s : ℝ} (hs : 0 < s) (f : ℝ → ℂ) (x : ℝ) :
    dilateFun s f x = ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (x / s) := by
  rw [dilateFun_apply, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]

/-- Dilation by `1` acts as the identity on functions `ℝ → ℂ`. -/
@[simp, grind =]
theorem dilateFun_one (f : ℝ → ℂ) : dilateFun 1 f = f := by
  funext x
  simp [dilateFun_apply]

/-- Multiplicative composition law `D_{s₁} (D_{s₂} f) = D_{s₁ * s₂} f` for `s₁, s₂ > 0`. -/
theorem dilateFun_mul {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (f : ℝ → ℂ) :
    dilateFun s₁ (dilateFun s₂ f) = dilateFun (s₁ * s₂) f := by
  funext x
  rw [dilateFun_eq_rpow hs₁, dilateFun_eq_rpow hs₂, dilateFun_eq_rpow (mul_pos hs₁ hs₂),
    div_div, ← mul_assoc, ← Complex.ofReal_mul, ← Real.mul_rpow hs₁.le hs₂.le]

/-- Left inverse law `D_{s⁻¹} (D_s f) = f` for `s > 0`. -/
theorem dilateFun_inv_comp {s : ℝ} (hs : 0 < s) (f : ℝ → ℂ) :
    dilateFun s⁻¹ (dilateFun s f) = f := by
  rw [dilateFun_mul (inv_pos.mpr hs) hs, inv_mul_cancel₀ hs.ne', dilateFun_one]

/-- Right inverse law `D_s (D_{s⁻¹} f) = f` for `s > 0`. -/
theorem dilateFun_comp_inv {s : ℝ} (hs : 0 < s) (f : ℝ → ℂ) :
    dilateFun s (dilateFun s⁻¹ f) = f := by
  rw [dilateFun_mul hs (inv_pos.mpr hs), mul_inv_cancel₀ hs.ne', dilateFun_one]

/-- Unitary positive-scale dilation `D_s : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` acting a.e. by
`f ↦ (√s)⁻¹ * f (· / s)`. -/
def dilateLp (s : ℝ) (hs : 0 < s) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.dilateLinearIsometryEquiv ℝ ℂ s⁻¹ (inv_ne_zero hs.ne')

theorem dilateLp_def (s : ℝ) (hs : 0 < s) :
    dilateLp s hs = Lp.dilateLinearIsometryEquiv ℝ ℂ s⁻¹ (inv_ne_zero hs.ne') := by rfl

/-- Almost-everywhere evaluation formula for `Gabor.dilateLp`. -/
theorem coeFn_dilateLp {s : ℝ} (hs : 0 < s) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(dilateLp s hs f) : ℝ → ℂ) =ᵐ[volume] dilateFun s f := by
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv s⁻¹ (inv_ne_zero hs.ne') f] with x hx
  simp only [dilateLp_def, dilateFun_apply, Complex.real_smul, smul_eq_mul] at hx ⊢
  rw [hx, Module.finrank_self, Nat.cast_one, abs_of_pos (inv_pos.mpr hs),
    ← Real.sqrt_eq_rpow, Real.sqrt_inv, Complex.ofReal_inv, inv_mul_eq_div s x]

/-- Almost-everywhere evaluation of `dilateLp s hs` on `hg.toLp g`. -/
theorem coeFn_dilateLp_toLp {s : ℝ} (hs : 0 < s) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(dilateLp s hs (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] dilateFun s g := by
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hs.ne')
  filter_upwards [coeFn_dilateLp hs (hg.toLp g), hqmp.ae_eq_comp hg.coeFn_toLp] with x hx hcomp
  simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div] at hcomp
  simp only [dilateFun_apply] at hx ⊢
  rw [hx, hcomp]

/-- Dilation by `1` is the identity on `L²(ℝ, ℂ)`. -/
@[simp, grind =]
theorem dilateLp_one (f : Lp ℂ 2 (volume : Measure ℝ)) : dilateLp 1 one_pos f = f := by
  rw [dilateLp_def]
  simpa only [inv_one, LinearIsometryEquiv.coe_refl, id_eq] using
    DFunLike.congr_fun (Lp.dilateLinearIsometryEquiv_one (E := ℝ) (H := ℂ)) f

/-- Multiplicative composition law `D_{s₁} (D_{s₂} f) = D_{s₁ * s₂} f` on `L²(ℝ, ℂ)`. -/
theorem dilateLp_mul {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilateLp s₁ hs₁ (dilateLp s₂ hs₂ f) = dilateLp (s₁ * s₂) (mul_pos hs₁ hs₂) f := by
  rw [dilateLp_def, dilateLp_def, dilateLp_def, ← LinearIsometryEquiv.trans_apply,
    Lp.dilateLinearIsometryEquiv_trans]
  congr 1
  simp only [mul_inv_rev, mul_comm]

/-- The inverse of `dilateLp s hs` is `dilateLp s⁻¹ (inv_pos.mpr hs)`. -/
@[simp, grind =]
theorem dilateLp_symm {s : ℝ} (hs : 0 < s) :
    (dilateLp s hs).symm = dilateLp s⁻¹ (inv_pos.mpr hs) := by
  rw [dilateLp_def, dilateLp_def, Lp.dilateLinearIsometryEquiv_symm]

/-- Strong continuity of translation `y ↦ translateLp y f` on `L²(ℝ, ℂ)`. -/
theorem continuous_translateLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous fun y : ℝ ↦ translateLp y f := by
  have heq : (fun y : ℝ ↦ translateLp y f) =
      fun y : ℝ ↦ Measure.translateLp (volume : Measure ℝ) 2 (-y) f := by
    funext y
    apply Lp.ext
    filter_upwards [coeFn_translateLp y f,
      Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (-y) f] with x hx hy
    rw [hx, hy]
    simp only [Function.comp_apply, translateFun_apply, sub_eq_add_neg]
  rw [heq]
  exact (Measure.continuous_translateLp ENNReal.ofNat_ne_top f).comp continuous_neg

/-! ### Commutation relations and Fourier intertwining -/

/-- Pointwise modulation--dilation commutation:
`M_ω (D_s f) x = D_s (M_{s * ω} f) x` for `s > 0`. -/
theorem modulateFun_dilateFun {s : ℝ} (hs : 0 < s) (ω : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    modulateFun ω (dilateFun s f) x = dilateFun s (modulateFun (s * ω) f) x := by
  simp only [modulateFun_apply, dilateFun_apply]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((s * ω : ℝ) : ℂ) * ((x / s : ℝ) : ℂ) =
    2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x : ℂ) by push_cast; field_simp [hs']]
  ring

/-- `L²` modulation--dilation commutation:
`M_ω (D_s f) = D_s (M_{s * ω} f)` for `s > 0`. -/
theorem modulateLp_dilateLp {s : ℝ} (hs : 0 < s) (ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modulateLp ω (dilateLp s hs f) = dilateLp s hs (modulateLp (s * ω) f) := by
  have h := dilateLinearIsometryEquiv_timeFreqShiftLp (inv_ne_zero hs.ne') 0 (s * ω) f
  simp only [zero_div, timeFreqShiftLp_apply, translateLp_zero] at h
  rw [dilateLp_def, h, inv_mul_cancel_left₀ hs.ne']

/-- Pointwise Fourier transform of a translated function:
`𝓕 (T_y f) ξ = exp (-2π i y ξ) * 𝓕 f ξ`. -/
theorem fourier_translateFun (y : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (translateFun y f) ξ =
      Complex.exp (-2 * Real.pi * Complex.I * y * ξ) * 𝓕 f ξ := by
  simp only [Real.fourier_eq', translateFun_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [← integral_add_right_eq_self _ y, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Pointwise Fourier transform of a modulated function:
`𝓕 (M_ω f) ξ = 𝓕 f (ξ - ω)`. -/
theorem fourier_modulateFun (ω : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (modulateFun ω f) ξ = 𝓕 f (ξ - ω) := by
  simp only [Real.fourier_eq', modulateFun_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Pointwise Fourier transform of a positive-scale dilated function:
`𝓕 (D_s f) ξ = (√s : ℂ) * 𝓕 f (s * ξ)` for `s > 0`. -/
theorem fourier_dilateFun {s : ℝ} (hs : 0 < s) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (dilateFun s f) ξ = (Real.sqrt s : ℂ) * 𝓕 f (s * ξ) := by
  have hcomp : dilateFun s f = fun x ↦ ((Real.sqrt s)⁻¹ : ℂ) • f (s⁻¹ • x) := by
    funext x
    simp [dilateFun_apply, smul_eq_mul, inv_mul_eq_div]
  rw [hcomp, show 𝓕 (fun x ↦ ((Real.sqrt s)⁻¹ : ℂ) • f (s⁻¹ • x)) ξ =
      ((Real.sqrt s)⁻¹ : ℂ) • 𝓕 (fun x ↦ f (s⁻¹ • x)) ξ from by
        simp only [Real.fourier_eq, smul_comm (𝐞 _), integral_smul],
    TauCeti.fourier_comp_smul f s⁻¹ ξ]
  simp only [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hs), inv_inv,
    smul_eq_mul, Complex.real_smul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_eq_div, Real.div_sqrt]

/-- `L²` Fourier intertwining with translation:
`𝓕 (T_y f) = M_{-y} (𝓕 f)`. -/
theorem fourierTransform_translateLp (y : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (translateLp y f) =
      modulateLp (-y) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  have h := fourierTransform_timeFreqShiftLp y 0 f
  simpa only [timeFreqShiftLp_apply, modulateLp_zero, translateLp_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] using h

/-- `L²` Fourier intertwining with modulation:
`𝓕 (M_ω f) = T_ω (𝓕 f)`. -/
theorem fourierTransform_modulateLp (ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (modulateLp ω f) =
      translateLp ω (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  have h := fourierTransform_timeFreqShiftLp 0 ω f
  simpa only [timeFreqShiftLp_apply, translateLp_zero, neg_zero, modulateLp_zero,
    Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] using h

/-- `L²` Fourier intertwining with positive-scale dilation:
`𝓕 (D_s f) = D_{s⁻¹} (𝓕 f)` for `s > 0`. -/
theorem fourierTransform_dilateLp {s : ℝ} (hs : 0 < s) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (dilateLp s hs f) =
      dilateLp s⁻¹ (inv_pos.mpr hs) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      Lp.fourierTransformₗᵢ ℝ ℂ (dilateLp s hs g) =
        dilateLp s⁻¹ (inv_pos.mpr hs) (Lp.fourierTransformₗᵢ ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have hdil1 : Integrable (dilateFun s φ) volume := by
    have hcomp : Integrable (fun x : ℝ ↦ (φ : ℝ → ℂ) (s⁻¹ * x)) volume :=
      hφ1.comp_mul_left' (inv_ne_zero hs.ne')
    simpa only [dilateFun_def, inv_mul_eq_div] using hcomp.const_mul ((Real.sqrt s)⁻¹ : ℂ)
  have hdil2 : MemLp (dilateFun s φ) 2 volume :=
    (Lp.memLp (dilateLp s hs (hφ2.toLp φ))).ae_eq (coeFn_dilateLp_toLp hs hφ2)
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp φ from φ.toLp_of_ne_zero two_ne_zero,
    Lp.ext ((coeFn_dilateLp_toLp hs hφ2).trans hdil2.coeFn_toLp.symm),
    show Lp.fourierTransformₗᵢ ℝ ℂ (hφ2.toLp φ) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ)) from
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)]
  filter_upwards [hdil1.coeFn_fourier_toLp hdil2,
    coeFn_dilateLp_toLp (inv_pos.mpr hs) (hφ1.memLp_fourier_two hφ2)] with ξ h1 h2
  change ⇑(𝓕 (hdil2.toLp (dilateFun s φ)) : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  rw [h1, h2, fourier_dilateFun hs, dilateFun_apply, Real.sqrt_inv, Complex.ofReal_inv, inv_inv,
    div_inv_eq_mul, mul_comm ξ s]

/-! ### Convolution calculus on `L²(ℝ, ℂ)` -/

private lemma memLp_two_star_comp_neg {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun u : ℝ ↦ star (g (-u))) 2 volume := by
  have hneg : MemLp (fun u : ℝ ↦ g (-u)) 2 volume :=
    hg.comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact hneg.norm.mono' (continuous_star.comp_aestronglyMeasurable hneg.aestronglyMeasurable)
    (.of_forall fun u ↦ by simp)

private lemma eLpNorm_star_comp_neg {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    eLpNorm (fun u : ℝ ↦ star (g (-u))) 2 volume = eLpNorm g 2 volume := by
  have hneg : MemLp (fun u : ℝ ↦ g (-u)) 2 volume :=
    hg.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h1 : eLpNorm (fun u : ℝ ↦ star (g (-u))) 2 volume =
      eLpNorm (fun u : ℝ ↦ g (-u)) 2 volume :=
    eLpNorm_congr_norm_ae (memLp_two_star_comp_neg hg).aestronglyMeasurable
      hneg.aestronglyMeasurable (.of_forall fun u ↦ by simp)
  rw [h1]
  exact eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
    (Measure.measurePreserving_neg volume)

private lemma conv_eq_inner_translateLp {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x =
      ⟪translateLp x ((memLp_two_star_comp_neg hg).toLp (fun u ↦ star (g (-u)))),
        hf.toLp f⟫_ℂ := by
  rw [MeasureTheory.convolution_mul, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_translateLp_toLp x (memLp_two_star_comp_neg hg), hf.coeFn_toLp]
    with t ht hf'
  rw [ht, hf', RCLike.inner_apply, translateFun_apply]
  simp only [neg_sub, starRingEnd_apply, star_star]

/-- For `f, g ∈ L²(ℝ, ℂ)` and every `x : ℝ`, the convolution integrand `t ↦ f t * g (x - t)` is
integrable. -/
theorem integrable_mul_sub {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x : ℝ) : Integrable (fun t : ℝ ↦ f t * g (x - t)) volume := by
  have hg' : MemLp (fun t : ℝ ↦ g (x - t)) 2 volume :=
    hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact hf.integrable_mul hg'

/-- Pointwise Cauchy--Schwarz bound for `L² × L²` convolution:
`‖(f ⋆ g) x‖ ≤ ‖f‖₂ * ‖g‖₂`. -/
theorem norm_conv_le {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : ℝ) :
    ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x‖ ≤
      (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  rw [conv_eq_inner_translateLp hf hg x]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_star_comp_neg hg, mul_comm]

/-- Commutativity of scalar convolution on `ℝ`: `(f ⋆ g) x = (g ⋆ f) x`. -/
theorem conv_comm (f g : ℝ → ℂ) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x =
      (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x := by
  have hflip : (ContinuousLinearMap.mul ℂ ℂ).flip = ContinuousLinearMap.mul ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact mul_comm v u
  exact congrFun (MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℂ ℂ) hflip).symm x

/-- Convolution of two `L²(ℝ, ℂ)` functions is continuous on `ℝ`. -/
theorem conv_continuous {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Continuous (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) := by
  have heq : (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) =
      fun x ↦ ⟪translateLp x ((memLp_two_star_comp_neg hg).toLp (fun u ↦ star (g (-u)))),
        hf.toLp f⟫_ℂ :=
    funext (conv_eq_inner_translateLp hf hg)
  rw [heq]
  exact (continuous_translateLp _).inner continuous_const

/-- Modulation--convolution identity:
`(f ⋆ M_ω g) x = M_ω ((M_{-ω} f) ⋆ g) x`. -/
theorem conv_modulateFun (f g : ℝ → ℂ) (ω x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] modulateFun ω g) x =
      modulateFun ω ((modulateFun (-ω) f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x := by
  simp only [MeasureTheory.convolution_mul, modulateFun_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [show f t * (Complex.exp (2 * Real.pi * Complex.I * ω * ↑(x - t)) * g (x - t)) =
      Complex.exp (2 * Real.pi * Complex.I * ω * ↑(x - t)) * (f t * g (x - t)) by ring,
    show Complex.exp (2 * Real.pi * Complex.I * ω * x) *
        (Complex.exp (2 * Real.pi * Complex.I * ↑(-ω : ℝ) * t) * f t * g (x - t)) =
      (Complex.exp (2 * Real.pi * Complex.I * ω * x) *
        Complex.exp (2 * Real.pi * Complex.I * ↑(-ω : ℝ) * t)) * (f t * g (x - t)) by ring,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Dilation--convolution identity for `s > 0`:
`(f ⋆ D_s g) x = ((D_{s⁻¹} f) ⋆ g) (x / s)`. -/
theorem conv_dilateFun (f g : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dilateFun s g) x =
      ((dilateFun s⁻¹ f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) (x / s) := by
  simp only [MeasureTheory.convolution_mul, dilateFun_apply]
  have hcov := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ f t * (((Real.sqrt s)⁻¹ : ℂ) * g ((x - t) / s))) s
  rw [abs_of_pos (inv_pos.mpr hs), Complex.real_smul, Complex.ofReal_inv] at hcov
  have h1 : ∫ t : ℝ, f t * (((Real.sqrt s)⁻¹ : ℂ) * g ((x - t) / s)) =
      (s : ℂ) * ∫ u : ℝ, f (s * u) * (((Real.sqrt s)⁻¹ : ℂ) * g ((x - s * u) / s)) := by
    have hmul := congrArg (fun z : ℂ ↦ (s : ℂ) * z) hcov
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul] at hmul
    exact hmul.symm
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [div_inv_eq_mul, mul_comm u s, show (x - s * u) / s = x / s - u by field_simp [hs.ne']]
  rw [Real.sqrt_inv, Complex.ofReal_inv, inv_inv,
    show (s : ℂ) * (f (s * u) * (((Real.sqrt s)⁻¹ : ℂ) * g (x / s - u))) =
      ((s : ℂ) * ((Real.sqrt s)⁻¹ : ℂ)) * f (s * u) * g (x / s - u) by ring]
  congr 2
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← div_eq_mul_inv, Real.div_sqrt]

private lemma fourier_star_comp_neg (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ star (g (-u))) ξ = star (𝓕 g ξ) := by
  simp only [Real.fourier_eq', smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hneg := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (ξ * u)) * Complex.I) * star (g (-u))) (-1 : ℝ)
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_neg] at hneg
  rw [← hneg, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  simp only [map_mul, ← Complex.exp_conj]
  congr 2
  simp only [Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Convolution--Fourier inversion identity on `L²(ℝ) × (L¹(ℝ) ∩ L²(ℝ))`:
`(f ⋆ g) x = ∫ ξ, (𝓕 f ξ) * (𝓕 g ξ) * exp (2π i x ξ)`. -/
theorem conv_eq_fourier_integral {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x =
      ∫ ξ : ℝ, (Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f) ξ) * (𝓕 g ξ) *
        Complex.exp (2 * Real.pi * Complex.I * x * ξ) := by
  let k : ℝ → ℂ := fun u ↦ star (g (-u))
  have hk₁ : Integrable k volume :=
    hg₁.comp_neg.norm.mono'
      (continuous_star.comp_aestronglyMeasurable hg₁.comp_neg.aestronglyMeasurable)
      (.of_forall fun u ↦ by simp [k])
  have hk₂ : MemLp k 2 volume := memLp_two_star_comp_neg hg₂
  rw [conv_eq_inner_translateLp hf hg₂ x,
    ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map,
    fourierTransform_translateLp x (hk₂.toLp k), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modulateLp (-x) (Lp.fourierTransformₗᵢ ℝ ℂ (hk₂.toLp k)),
    hk₁.coeFn_fourier_toLp hk₂] with ξ hmod hft
  rw [hmod, modulateFun_apply, RCLike.inner_apply, starRingEnd_apply]
  change (Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f) ξ) *
      star (Complex.exp (2 * Real.pi * Complex.I * ↑(-x : ℝ) * ξ) *
        (⇑(𝓕 (hk₂.toLp k) : Lp ℂ 2 (volume : Measure ℝ)) ξ)) = _
  rw [hft, fourier_star_comp_neg g ξ, star_mul', star_star, star_exp_mod_neg x ξ]
  ring

/-! ### Canonical `L²`-normalized Gaussian window -/

/-- Canonical `L²`-normalized Gaussian window `φ(x) = 2^{1/4} * exp (-π x²)`. -/
def gaussianWindow (x : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi * x ^ 2 : ℝ))

theorem gaussianWindow_def (x : ℝ) :
    gaussianWindow x =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi * x ^ 2 : ℝ)) := by rfl

@[simp, grind =]
theorem gaussianWindow_apply (x : ℝ) :
    gaussianWindow x =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi * x ^ 2 : ℝ)) := by rfl

/-- The canonical Gaussian window packaged as a Schwartz function `𝓢(ℝ, ℂ)`. -/
def gaussianWindowSchwartz : 𝓢(ℝ, ℂ) :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) •
    SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

/-- Coercion of `gaussianWindowSchwartz` to `ℝ → ℂ` is `gaussianWindow`. -/
@[simp]
theorem coe_gaussianWindowSchwartz : (⇑gaussianWindowSchwartz : ℝ → ℂ) = gaussianWindow := by
  funext x
  simp only [gaussianWindowSchwartz, smul_apply, SchwartzMap.gaussian_apply,
    smul_eq_mul, gaussianWindow_apply, Real.norm_eq_abs]
  congr 2
  rw [← Complex.ofReal_pow, sq_abs]
  push_cast
  ring

/-- The Gaussian window is even: `gaussianWindow (-x) = gaussianWindow x`. -/
theorem gaussianWindow_neg (x : ℝ) : gaussianWindow (-x) = gaussianWindow x := by
  simp [gaussianWindow_apply]

/-- The Gaussian window is real-valued: `star (gaussianWindow x) = gaussianWindow x`. -/
theorem star_gaussianWindow (x : ℝ) : star (gaussianWindow x) = gaussianWindow x := by
  rw [gaussianWindow_apply, star_mul', ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]

/-- The Gaussian window is everywhere nonzero. -/
theorem gaussianWindow_ne_zero (x : ℝ) : gaussianWindow x ≠ 0 := by
  rw [gaussianWindow_apply]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'

/-- The Gaussian window is continuous on `ℝ`. -/
theorem continuous_gaussianWindow : Continuous gaussianWindow := by
  rw [← coe_gaussianWindowSchwartz]
  exact gaussianWindowSchwartz.continuous

/-- The Gaussian window is Lebesgue integrable on `ℝ`. -/
theorem integrable_gaussianWindow : Integrable gaussianWindow volume := by
  rw [← coe_gaussianWindowSchwartz]
  exact gaussianWindowSchwartz.integrable

/-- The Gaussian window belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_gaussianWindow : MemLp gaussianWindow 2 volume := by
  rw [← coe_gaussianWindowSchwartz]
  exact gaussianWindowSchwartz.memLp 2 two_ne_zero volume

/-- The Gaussian window belongs to the Wiener shift space `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_gaussianWindow : MemWienerShiftSpace gaussianWindow := by
  refine memWienerShiftSpace_of_exp_decay continuous_gaussianWindow.aestronglyMeasurable
    Real.pi_pos (C := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp Real.pi) (by positivity) fun x ↦ ?_
  rw [gaussianWindow_apply, norm_mul, Complex.norm_real, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg zero_le_two _)
  have h1 : |x| ≤ x ^ 2 + 1 := by
    have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs x]
  nlinarith [Real.pi_pos]

/-- The Gaussian window is a fixed point of the Fourier transform:
`𝓕 gaussianWindow ξ = gaussianWindow ξ`. -/
theorem fourier_gaussianWindow (ξ : ℝ) : 𝓕 gaussianWindow ξ = gaussianWindow ξ := by
  have hfun : gaussianWindow = fun x : ℝ ↦
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • Complex.exp (-(Real.pi : ℂ) * 1 * (x : ℂ) ^ 2) := by
    funext x
    simp only [gaussianWindow_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hfun, show 𝓕 (fun x : ℝ ↦ (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) •
      Complex.exp (-(Real.pi : ℂ) * 1 * (x : ℂ) ^ 2)) ξ =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • 𝓕 (fun x : ℝ ↦
        Complex.exp (-(Real.pi : ℂ) * 1 * (x : ℂ) ^ 2)) ξ from by
        simp only [Real.fourier_eq, smul_comm (𝐞 _), integral_smul]]
  have hfg := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) ξ
  rw [hfg]
  simp only [Complex.one_cpow, div_one, one_mul, smul_eq_mul]
  congr 2
  ring

/-- The Gaussian window is a fixed point of the inverse Fourier transform:
`𝓕⁻ gaussianWindow ξ = gaussianWindow ξ`. -/
theorem fourierInv_gaussianWindow (ξ : ℝ) : 𝓕⁻ gaussianWindow ξ = gaussianWindow ξ := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_gaussianWindow, gaussianWindow_neg]

/-- The Gaussian window is `L²`-normalized: `eLpNorm gaussianWindow 2 volume = 1`. -/
theorem eLpNorm_gaussianWindow_two : eLpNorm gaussianWindow 2 volume = 1 := by
  have hmeas : AEStronglyMeasurable gaussianWindow (volume : Measure ℝ) :=
    continuous_gaussianWindow.aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas, eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  have hnorm_sq : ∀ x : ℝ, ‖gaussianWindow x‖ ^ 2 =
      Real.sqrt 2 * Real.exp (-(2 * Real.pi) * x ^ 2) := fun x ↦ by
    rw [gaussianWindow_apply, norm_mul, Complex.norm_real, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hint_eq : ∫⁻ x : ℝ, ‖gaussianWindow x‖ₑ ^ (2 : ℝ) ∂volume = 1 := by
    have hpt : (fun x : ℝ ↦ ‖gaussianWindow x‖ₑ ^ (2 : ℝ)) =
        fun x : ℝ ↦ ENNReal.ofReal (‖gaussianWindow x‖ ^ 2) := by
      funext x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_ofNat]
    rw [hpt, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · simp_rw [hnorm_sq, integral_const_mul, integral_gaussian (2 * Real.pi)]
      rw [show Real.pi / (2 * Real.pi) = 2⁻¹ by field_simp [Real.pi_ne_zero],
        Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', ENNReal.ofReal_one]
    · simp_rw [hnorm_sq]
      exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    · exact .of_forall fun x ↦ sq_nonneg _
  rw [hint_eq, ENNReal.one_rpow]

/-- Convolution with a positive-scale dilated Gaussian window equals the wavelet inner integral:
`(f ⋆ D_s φ) b = ∫ x, f x * star (T_b D_s φ x)` for `s > 0`. -/
theorem conv_gaussianWindow_eq_inner (f : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (b : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dilateFun s gaussianWindow) b =
      ∫ x : ℝ, f x * star (translateFun b (dilateFun s gaussianWindow) x) := by
  rw [MeasureTheory.convolution_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [translateFun_apply, dilateFun_apply, star_mul', star_gaussianWindow,
    ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [show (b - x) / s = -((x - b) / s) by field_simp [hs.ne']; ring, gaussianWindow_neg]

/-! ### Continuous wavelet transform and global phase equivalence -/

/-- Continuous wavelet transform `W_ψ f (b, a) = ∫ x, f x * star (T_b D_a ψ x)`. -/
def waveletTransform (ψ f : ℝ → ℂ) (b a : ℝ) : ℂ :=
  ∫ x : ℝ, f x * star (translateFun b (dilateFun a ψ) x)

theorem waveletTransform_def (ψ f : ℝ → ℂ) (b a : ℝ) :
    waveletTransform ψ f b a = ∫ x : ℝ, f x * star (translateFun b (dilateFun a ψ) x) := by rfl

@[simp, grind =]
theorem waveletTransform_apply (ψ f : ℝ → ℂ) (b a : ℝ) :
    waveletTransform ψ f b a = ∫ x : ℝ, f x * star (translateFun b (dilateFun a ψ) x) := by rfl

/-- Hilbert-space inner-product representation of the continuous wavelet transform for
`ψ, f ∈ L²(ℝ, ℂ)` and `a > 0`:
`W_ψ f (b, a) = ⟪T_b D_a ψ, f⟫_ℂ`. -/
theorem waveletTransform_eq_inner {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2 volume) (hf : MemLp f 2 volume)
    (b : ℝ) {a : ℝ} (ha : 0 < a) :
    waveletTransform ψ f b a = ⟪translateLp b (dilateLp a ha (hψ.toLp ψ)), hf.toLp f⟫_ℂ := by
  rw [waveletTransform_def, L2.inner_def]
  refine integral_congr_ae ?_
  have htr : (⇑(translateLp b (dilateLp a ha (hψ.toLp ψ))) : ℝ → ℂ) =ᵐ[volume]
      translateFun b (dilateFun a ψ) := by
    filter_upwards [coeFn_translateLp b (dilateLp a ha (hψ.toLp ψ)),
      (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp
        (coeFn_dilateLp_toLp ha hψ)] with x hx hcomp
    rw [hx, translateFun_apply, translateFun_apply]
    exact hcomp
  filter_upwards [htr, hf.coeFn_toLp] with x hx hf'
  rw [hx, hf', RCLike.inner_apply, starRingEnd_apply]

/-- Additivity of the continuous wavelet transform in the signal `f`. -/
theorem waveletTransform_add {ψ f₁ f₂ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) (hf₁ : MemLp f₁ 2 volume)
    (hf₂ : MemLp f₂ 2 volume) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    waveletTransform ψ (fun x ↦ f₁ x + f₂ x) b a =
      waveletTransform ψ f₁ b a + waveletTransform ψ f₂ b a := by
  have h12 : MemLp (fun x ↦ f₁ x + f₂ x) 2 volume := hf₁.add hf₂
  rw [waveletTransform_eq_inner hψ h12 b ha, waveletTransform_eq_inner hψ hf₁ b ha,
    waveletTransform_eq_inner hψ hf₂ b ha,
    show h12.toLp (fun x ↦ f₁ x + f₂ x) = hf₁.toLp f₁ + hf₂.toLp f₂ from
      Lp.ext (h12.coeFn_toLp.trans
        ((Lp.coeFn_add (hf₁.toLp f₁) (hf₂.toLp f₂)).trans
          (hf₁.coeFn_toLp.add hf₂.coeFn_toLp)).symm),
    inner_add_right]

/-- Homogeneity of the continuous wavelet transform in the signal `f`. -/
theorem waveletTransform_smul (ψ f : ℝ → ℂ) (c : ℂ) (b a : ℝ) :
    waveletTransform ψ (fun x ↦ c * f x) b a = c * waveletTransform ψ f b a := by
  simp only [waveletTransform_apply, mul_assoc, integral_const_mul]

/-- Conjugate-homogeneity of the continuous wavelet transform in the analyzing wavelet `ψ`. -/
theorem waveletTransform_smul_left (ψ f : ℝ → ℂ) (c : ℂ) (b a : ℝ) :
    waveletTransform (fun x ↦ c * ψ x) f b a = star c * waveletTransform ψ f b a := by
  simp only [waveletTransform_apply, translateFun_apply, dilateFun_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [star_mul']
  ring

/-- Additivity of the continuous wavelet transform in the analyzing wavelet `ψ`. -/
theorem waveletTransform_add_left {ψ₁ ψ₂ f : ℝ → ℂ} (hψ₁ : MemLp ψ₁ 2 volume)
    (hψ₂ : MemLp ψ₂ 2 volume) (hf : MemLp f 2 volume) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    waveletTransform (fun x ↦ ψ₁ x + ψ₂ x) f b a =
      waveletTransform ψ₁ f b a + waveletTransform ψ₂ f b a := by
  have h12 : MemLp (fun x ↦ ψ₁ x + ψ₂ x) 2 volume := hψ₁.add hψ₂
  rw [waveletTransform_eq_inner h12 hf b ha, waveletTransform_eq_inner hψ₁ hf b ha,
    waveletTransform_eq_inner hψ₂ hf b ha,
    show h12.toLp (fun x ↦ ψ₁ x + ψ₂ x) = hψ₁.toLp ψ₁ + hψ₂.toLp ψ₂ from
      Lp.ext (h12.coeFn_toLp.trans
        ((Lp.coeFn_add (hψ₁.toLp ψ₁) (hψ₂.toLp ψ₂)).trans
          (hψ₁.coeFn_toLp.add hψ₂.coeFn_toLp)).symm),
    map_add, map_add, inner_add_left]

/-- Multiplying a signal by a global unit-modulus phase leaves the wavelet transform modulus
unchanged. -/
theorem norm_waveletTransform_phase_mul (ψ f : ℝ → ℂ) (θ b a : ℝ) :
    ‖waveletTransform ψ (fun x ↦ Complex.exp (Complex.I * θ) * f x) b a‖ =
      ‖waveletTransform ψ f b a‖ := by
  rw [waveletTransform_smul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The continuous wavelet transform with the canonical Gaussian window equals convolution with the
dilated Gaussian window: `W_φ f (b, s) = (f ⋆ D_s φ) b` for `s > 0`. -/
theorem waveletTransform_gaussianWindow_eq_conv (f : ℝ → ℂ) (b : ℝ) {s : ℝ} (hs : 0 < s) :
    waveletTransform gaussianWindow f b s =
      (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dilateFun s gaussianWindow) b :=
  (conv_gaussianWindow_eq_inner f hs b).symm

/-- Plancherel formula for the continuous wavelet transform when `f ∈ L²(ℝ)` and
`ψ ∈ L¹(ℝ) ∩ L²(ℝ)`, `a > 0`:
`W_ψ f (b, a) = √a * ∫ ξ, (𝓕 f ξ) * star (𝓕 ψ (a * ξ)) * exp (2π i b ξ)`. -/
theorem waveletTransform_eq_fourier_integral {ψ f : ℝ → ℂ} (hψ₁ : Integrable ψ volume)
    (hψ₂ : MemLp ψ 2 volume) (hf : MemLp f 2 volume) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    waveletTransform ψ f b a =
      (Real.sqrt a : ℂ) * ∫ ξ : ℝ, (Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f) ξ) *
        star (𝓕 ψ (a * ξ)) * Complex.exp (2 * Real.pi * Complex.I * b * ξ) := by
  rw [waveletTransform_eq_inner hψ₂ hf b ha,
    ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map,
    fourierTransform_translateLp b (dilateLp a ha (hψ₂.toLp ψ)),
    fourierTransform_dilateLp ha (hψ₂.toLp ψ), L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hft_dil :
      (⇑(dilateLp a⁻¹ (inv_pos.mpr ha) (Lp.fourierTransformₗᵢ ℝ ℂ (hψ₂.toLp ψ))) : ℝ → ℂ)
        =ᵐ[volume] dilateFun a⁻¹ (𝓕 ψ) := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
    filter_upwards [coeFn_dilateLp (inv_pos.mpr ha) (Lp.fourierTransformₗᵢ ℝ ℂ (hψ₂.toLp ψ)),
      hqmp.ae_eq_comp (hψ₁.coeFn_fourier_toLp hψ₂)] with ξ h1 h2
    simp only [Function.comp_apply, smul_eq_mul] at h2
    simp only [dilateFun_apply, div_inv_eq_mul, mul_comm ξ a] at h1 ⊢
    rw [h1]
    exact congrArg _ h2
  filter_upwards [coeFn_modulateLp (-b)
      (dilateLp a⁻¹ (inv_pos.mpr ha) (Lp.fourierTransformₗᵢ ℝ ℂ (hψ₂.toLp ψ))),
    hft_dil] with ξ hmod hdil
  rw [hmod, modulateFun_apply, hdil, dilateFun_apply, Real.sqrt_inv, Complex.ofReal_inv, inv_inv,
    div_inv_eq_mul, mul_comm ξ a, RCLike.inner_apply, starRingEnd_apply]
  have hsq : star ((Real.sqrt a : ℂ)) = (Real.sqrt a : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul', star_exp_mod_neg b ξ, hsq]
  ring

/-! ### Global phase equivalence -/

/-- Pointwise global phase equivalence `f ~ g`: there exists `θ : ℝ` such that
`f x = exp (I * θ) * g x` for all `x`. -/
def PhaseEquiv {α : Type*} (f g : α → ℂ) : Prop :=
  ∃ θ : ℝ, ∀ x, f x = Complex.exp (Complex.I * θ) * g x

theorem phaseEquiv_def {α : Type*} (f g : α → ℂ) :
    PhaseEquiv f g = ∃ θ : ℝ, ∀ x, f x = Complex.exp (Complex.I * θ) * g x := by rfl

@[simp, grind =]
theorem phaseEquiv_iff {α : Type*} {f g : α → ℂ} :
    PhaseEquiv f g ↔ ∃ θ : ℝ, ∀ x, f x = Complex.exp (Complex.I * θ) * g x := by rfl

/-- Reflexivity of `PhaseEquiv`. -/
theorem phaseEquiv_refl {α : Type*} (f : α → ℂ) : PhaseEquiv f f :=
  ⟨0, fun x ↦ by simp⟩

/-- Symmetry of `PhaseEquiv`. -/
theorem PhaseEquiv.symm {α : Type*} {f g : α → ℂ} (h : PhaseEquiv f g) : PhaseEquiv g f := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨-θ, fun x ↦ ?_⟩
  rw [hθ x, ← mul_assoc, ← Complex.exp_add]
  have h0 : Complex.I * ↑(-θ : ℝ) + Complex.I * ↑θ = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Transitivity of `PhaseEquiv`. -/
theorem PhaseEquiv.trans {α : Type*} {f g h : α → ℂ} (h₁ : PhaseEquiv f g)
    (h₂ : PhaseEquiv g h) : PhaseEquiv f h := by
  obtain ⟨θ₁, hθ₁⟩ := h₁
  obtain ⟨θ₂, hθ₂⟩ := h₂
  refine ⟨θ₁ + θ₂, fun x ↦ ?_⟩
  rw [hθ₁ x, hθ₂ x, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `PhaseEquiv` is an equivalence relation on `α → ℂ`. -/
theorem equivalence_phaseEquiv (α : Type*) : Equivalence (@PhaseEquiv α) :=
  ⟨phaseEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Any unit-modulus complex scalar multiple induces global phase equivalence. -/
theorem phaseEquiv_of_const_mul_unit_norm {α : Type*} {f g : α → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (h : ∀ x, f x = c * g x) : PhaseEquiv f g := by
  refine ⟨Complex.arg c, fun x ↦ ?_⟩
  have hexp : Complex.exp (Complex.I * (Complex.arg c : ℂ)) = c := by
    have harg := Complex.norm_mul_exp_arg_mul_I c
    rw [hc, Complex.ofReal_one, one_mul, mul_comm] at harg
    exact harg
  rw [hexp, h x]

/-- Global phase equivalence on `Lp ℂ p μ`: there exists `θ : ℝ` such that
`f = exp (I * θ) • g`. -/
def LpPhaseEquiv {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f g : Lp ℂ p μ) : Prop :=
  ∃ θ : ℝ, f = Complex.exp (Complex.I * θ) • g

theorem lpPhaseEquiv_def {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f g : Lp ℂ p μ) :
    LpPhaseEquiv f g = ∃ θ : ℝ, f = Complex.exp (Complex.I * θ) • g := by rfl

@[simp, grind =]
theorem lpPhaseEquiv_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f g : Lp ℂ p μ} :
    LpPhaseEquiv f g ↔ ∃ θ : ℝ, f = Complex.exp (Complex.I * θ) • g := by rfl

/-- Reflexivity of `LpPhaseEquiv`. -/
theorem lpPhaseEquiv_refl {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (f : Lp ℂ p μ) : LpPhaseEquiv f f :=
  ⟨0, by simp⟩

/-- Symmetry of `LpPhaseEquiv`. -/
theorem LpPhaseEquiv.symm {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f g : Lp ℂ p μ} (h : LpPhaseEquiv f g) : LpPhaseEquiv g f := by
  obtain ⟨θ, rfl⟩ := h
  refine ⟨-θ, ?_⟩
  rw [smul_smul, ← Complex.exp_add,
    show Complex.I * ↑(-θ : ℝ) + Complex.I * ↑θ = 0 by push_cast; ring,
    Complex.exp_zero, one_smul]

/-- Transitivity of `LpPhaseEquiv`. -/
theorem LpPhaseEquiv.trans {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f g h : Lp ℂ p μ} (h₁ : LpPhaseEquiv f g) (h₂ : LpPhaseEquiv g h) : LpPhaseEquiv f h := by
  obtain ⟨θ₁, rfl⟩ := h₁
  obtain ⟨θ₂, rfl⟩ := h₂
  refine ⟨θ₁ + θ₂, ?_⟩
  rw [smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `LpPhaseEquiv` is an equivalence relation on `Lp ℂ p μ`. -/
theorem equivalence_lpPhaseEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞) :
    Equivalence (@LpPhaseEquiv α _ μ p) :=
  ⟨lpPhaseEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Characterization of `LpPhaseEquiv` via almost-everywhere phase equality. -/
theorem lpPhaseEquiv_iff_ae_phaseEquiv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (f g : Lp ℂ p μ) :
    LpPhaseEquiv f g ↔ ∃ θ : ℝ, (⇑f : α → ℂ) =ᵐ[μ] fun x ↦ Complex.exp (Complex.I * θ) * g x := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ, Lp.coeFn_smul (Complex.exp (Complex.I * θ)) g⟩
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, Lp.ext (hθ.trans (Lp.coeFn_smul (Complex.exp (Complex.I * θ)) g).symm)⟩

/-- Any unit-modulus complex scalar multiple in `Lp ℂ p μ` induces `LpPhaseEquiv`. -/
theorem lpPhaseEquiv_of_const_smul_unit_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {f g : Lp ℂ p μ} {c : ℂ} (hc : ‖c‖ = 1) (h : f = c • g) : LpPhaseEquiv f g := by
  refine ⟨Complex.arg c, ?_⟩
  have hexp : Complex.exp (Complex.I * (Complex.arg c : ℂ)) = c := by
    have harg := Complex.norm_mul_exp_arg_mul_I c
    rw [hc, Complex.ofReal_one, one_mul, mul_comm] at harg
    exact harg
  rw [hexp, h]

private lemma lpPhaseEquiv_linearIsometryEquiv_iff
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    LpPhaseEquiv (U f) (U g) ↔ LpPhaseEquiv f g := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨θ, U.injective (by simpa only [map_smul] using hθ)⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ, map_smul U _ g⟩

/-- Translation preserves and reflects `LpPhaseEquiv`. -/
theorem lpPhaseEquiv_translateLp_iff (y : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    LpPhaseEquiv (translateLp y f) (translateLp y g) ↔ LpPhaseEquiv f g :=
  lpPhaseEquiv_linearIsometryEquiv_iff (translateLp y) f g

/-- Modulation preserves and reflects `LpPhaseEquiv`. -/
theorem lpPhaseEquiv_modulateLp_iff (ω : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    LpPhaseEquiv (modulateLp ω f) (modulateLp ω g) ↔ LpPhaseEquiv f g :=
  lpPhaseEquiv_linearIsometryEquiv_iff (modulateLp ω) f g

/-- Positive-scale dilation preserves and reflects `LpPhaseEquiv`. -/
theorem lpPhaseEquiv_dilateLp_iff {s : ℝ} (hs : 0 < s) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    LpPhaseEquiv (dilateLp s hs f) (dilateLp s hs g) ↔ LpPhaseEquiv f g :=
  lpPhaseEquiv_linearIsometryEquiv_iff (dilateLp s hs) f g

/-- The `L²` Fourier transform preserves and reflects `LpPhaseEquiv`. -/
theorem lpPhaseEquiv_fourierTransform_iff (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    LpPhaseEquiv (Lp.fourierTransformₗᵢ ℝ ℂ f) (Lp.fourierTransformₗᵢ ℝ ℂ g) ↔
      LpPhaseEquiv f g :=
  lpPhaseEquiv_linearIsometryEquiv_iff (Lp.fourierTransformₗᵢ ℝ ℂ) f g

/-! ### Non-vacuity positive and negative witnesses -/

/-- Positive witness for `PhaseEquiv`: `gaussianWindow` is phase-equivalent to
`x ↦ I * gaussianWindow x`. -/
theorem phaseEquiv_gaussianWindow_I_mul :
    PhaseEquiv gaussianWindow (fun x ↦ Complex.I * gaussianWindow x) := by
  refine phaseEquiv_of_const_mul_unit_norm (c := -Complex.I) (by simp) fun x ↦ ?_
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Negative witness for `PhaseEquiv`: `gaussianWindow` is not phase-equivalent to
`x ↦ x * gaussianWindow x`. -/
theorem not_phaseEquiv_gaussianWindow_mul_self :
    ¬ PhaseEquiv gaussianWindow (fun x ↦ (x : ℂ) * gaussianWindow x) := by
  rintro ⟨θ, hθ⟩
  have h0 := hθ 0
  simp only [Complex.ofReal_zero, zero_mul, mul_zero] at h0
  exact gaussianWindow_ne_zero 0 h0

/-- Positive witness for `LpPhaseEquiv` on `L²(ℝ, ℂ)`: the `L²` class of `gaussianWindow` is
phase-equivalent to its multiplication by `I`. -/
theorem lpPhaseEquiv_gaussianWindow_I_smul :
    LpPhaseEquiv (memLp_two_gaussianWindow.toLp gaussianWindow)
      (Complex.I • memLp_two_gaussianWindow.toLp gaussianWindow) := by
  refine ⟨-(Real.pi / 2), ?_⟩
  rw [smul_smul, show Complex.I * ↑(-(Real.pi / 2) : ℝ) = -((Real.pi / 2 : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- Negative witness for `LpPhaseEquiv` on `L²(ℝ, ℂ)`: the `L²` class of `gaussianWindow` is not
phase-equivalent to its translate by `1`. -/
theorem not_lpPhaseEquiv_gaussianWindow_translateLp :
    ¬ LpPhaseEquiv (memLp_two_gaussianWindow.toLp gaussianWindow)
      (translateLp 1 (memLp_two_gaussianWindow.toLp gaussianWindow)) := by
  rw [lpPhaseEquiv_iff_ae_phaseEquiv]
  rintro ⟨θ, hθ⟩
  have hae : gaussianWindow =ᵐ[volume]
      fun x ↦ Complex.exp (Complex.I * θ) * gaussianWindow (x - 1) := by
    filter_upwards [memLp_two_gaussianWindow.coeFn_toLp, hθ,
      coeFn_translateLp_toLp 1 memLp_two_gaussianWindow] with x h1 h2 h3
    rw [← h1, h2, h3, translateFun_apply]
  have hcont_rhs : Continuous (fun x ↦ Complex.exp (Complex.I * θ) * gaussianWindow (x - 1)) :=
    continuous_const.mul (continuous_gaussianWindow.comp (continuous_id.sub continuous_const))
  have heq : gaussianWindow =
      fun x ↦ Complex.exp (Complex.I * θ) * gaussianWindow (x - 1) :=
    Measure.eq_of_ae_eq hae continuous_gaussianWindow hcont_rhs
  have h0 := congrArg (fun z : ℂ ↦ ‖z‖) (congrFun heq 0)
  have hnorm_phase : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [zero_sub, gaussianWindow_neg, norm_mul, hnorm_phase, one_mul,
    gaussianWindow_apply, gaussianWindow_apply, norm_mul, norm_mul,
    Complex.norm_real, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)] at h0
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hexp : Real.exp (-(Real.pi * (0 : ℝ) ^ 2)) = Real.exp (-(Real.pi * (1 : ℝ) ^ 2)) :=
    mul_left_cancel₀ hpos.ne' h0
  have hpi : Real.pi = 0 := by
    have := Real.exp_injective hexp
    linarith
  exact Real.pi_ne_zero hpi

end Gabor

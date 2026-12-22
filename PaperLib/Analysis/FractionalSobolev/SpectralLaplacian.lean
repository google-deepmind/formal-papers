module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.FractionalSobolev.Embedding
public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import TauCeti.Analysis.Fourier.Laplacian.Symbol
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Spectral Fractional Laplacians, Radial Fourier Multipliers, and Supercritical C₀ Embeddings

For a finite-dimensional real inner product space `E` equipped with Lebesgue measure `volume`,
this module develops real radial Fourier multipliers, spectral fractional and weak Laplacians,
and supercritical `C₀` embeddings on `PaperLib.RealFracSobolev`.

## Main declarations

* `TauCeti.fourierInv_lp_eq_dilate_fourier`, `TauCeti.fourierInv_lp_eq_fourier_dilate`,
  `TauCeti.star_fourier_lp_eq`, `TauCeti.star_fourierInv_lp_eq`, `TauCeti.realRadialMultiplierLp`,
  `TauCeti.ofReal_compLp_realRadialMultiplierLp`, `TauCeti.RealFracSobolev.ofRealRadialMultiplier`.
* `TauCeti.RealFracSobolev.spectralRieszLp`, `TauCeti.RealFracSobolev.fracLapLp`,
  `TauCeti.RealFracSobolev.weakLaplacianLp`,
  `TauCeti.RealFracSobolev.integral_mul_laplacian_eq_weakLaplacianLp`,
  `TauCeti.RealFracSobolev.fracLaplacianPairing_eq_integral_fracLapLp`.
* `TauCeti.HasSpectralFracLaplacianL2`, `TauCeti.HasSpectralFracLaplacianL2.unique`,
  `TauCeti.hasSpectralFracLaplacianL2_iff_of_memLp_two`,
  `TauCeti.hasSpectralFracLaplacianL2_iff_memLp_bochnerFourier_of_integrable`,
  `TauCeti.HasSpectralFracLaplacianL2.memLp_two_of_integrable`,
  `TauCeti.HasSpectralFracLaplacianL2.existsUnique_realFracSobolev_of_integrable`,
  `TauCeti.HasSpectralFracLaplacianL2.norm_toLp_sq_le_of_integrable`.
* `TauCeti.RealFracSobolev.sobolevSupConst`, `TauCeti.RealFracSobolev.toZeroAtInftyCLM`,
  `TauCeti.RealFracSobolev.norm_toZeroAtInftyCLM_le`,
  `TauCeti.RealFracSobolev.ae_abs_le_sobolevSupConst_mul_norm`,
  `TauCeti.RealFracSobolev.eLpNorm_toLp_top_le`,
  `MeasureTheory.bochnerFourier_gaussian_innerProductSpace`,
  `TauCeti.exists_nonzero_hasSpectralFracLaplacianL2_gaussian`,
  `TauCeti.RealFracSobolev.not_integrable_inv_one_add_rpow_two_pi_norm_finrank`.

## References

* Vitali Vougalter, Vitaly Volpert, *On the existence of stationary solutions for certain
  systems of integro-differential equations with the double scale anomalous diffusion*,
  arXiv:2505.15967 (2025) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TemperedDistribution TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Laplacian NNReal Real SchwartzMap
  Topology ZeroAtInfty

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti
section RealRadialMultipliers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])
private theorem norm_ofReal_compLp (f : Lp ℝ 2 (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]
private theorem norm_fourierInv_lp (g : Lp ℂ 2 (volume : Measure E)) : ‖𝓕⁻ g‖ = ‖g‖ := by
  rw [← Lp.norm_fourier_eq (𝓕⁻ g), FourierTransform.fourier_fourierInv_eq]
private theorem conj_fourierChar_apply (t : ℝ) : starRingEnd ℂ (𝐞 t : ℂ) = (𝐞 (-t) : ℂ) := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem two_pi_mul_norm_inv_smul [Module ℝ E] [NormSMulClass ℝ E] (p : E) :
    2 * π * ‖(2 * π)⁻¹ • p‖ = ‖p‖ := by
  have h2pi_pos : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le), ← mul_assoc,
    mul_inv_cancel₀ h2pi_pos.ne', one_mul]
private theorem abs_two_pi_rpow_mul_neg (d : ℝ) : |2 * π| ^ (d / 2) * (2 * π) ^ (-d / 2) = 1 := by
  have h2pi_pos : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  rw [abs_of_pos h2pi_pos, ← Real.rpow_add h2pi_pos, neg_div, add_neg_cancel, Real.rpow_zero]
private theorem integral_pos_of_ball_lower_bound {g : E → ℝ} (hg : Integrable g volume)
    (hnn : ∀ x, 0 ≤ g x) (q : E) {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hlow : ∀ x ∈ ball q r, m ≤ g x) : 0 < ∫ x : E, g x := by
  have hball : 0 < (volume (ball q r)).toReal := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨q, mem_ball_self hr⟩).ne' measure_ball_lt_top.ne
  calc (0 : ℝ) < (volume (ball q r)).toReal * m := mul_pos hball hm
    _ = ∫ _ in ball q r, m := by simp [Measure.real]
    _ ≤ ∫ x in ball q r, g x := setIntegral_mono_on
        (integrableOn_const (C := m) measure_ball_lt_top.ne) hg.integrableOn
        isOpen_ball.measurableSet hlow
    _ ≤ ∫ x : E, g x := setIntegral_le_integral hg (.of_forall hnn)
private theorem ofReal_compLp_re_compLp_of_star_eq {g : Lp ℂ 2 (volume : Measure E)}
    (hg : star g = g) : Complex.ofRealCLM.compLp (Complex.reCLM.compLp g) = g := by
  have hstar_ae : (⇑(star g) : E → ℂ) =ᵐ[volume] ⇑g := by rw [hg]
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
    Complex.reCLM.coeFn_compLp g, Lp.coeFn_star g, hstar_ae] with x h1 h2 h3 h4
  rw [h1, h2]; simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply]
  exact Complex.ext rfl
    (Complex.conj_eq_iff_im.mp (by simpa [Pi.star_apply] using h3.symm.trans h4)).symm
private theorem dilate_neg_one_involutive (g : Lp ℂ 2 (volume : Measure E)) :
    Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g) = g := by
  have happ := LinearIsometryEquiv.congr_fun
    (Lp.dilateLinearIsometryEquiv_trans (E := E) (H := ℂ) (-1) (-1) (by norm_num) (by norm_num)) g
  rw [LinearIsometryEquiv.trans_apply] at happ
  have h1 : ∀ (c : ℝ) (hc : c ≠ 0), c = 1 → Lp.dilateLinearIsometryEquiv E ℂ c hc g = g := by
    rintro _ _ rfl
    exact LinearIsometryEquiv.congr_fun (Lp.dilateLinearIsometryEquiv_one (E := E) (H := ℂ)) g
  exact happ.trans (h1 ((-1 : ℝ) * -1) _ (by norm_num))
private theorem coeFn_dilate_neg_one (g : Lp ℂ 2 (volume : Measure E)) :
    (⇑(Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g) : E → ℂ) =ᵐ[volume]
      fun x ↦ g (-x) := by
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) g] with x hx
  rw [hx, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul]
private theorem coeFn_bochnerPlancherelEquiv_eq (g : Lp ℂ 2 (volume : Measure E)) :
    (⇑(Lp.bochnerPlancherelEquiv E ℂ g) : E → ℂ) =ᵐ[volume]
      fun p : E ↦ (|(2 * π)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 g : Lp ℂ 2 (volume : Measure E)) ((2 * π)⁻¹ • p) := by
  have hc : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (mul_pos zero_lt_two Real.pi_pos).ne'
  rw [LinearIsometryEquiv.congr_fun (Lp.bochnerPlancherelEquiv_def (E := E) (H := ℂ)) g]
  exact Lp.coeFn_dilateLinearIsometryEquiv (2 * π)⁻¹ hc (𝓕 g)

/-- On `L²(E; ℂ)`, the inverse Fourier transform is coordinate reflection composed with `𝓕`. -/
theorem fourierInv_lp_eq_dilate_fourier (g : Lp ℂ 2 (volume : Measure E)) :
    𝓕⁻ g = Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) (𝓕 g) := by
  have hneg_ne : (-1 : ℝ) ≠ 0 := by norm_num
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    g (isClosed_eq (Lp.fourierTransformₗᵢ E ℂ).symm.continuous
      ((Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).continuous.comp
        (Lp.fourierTransformₗᵢ E ℂ).continuous)) fun φ ↦ ?_
  simp only [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕⁻ φ).coeFn_toLp (p := 2) two_ne_zero,
    coeFn_dilate_neg_one ((𝓕 φ).toLp 2 volume),
    (Measure.quasiMeasurePreserving_smul volume hneg_ne).ae_eq_comp
      ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero)] with ξ h1 h2 h3
  change ⇑((𝓕 φ).toLp 2 volume) ((-1 : ℝ) • ξ) = (𝓕 φ) ((-1 : ℝ) • ξ) at h3
  rw [neg_one_smul] at h3
  rw [h1, h2, h3, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq,
    Real.fourier_eq]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [inner_neg_right])

private theorem fourier_fourier_lp_eq_dilate (g : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (𝓕 g) = Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g := by
  have h := congrArg (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num))
    (fourierInv_lp_eq_dilate_fourier (𝓕 g))
  rwa [FourierTransform.fourierInv_fourier_eq, dilate_neg_one_involutive, eq_comm] at h

/-- On `L²(E; ℂ)`, the inverse Fourier transform equals `𝓕` composed with coordinate reflection. -/
theorem fourierInv_lp_eq_fourier_dilate (g : Lp ℂ 2 (volume : Measure E)) :
    𝓕⁻ g = 𝓕 (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g) := by
  rw [← fourier_fourier_lp_eq_dilate, fourier_fourier_lp_eq_dilate (𝓕 g),
    ← fourierInv_lp_eq_dilate_fourier]

/-- Complex conjugation on `L²(E; ℂ)` intertwines `𝓕` with `𝓕⁻`. -/
theorem star_fourier_lp_eq (g : Lp ℂ 2 (volume : Measure E)) : star (𝓕 g) = 𝓕⁻ (star g) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    g (isClosed_eq (continuous_star.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
      ((Lp.fourierTransformₗᵢ E ℂ).symm.continuous.comp continuous_star)) fun φ ↦ ?_
  set ψ : 𝓢(E, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hst : star (φ.toLp 2 (volume : Measure E)) = ψ.toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (φ.toLp 2 volume), φ.coeFn_toLp (p := 2) two_ne_zero,
      ψ.coeFn_toLp (p := 2) two_ne_zero] with x h1 h2 h3
    rw [h1, Pi.star_apply, h2, h3, SchwartzMap.postcompCLM_apply]; rfl
  simp only [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq, hst,
    SchwartzMap.toLp_fourierInv_eq]; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star ((𝓕 φ).toLp 2 volume), (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero,
    (𝓕⁻ ψ).coeFn_toLp (p := 2) two_ne_zero] with ξ h1 h2 h3
  rw [h1, Pi.star_apply, h2, h3, Complex.star_def, SchwartzMap.fourier_coe,
    SchwartzMap.fourierInv_coe, Real.fourier_eq, Real.fourierInv_eq, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, conj_fourierChar_apply,
    neg_neg]; rfl

/-- Complex conjugation on `L²(E; ℂ)` intertwines `𝓕⁻` with `𝓕`. -/
theorem star_fourierInv_lp_eq (g : Lp ℂ 2 (volume : Measure E)) : star (𝓕⁻ g) = 𝓕 (star g) := by
  have h := congrArg star (star_fourier_lp_eq (star g)); rwa [star_star, star_star, eq_comm] at h

/-- Hermitian reflection symmetry `star (𝓕 f_ℂ) = (𝓕 f_ℂ) ∘ (-·)` for `f ∈ L²(E; ℝ)`. -/
theorem star_fourier_ofReal_compLp_eq (f : Lp ℝ 2 (volume : Measure E)) :
    star (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) =
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) (𝓕 (Complex.ofRealCLM.compLp f)) := by
  have hreal : star (Complex.ofRealCLM.compLp f) = Complex.ofRealCLM.compLp f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x h1 h2; simp [h1, h2]
  rw [star_fourier_lp_eq, hreal, fourierInv_lp_eq_dilate_fourier]

section MultiplierAPI
variable (f : Lp ℝ 2 (volume : Measure E)) {m : E → ℝ}

/-- Real radial Fourier multiplier on `Lp ℝ 2 volume`: returns `Re (𝓕⁻ (m • 𝓕 f_ℂ))`. -/
def realRadialMultiplierLp (hm : MemLp (fun ξ : E ↦ (m ξ : ℝ) •
    (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume) :
    Lp ℝ 2 (volume : Measure E) := Complex.reCLM.compLp (𝓕⁻ (hm.toLp _))

/-- Definitional formula for `TauCeti.realRadialMultiplierLp`. -/
theorem realRadialMultiplierLp_def (hm : MemLp (fun ξ : E ↦ (m ξ : ℝ) •
    (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume) :
    realRadialMultiplierLp f hm = Complex.reCLM.compLp (𝓕⁻ (hm.toLp _)) := by rfl

section EvenSymbol
variable (hrad : ∀ ξ : E, m (-ξ) = m ξ) (hm : MemLp (fun ξ : E ↦ (m ξ : ℝ) •
    (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume)
include hrad

/-- For an even real symbol `m (-ξ) = m ξ`, complexifying `realRadialMultiplierLp f hm` recovers
`𝓕⁻ (hm.toLp _)` with zero imaginary loss. -/
theorem ofReal_compLp_realRadialMultiplierLp :
    Complex.ofRealCLM.compLp (realRadialMultiplierLp f hm) = 𝓕⁻ (hm.toLp _) := by
  have hneg_ne : (-1 : ℝ) ≠ 0 := by norm_num
  rw [realRadialMultiplierLp_def]; refine ofReal_compLp_re_compLp_of_star_eq ?_
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp f)
  set H : Lp ℂ 2 (volume : Measure E) := hm.toLp (fun ξ : E ↦ (m ξ : ℝ) • F ξ)
  have hH_symm : star H = Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) H := by
    have hF_ae : (⇑(star F) : E → ℂ) =ᵐ[volume] fun ξ ↦ F (-ξ) := by
      rw [star_fourier_ofReal_compLp_eq f]; exact coeFn_dilate_neg_one F
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star H, hm.coeFn_toLp, Lp.coeFn_star F, hF_ae,
      coeFn_dilate_neg_one H,
      (Measure.quasiMeasurePreserving_smul volume hneg_ne).ae_eq_comp hm.coeFn_toLp]
      with ξ h1 h2 h3 h4 h5 h6
    change ⇑H ((-1 : ℝ) • ξ) = (m ((-1 : ℝ) • ξ) : ℝ) • F ((-1 : ℝ) • ξ) at h6
    rw [neg_one_smul] at h6
    have hconjF : star (F ξ) = F (-ξ) := (Pi.star_apply (⇑F) ξ ▸ h3.symm).trans h4
    rw [h1, Pi.star_apply, h2, star_smul, star_trivial, hconjF, h5, h6, hrad ξ]
  rw [star_fourierInv_lp_eq, hH_symm, ← fourierInv_lp_eq_fourier_dilate]

/-- Almost-everywhere `L²` Fourier transform of `realRadialMultiplierLp` for an even symbol `m`. -/
theorem fourier_realRadialMultiplierLp_ae :
    (𝓕 (Complex.ofRealCLM.compLp (realRadialMultiplierLp f hm)) : Lp ℂ 2 (volume : Measure E))
      =ᵐ[volume] fun ξ ↦ (m ξ : ℝ) • (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 volume) ξ := by
  rw [ofReal_compLp_realRadialMultiplierLp f hrad hm, FourierTransform.fourier_fourierInv_eq]
  exact hm.coeFn_toLp

/-- Almost-everywhere unitary Bochner--Plancherel transform of `realRadialMultiplierLp`. -/
theorem bochnerPlancherel_realRadialMultiplierLp_ae :
    (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp (realRadialMultiplierLp f hm)) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun p : E ↦ (m ((2 * π)⁻¹ • p) : ℝ) •
        (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp f) : Lp ℂ 2 volume) p := by
  have hc : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (mul_pos zero_lt_two Real.pi_pos).ne'
  filter_upwards [coeFn_bochnerPlancherelEquiv_eq
      (Complex.ofRealCLM.compLp (realRadialMultiplierLp f hm)),
    coeFn_bochnerPlancherelEquiv_eq (Complex.ofRealCLM.compLp f),
    (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp
      (fourier_realRadialMultiplierLp_ae f hrad hm)] with p h1 h2 h3
  dsimp only [Function.comp_apply] at h3; rw [h1, h3, h2, smul_comm]

/-- Plancherel `L²` norm-squared formula for `realRadialMultiplierLp` in `2π` coordinates. -/
theorem norm_sq_realRadialMultiplierLp :
    ‖realRadialMultiplierLp f hm‖ ^ 2 = ∫ ξ : E, (m ξ) ^ 2 *
      ‖(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  rw [← norm_ofReal_compLp (realRadialMultiplierLp f hm),
    ← Lp.norm_fourier_eq (Complex.ofRealCLM.compLp (realRadialMultiplierLp f hm)),
    lp_complex_norm_sq_eq_integral]
  refine integral_congr_ae ((fourier_realRadialMultiplierLp_ae f hrad hm).mono fun ξ hξ ↦ ?_)
  dsimp only; rw [hξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
end EvenSymbol
end MultiplierAPI

namespace RealFracSobolev

/-- Unitary angular Bochner--Plancherel representation of `RealFracSobolev.fracSeminormSq`. -/
theorem fracSeminormSq_eq_integral_bochnerPlancherel {r : ℝ} (hr : 0 ≤ r)
    (u : RealFracSobolev E r) : u.fracSeminormSq = ∫ p : E, ‖p‖ ^ (2 * r) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp u.toLp) :
        Lp ℂ 2 (volume : Measure E)) p‖ ^ 2 := by
  have hc : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (mul_pos zero_lt_two Real.pi_pos).ne'
  rw [fracSeminormSq_eq_norm_sq,
    ← LinearIsometryEquiv.norm_map (Lp.dilateLinearIsometryEquiv E ℂ (2 * π)⁻¹ hc)
      u.weightedFourier, lp_complex_norm_sq_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * π)⁻¹ hc u.weightedFourier,
    (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp (weightedFourier_ae hr u),
    coeFn_bochnerPlancherelEquiv_eq (Complex.ofRealCLM.compLp u.toLp)] with p h1 h2 h3
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, two_pi_mul_norm_inv_smul, fourierLp_def, smul_comm, ← h3, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) r), mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p), Nat.cast_ofNat, mul_comm r 2]

section ConstructorAPI
variable {r : ℝ} (hr : 0 ≤ r) (f : Lp ℝ 2 (volume : Measure E)) {m : E → ℝ}
  (hrad : ∀ ξ : E, m (-ξ) = m ξ)
  (hm : MemLp (fun ξ : E ↦ (m ξ : ℝ) •
    (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume)
  (hm_r : MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r * m ξ : ℝ) •
    (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume)
include hrad

/-- Construct an element of `RealFracSobolev E r` (`0 ≤ r`) from an even real Fourier multiplier. -/
def ofRealRadialMultiplier : RealFracSobolev E r where
  toLp := realRadialMultiplierLp f hm
  mem_sobolev := (memSobolev_iff_memLp_rpow_smul_fourier hr _).mpr <|
    hm_r.ae_eq ((fourier_realRadialMultiplierLp_ae f hrad hm).mono fun ξ hξ ↦ by
      dsimp only; rw [hξ, mul_smul])

/-- Underlying `L²` function of `ofRealRadialMultiplier`. -/
@[simp, grind =] theorem ofRealRadialMultiplier_toLp :
    (ofRealRadialMultiplier hr f hrad hm hm_r).toLp = realRadialMultiplierLp f hm := by rfl

/-- Almost-everywhere `L²` Fourier transform of `ofRealRadialMultiplier`. -/
theorem fourierLp_ofRealRadialMultiplier_ae :
    (ofRealRadialMultiplier hr f hrad hm hm_r).fourierLp =ᵐ[volume]
      fun ξ : E ↦ (m ξ : ℝ) • (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [fourierLp_def, ofRealRadialMultiplier_toLp]; exact fourier_realRadialMultiplierLp_ae f hrad hm

/-- Almost-everywhere unitary Bochner--Plancherel transform of `ofRealRadialMultiplier`. -/
theorem bochnerPlancherel_ofRealRadialMultiplier_ae :
    (Lp.bochnerPlancherelEquiv E ℂ
      (Complex.ofRealCLM.compLp (ofRealRadialMultiplier hr f hrad hm hm_r).toLp) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun p : E ↦ (m ((2 * π)⁻¹ • p) : ℝ) •
          (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp f) : Lp ℂ 2 volume) p := by
  rw [ofRealRadialMultiplier_toLp]; exact bochnerPlancherel_realRadialMultiplierLp_ae f hrad hm

/-- Homogeneous fractional seminorm squared of `ofRealRadialMultiplier`. -/
theorem fracSeminormSq_ofRealRadialMultiplier :
    (ofRealRadialMultiplier hr f hrad hm hm_r).fracSeminormSq = ∫ ξ : E,
      ((2 * π * ‖ξ‖) ^ r * m ξ) ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
  rw [fracSeminormSq_eq_integral hr]; refine integral_congr_ae
    ((fourierLp_ofRealRadialMultiplier_ae hr f hrad hm hm_r).mono fun ξ hξ ↦ ?_)
  dsimp only; have hpow : (2 * π * ‖ξ‖) ^ (2 * r) = ((2 * π * ‖ξ‖) ^ r) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm r 2]
  rw [hξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hpow]; ring
end ConstructorAPI
end RealFracSobolev
end RealRadialMultipliers

namespace RealFracSobolev
section SpectralOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem memLp_weightedFourier_ofReal {r : ℝ} (hr : 0 ≤ r) (u : RealFracSobolev E r) :
    MemLp (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r : ℝ) •
      (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure E)) ξ) 2 volume := by
  simpa only [fourierLp_def] using memLp_weightedFourier hr u
private theorem toLp_memLp_weightedFourier_ofReal_eq {r : ℝ} (hr : 0 ≤ r)
    (u : RealFracSobolev E r) : (memLp_weightedFourier_ofReal hr u).toLp _ = u.weightedFourier :=
  Lp.ext <| (memLp_weightedFourier_ofReal hr u).coeFn_toLp.trans
    (by simpa only [fourierLp_def] using (weightedFourier_ae hr u).symm)
private theorem ofReal_compLp_riesz_aux {r : ℝ} (hr : 0 ≤ r) (u : RealFracSobolev E r) :
    Complex.ofRealCLM.compLp (realRadialMultiplierLp u.toLp (memLp_weightedFourier_ofReal hr u)) =
      𝓕⁻ u.weightedFourier := by
  rw [ofReal_compLp_realRadialMultiplierLp u.toLp (m := fun ξ : E ↦ (2 * π * ‖ξ‖) ^ r)
    (fun ξ ↦ by simp) (memLp_weightedFourier_ofReal hr u),
    toLp_memLp_weightedFourier_ofReal_eq hr u]

section RieszOperator
variable {r : ℝ} (hr : 0 ≤ r)

/-- Strong spectral Riesz operator `(-Δ)^{r/2} : RealFracSobolev E r →L[ℝ] Lp ℝ 2 volume`. -/
def spectralRieszLp : RealFracSobolev E r →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun u := realRadialMultiplierLp u.toLp (memLp_weightedFourier_ofReal hr u)
      map_add' u v := by
        rw [realRadialMultiplierLp_def, realRadialMultiplierLp_def, realRadialMultiplierLp_def,
          toLp_memLp_weightedFourier_ofReal_eq hr (u + v),
          toLp_memLp_weightedFourier_ofReal_eq hr u, toLp_memLp_weightedFourier_ofReal_eq hr v,
          weightedFourier_add, FourierTransform.fourierInv_add]
        exact map_add (Complex.reCLM.compLpL 2 (volume : Measure E)) _ _
      map_smul' c u := by
        rw [realRadialMultiplierLp_def, realRadialMultiplierLp_def,
          toLp_memLp_weightedFourier_ofReal_eq hr (c • u),
          toLp_memLp_weightedFourier_ofReal_eq hr u, weightedFourier_smul,
          FourierTransform.fourierInv_smul, RingHom.id_apply, Complex.coe_smul]
        exact map_smul (Complex.reCLM.compLpL 2 (volume : Measure E)) c (𝓕⁻ u.weightedFourier) }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← norm_ofReal_compLp, ofReal_compLp_riesz_aux hr u, norm_fourierInv_lp, one_mul]
      exact norm_weightedFourier_le u

variable (u : RealFracSobolev E r)

/-- Evaluation of `spectralRieszLp`: `Complex.reCLM.compLp (𝓕⁻ u.weightedFourier)`. -/
theorem spectralRieszLp_apply :
    spectralRieszLp hr u = Complex.reCLM.compLp (𝓕⁻ u.weightedFourier) := by
  change realRadialMultiplierLp u.toLp (memLp_weightedFourier_ofReal hr u) = _
  rw [realRadialMultiplierLp_def, toLp_memLp_weightedFourier_ofReal_eq hr u]

/-- Complexifying `spectralRieszLp hr u` recovers `𝓕⁻ u.weightedFourier`. -/
@[simp, grind =] theorem ofReal_compLp_spectralRieszLp :
    Complex.ofRealCLM.compLp (spectralRieszLp hr u) = 𝓕⁻ u.weightedFourier :=
  ofReal_compLp_riesz_aux hr u

/-- Almost-everywhere `L²` Fourier transform of `spectralRieszLp hr u` (`0 ≤ r`). -/
theorem fourier_spectralRieszLp_ae :
    (𝓕 (Complex.ofRealCLM.compLp (spectralRieszLp hr u)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r : ℝ) • u.fourierLp ξ := by
  rw [ofReal_compLp_spectralRieszLp, FourierTransform.fourier_fourierInv_eq]
  exact weightedFourier_ae hr u

/-- Almost-everywhere unitary Bochner--Plancherel transform of `spectralRieszLp hr u` (`0 ≤ r`). -/
theorem bochnerPlancherel_spectralRieszLp_ae :
    (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp (spectralRieszLp hr u)) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun p : E ↦ (‖p‖ ^ r : ℝ) •
        (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp u.toLp) :
          Lp ℂ 2 (volume : Measure E)) p := by
  change (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp
    (realRadialMultiplierLp u.toLp (memLp_weightedFourier_ofReal hr u))) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] _
  filter_upwards [bochnerPlancherel_realRadialMultiplierLp_ae u.toLp
    (m := fun ξ : E ↦ (2 * π * ‖ξ‖) ^ r) (fun ξ ↦ by simp)
    (memLp_weightedFourier_ofReal hr u)] with p hp; rwa [two_pi_mul_norm_inv_smul] at hp

/-- Squared `L²` norm of `spectralRieszLp hr u` equals `u.fracSeminormSq`. -/
@[simp, grind =]
theorem norm_sq_spectralRieszLp : ‖spectralRieszLp hr u‖ ^ 2 = u.fracSeminormSq := by
  rw [← norm_ofReal_compLp, ofReal_compLp_spectralRieszLp, norm_fourierInv_lp,
    fracSeminormSq_eq_norm_sq]

/-- Full `H^r` norm decomposition: `‖u‖² = ‖u.toLp‖² + ‖spectralRieszLp hr u‖²`. -/
theorem norm_sq_eq_add_norm_sq_spectralRieszLp :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖spectralRieszLp hr u‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_spectralRieszLp, add_comm]
end RieszOperator

section FracLapOperator
variable {s : ℝ} (hs : 0 ≤ s)

/-- Strong spectral fractional Laplacian `(-Δ)^s : RealFracSobolev E (2s) →L[ℝ] Lp ℝ 2 volume`. -/
def fracLapLp : RealFracSobolev E (2 * s) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  spectralRieszLp (mul_nonneg zero_le_two hs)

/-- Definitional formula for `RealFracSobolev.fracLapLp`. -/
theorem fracLapLp_def : fracLapLp (E := E) hs = spectralRieszLp (mul_nonneg zero_le_two hs) := by
  rfl

variable (u : RealFracSobolev E (2 * s))

/-- Evaluation of `fracLapLp` via `spectralRieszLp`. -/
theorem fracLapLp_apply : fracLapLp hs u = spectralRieszLp (mul_nonneg zero_le_two hs) u := by rfl

/-- Complexification of `fracLapLp hs u` equals `𝓕⁻ u.weightedFourier`. -/
@[simp, grind =] theorem ofReal_compLp_fracLapLp :
    Complex.ofRealCLM.compLp (fracLapLp hs u) = 𝓕⁻ u.weightedFourier :=
  ofReal_compLp_spectralRieszLp (mul_nonneg zero_le_two hs) u

/-- Almost-everywhere `L²` Fourier transform of `fracLapLp hs u`, with symbol `(2π‖ξ‖)^{2s}`. -/
theorem fourier_fracLapLp_ae :
    (𝓕 (Complex.ofRealCLM.compLp (fracLapLp hs u)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • u.fourierLp ξ :=
  fourier_spectralRieszLp_ae (mul_nonneg zero_le_two hs) u

/-- Almost-everywhere unitary Bochner--Plancherel transform of `fracLapLp hs u` (`‖p‖^{2s}`). -/
theorem bochnerPlancherel_fracLapLp_ae :
    (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp (fracLapLp hs u)) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun p : E ↦ (‖p‖ ^ (2 * s) : ℝ) •
        (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp u.toLp) :
          Lp ℂ 2 (volume : Measure E)) p :=
  bochnerPlancherel_spectralRieszLp_ae (mul_nonneg zero_le_two hs) u

/-- Squared `L²` norm of `fracLapLp hs u` equals `u.fracSeminormSq`. -/
@[simp, grind =] theorem norm_sq_fracLapLp : ‖fracLapLp hs u‖ ^ 2 = u.fracSeminormSq :=
  norm_sq_spectralRieszLp (mul_nonneg zero_le_two hs) u

/-- Full `H^{2s}` norm decomposition: `‖u‖² = ‖u.toLp‖² + ‖fracLapLp hs u‖²`. -/
theorem norm_sq_eq_add_norm_sq_fracLapLp : ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖fracLapLp hs u‖ ^ 2 :=
  norm_sq_eq_add_norm_sq_spectralRieszLp (mul_nonneg zero_le_two hs) u
end FracLapOperator

/-- Strong `L²` weak Laplacian `Δ : RealFracSobolev E 2 →L[ℝ] Lp ℝ 2 volume`. -/
def weakLaplacianLp : RealFracSobolev E 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  -spectralRieszLp zero_le_two

/-- Definitional formula for `RealFracSobolev.weakLaplacianLp`. -/
theorem weakLaplacianLp_def : weakLaplacianLp (E := E) = -spectralRieszLp zero_le_two := by rfl

/-- Evaluation of `weakLaplacianLp`: `weakLaplacianLp u = -spectralRieszLp zero_le_two u`. -/
theorem weakLaplacianLp_apply (u : RealFracSobolev E 2) :
    weakLaplacianLp u = -spectralRieszLp zero_le_two u := by rfl

/-- Complexification of `weakLaplacianLp u` equals `-𝓕⁻ u.weightedFourier`. -/
@[simp, grind =] theorem ofReal_compLp_weakLaplacianLp (u : RealFracSobolev E 2) :
    Complex.ofRealCLM.compLp (weakLaplacianLp u) = -𝓕⁻ u.weightedFourier := by
  rw [weakLaplacianLp_apply,
    show Complex.ofRealCLM.compLp (-spectralRieszLp zero_le_two u) =
      -Complex.ofRealCLM.compLp (spectralRieszLp zero_le_two u) from
      map_neg (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) _, ofReal_compLp_spectralRieszLp]

/-- Almost-everywhere `L²` Fourier transform of `weakLaplacianLp u` (`laplacianSymbol`). -/
theorem fourier_weakLaplacianLp_ae (u : RealFracSobolev E 2) :
    (𝓕 (Complex.ofRealCLM.compLp (weakLaplacianLp u)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (laplacianSymbol ξ : ℝ) • u.fourierLp ξ := by
  rw [ofReal_compLp_weakLaplacianLp,
    show 𝓕 (-𝓕⁻ u.weightedFourier : Lp ℂ 2 (volume : Measure E)) = -𝓕 (𝓕⁻ u.weightedFourier) by
      rw [← neg_one_smul ℂ, FourierTransform.fourier_smul, neg_one_smul],
    FourierTransform.fourier_fourierInv_eq]
  filter_upwards [Lp.coeFn_neg u.weightedFourier, weightedFourier_ae zero_le_two u] with ξ h1 h2
  rw [h1, Pi.neg_apply, h2, Real.rpow_two, laplacianSymbol_apply, ← neg_smul]; congr 1; ring

/-- Almost-everywhere unitary Bochner--Plancherel transform of `weakLaplacianLp u` (`-‖p‖²`). -/
theorem bochnerPlancherel_weakLaplacianLp_ae (u : RealFracSobolev E 2) :
    (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp (weakLaplacianLp u)) :
      Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] fun p : E ↦ (-(‖p‖ ^ 2) : ℝ) •
        (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp u.toLp) :
          Lp ℂ 2 (volume : Measure E)) p := by
  rw [weakLaplacianLp_apply, show Complex.ofRealCLM.compLp (-spectralRieszLp zero_le_two u) =
      -Complex.ofRealCLM.compLp (spectralRieszLp zero_le_two u) from
      map_neg (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) _, map_neg]
  filter_upwards [Lp.coeFn_neg (Lp.bochnerPlancherelEquiv E ℂ
      (Complex.ofRealCLM.compLp (spectralRieszLp zero_le_two u))),
    bochnerPlancherel_spectralRieszLp_ae zero_le_two u] with p h1 h2
  rw [h1, Pi.neg_apply, h2, Real.rpow_two, neg_smul]

/-- Squared `L²` norm of `weakLaplacianLp u` equals `u.fracSeminormSq`. -/
@[simp, grind =] theorem norm_sq_weakLaplacianLp (u : RealFracSobolev E 2) :
    ‖weakLaplacianLp u‖ ^ 2 = u.fracSeminormSq := by
  rw [weakLaplacianLp_apply, norm_neg, norm_sq_spectralRieszLp]

/-- Full `H^2` norm decomposition: `‖u‖² = ‖u.toLp‖² + ‖weakLaplacianLp u‖²`. -/
theorem norm_sq_eq_add_norm_sq_weakLaplacianLp (u : RealFracSobolev E 2) :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖weakLaplacianLp u‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_weakLaplacianLp, add_comm]

private theorem re_inner_ofReal_compLp_eq_integral (f g : Lp ℝ 2 (volume : Measure E)) :
    RCLike.re ⟪Complex.ofRealCLM.compLp f, Complex.ofRealCLM.compLp g⟫_ℂ = ∫ x : E, f x * g x := by
  rw [L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪(Complex.ofRealCLM.compLp f : Lp ℂ 2 volume) x,
    (Complex.ofRealCLM.compLp g : Lp ℂ 2 volume) x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]; refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with x hf hg
  simp [hf, hg, Complex.reCLM_apply, mul_comm]
private theorem postcomp_ofReal_toLp (ψ : 𝓢(E, ℝ)) :
    (ψ.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure E) =
      Complex.ofRealCLM.compLp (ψ.toLp 2 volume) := by
  refine Lp.ext ?_
  filter_upwards [(ψ.postcompCLM Complex.ofRealCLM).coeFn_toLp (p := 2) two_ne_zero,
    Complex.ofRealCLM.coeFn_compLp (ψ.toLp 2 volume),
    ψ.coeFn_toLp (p := 2) two_ne_zero] with x h1 h2 h3; simp [h1, h2, h3]

/-- Distributional compatibility of `weakLaplacianLp` with `Δ` against real Schwartz functions. -/
theorem integral_mul_laplacian_schwartz_eq_weakLaplacianLp (u : RealFracSobolev E 2)
    (φ : 𝓢(E, ℝ)) : ∫ x : E, u x * Δ (φ : E → ℝ) x = ∫ x : E, weakLaplacianLp u x * φ x := by
  set φ_ℂ : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hΔ_eq : Δ φ_ℂ = (Δ φ).postcompCLM Complex.ofRealCLM := by
    ext x; rw [SchwartzMap.laplacian_apply, SchwartzMap.postcompCLM_apply,
      SchwartzMap.laplacian_apply]
    exact ((φ.smooth 2).contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  have hlhs : ∫ x : E, u x * Δ (φ : E → ℝ) x =
      RCLike.re ⟪Complex.ofRealCLM.compLp u.toLp, (Δ φ_ℂ).toLp 2 volume⟫_ℂ := by
    rw [hΔ_eq, postcomp_ofReal_toLp, re_inner_ofReal_compLp_eq_integral]
    exact integral_congr_ae (((Δ φ).coeFn_toLp (p := 2) two_ne_zero volume).mono fun x hx ↦ by
      dsimp only; rw [coe_apply, hx, SchwartzMap.laplacian_apply])
  have hrhs : ∫ x : E, weakLaplacianLp u x * φ x =
      RCLike.re ⟪Complex.ofRealCLM.compLp (weakLaplacianLp u), φ_ℂ.toLp 2 volume⟫_ℂ := by
    rw [postcomp_ofReal_toLp, re_inner_ofReal_compLp_eq_integral]
    exact integral_congr_ae ((φ.coeFn_toLp (p := 2) two_ne_zero volume).mono fun x hx ↦ by
      dsimp only; rw [hx])
  rw [hlhs, hrhs, ← Lp.inner_fourier_eq (Complex.ofRealCLM.compLp u.toLp),
    ← Lp.inner_fourier_eq (Complex.ofRealCLM.compLp (weakLaplacianLp u))]
  congr 1; rw [L2.inner_def, L2.inner_def]
  have hΔ_four : (𝓕 ((Δ φ_ℂ).toLp 2 volume) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (laplacianSymbol ξ : ℝ) • (𝓕 (φ_ℂ.toLp 2 volume) : Lp ℂ 2 volume) ξ := by
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    have htg : (laplacianSymbol : E → ℝ).HasTemperateGrowth := by
      rw [show (laplacianSymbol : E → ℝ) = fun ξ : E ↦ -(4 * π ^ 2 * ‖ξ‖ ^ 2) from
        funext laplacianSymbol_apply]; fun_prop
    filter_upwards [(SchwartzMap.smulLeftCLM ℂ (laplacianSymbol : E → ℝ) (𝓕 φ_ℂ)).coeFn_toLp
      (p := 2) two_ne_zero, (𝓕 φ_ℂ).coeFn_toLp (p := 2) two_ne_zero] with ξ h1 h2
    rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply htg]
  refine integral_congr_ae ?_
  filter_upwards [hΔ_four, fourier_weakLaplacianLp_ae u] with ξ h1 h2
  rw [h1, h2, fourierLp_def, RCLike.inner_apply, RCLike.inner_apply]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]; ring

/-- Distributional compatibility of `weakLaplacianLp` with `Δ` against `φ ∈ C_c^∞(E; ℝ)`. -/
theorem integral_mul_laplacian_eq_weakLaplacianLp (u : RealFracSobolev E 2) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∫ x : E, u x * Δ φ x = ∫ x : E, weakLaplacianLp u x * φ x :=
  integral_mul_laplacian_schwartz_eq_weakLaplacianLp u (hc.toSchwartzMap hφ)

/-- Distributional compatibility of `fracLapLp` (`0 < s < 1`) with `fracLaplacianPairing`. -/
theorem fracLaplacianPairing_eq_integral_fracLapLp {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : RealFracSobolev E (2 * s)) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    fracLaplacianPairing s u φ = ∫ x : E, fracLapLp hs₀.le u x * φ x := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hlhs : fracLaplacianPairing s u φ = 0 := by
      rw [fracLaplacianPairing_def]; refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      have h0 : ∀ h : E, (φ (x + h) + φ (x - h) - 2 * φ x) /
          ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) = 0 := fun h ↦ by
        rw [Subsingleton.elim (x + h) x, Subsingleton.elim (x - h) x]; ring
      dsimp only; rw [fracLaplacianPointwise_def]; simp [h0]
    have hsemi0 : u.fracSeminormSq = 0 := by
      rw [fracSeminormSq_eq_integral (mul_nonneg zero_le_two hs₀.le)]
      refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
      have hξ : ‖ξ‖ = 0 := by rw [Subsingleton.elim ξ 0, norm_zero]
      dsimp only; rw [hξ, mul_zero, Real.zero_rpow (by positivity), zero_mul]; rfl
    have hfl0 : fracLapLp hs₀.le u = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((norm_sq_fracLapLp hs₀.le u).trans hsemi0))
    rw [hlhs, hfl0]; refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx; rw [hx, Pi.zero_apply, zero_mul]
  · set u_s : RealFracSobolev E s := u.mono (by linarith : s ≤ 2 * s)
    set v_s : RealFracSobolev E s := ofCompactSupport hφ hc
    rw [show fracLaplacianPairing s u φ = u_s.fracDirichletForm v_s by
      simpa only [u_s, v_s, mono_toLp, coe_apply] using
        fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ u_s hφ hc,
      fracDirichletForm_eq_integral hs₀.le]
    have hrhs : ∫ x : E, fracLapLp hs₀.le u x * φ x =
        RCLike.re ⟪Complex.ofRealCLM.compLp (fracLapLp hs₀.le u),
          Complex.ofRealCLM.compLp v_s.toLp⟫_ℂ := by
      rw [re_inner_ofReal_compLp_eq_integral]
      exact integral_congr_ae ((ofCompactSupport_toLp_ae (s := s) hφ hc).mono fun x hx ↦ by
        dsimp only [v_s]; rw [hx])
    rw [hrhs, ← Lp.inner_fourier_eq, ← fourierLp_def v_s, L2.inner_def, RCLike.re_to_complex]
    change _ = Complex.reCLM (∫ ξ : E,
      ⟪(𝓕 (Complex.ofRealCLM.compLp (fracLapLp hs₀.le u)) : Lp ℂ 2 volume) ξ, v_s.fourierLp ξ⟫_ℂ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hfour_eq : u_s.fourierLp = u.fourierLp := by rw [fourierLp_def, fourierLp_def, mono_toLp]
    refine integral_congr_ae ((fourier_fracLapLp_ae hs₀.le u).mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ, hfour_eq]
    have hconj : (v_s.fourierLp ξ * starRingEnd ℂ (u.fourierLp ξ)).re =
        (u.fourierLp ξ * star (v_s.fourierLp ξ)).re := by
      rw [← Complex.conj_re (v_s.fourierLp ξ * starRingEnd ℂ (u.fourierLp ξ))]; simp [mul_comm]
    simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    rw [show v_s.fourierLp ξ * ((((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
        starRingEnd ℂ (u.fourierLp ξ)) = (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
        (v_s.fourierLp ξ * starRingEnd ℂ (u.fourierLp ξ)) by ring,
      Complex.re_ofReal_mul, hconj]
end SpectralOperators
end RealFracSobolev

section GeneralSpectralFracLaplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spectral fractional Laplacian relation `(-Δ)^s f = g` (`0 ≤ s`, `g ∈ L²(E; ℝ)`). -/
def HasSpectralFracLaplacianL2 (s : ℝ) (f : E → ℝ) (g : Lp ℝ 2 (volume : Measure E)) : Prop :=
  0 ≤ s ∧ ∃ F : E → ℂ, LocallyIntegrable F volume ∧
    (∀ φ : 𝓢(E, ℂ), Integrable (fun x : E ↦ (f x : ℂ) * 𝓕 φ x) volume ∧
      ∫ x : E, (f x : ℂ) * 𝓕 φ x = ∫ ξ : E, F ξ * φ ξ) ∧
    (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F ξ

/-- Definitional formula for `TauCeti.HasSpectralFracLaplacianL2`. -/
theorem hasSpectralFracLaplacianL2_def (s : ℝ) (f : E → ℝ) (g : Lp ℝ 2 (volume : Measure E)) :
    HasSpectralFracLaplacianL2 s f g = (0 ≤ s ∧ ∃ F : E → ℂ, LocallyIntegrable F volume ∧
      (∀ φ : 𝓢(E, ℂ), Integrable (fun x : E ↦ (f x : ℂ) * 𝓕 φ x) volume ∧
        ∫ x : E, (f x : ℂ) * 𝓕 φ x = ∫ ξ : E, F ξ * φ ξ) ∧
      (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F ξ) := by rfl

/-- Logical characterization of `TauCeti.HasSpectralFracLaplacianL2`. -/
@[simp, grind =] theorem hasSpectralFracLaplacianL2_iff (s : ℝ) (f : E → ℝ)
    (g : Lp ℝ 2 (volume : Measure E)) : HasSpectralFracLaplacianL2 s f g ↔ 0 ≤ s ∧
      ∃ F : E → ℂ, LocallyIntegrable F volume ∧
        (∀ φ : 𝓢(E, ℂ), Integrable (fun x : E ↦ (f x : ℂ) * 𝓕 φ x) volume ∧
          ∫ x : E, (f x : ℂ) * 𝓕 φ x = ∫ ξ : E, F ξ * φ ξ) ∧
        (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
          fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F ξ := by exact Iff.rfl

/-- Order nonnegativity extracted from `HasSpectralFracLaplacianL2`. -/
theorem HasSpectralFracLaplacianL2.nonneg {s : ℝ} {f : E → ℝ} {g : Lp ℝ 2 (volume : Measure E)}
    (h : HasSpectralFracLaplacianL2 s f g) : 0 ≤ s := h.1
private theorem ae_eq_of_schwartz_pairing_eq {F₁ F₂ : E → ℂ}
    (hF₁ : LocallyIntegrable F₁ volume) (hF₂ : LocallyIntegrable F₂ volume)
    (heq : ∀ φ : 𝓢(E, ℂ), ∫ ξ : E, F₁ ξ * φ ξ = ∫ ξ : E, F₂ ξ * φ ξ) : F₁ =ᵐ[volume] F₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq hF₁ hF₂ fun ψ hψ hψc ↦ ?_
  set φ : 𝓢(E, ℂ) := (hψc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψ)
  have h1 : (fun ξ : E ↦ ψ ξ • F₁ ξ) = fun ξ : E ↦ F₁ ξ * φ ξ :=
    funext fun ξ ↦ by change ψ ξ • F₁ ξ = F₁ ξ * (ψ ξ : ℂ); rw [Complex.real_smul, mul_comm]
  have h2 : (fun ξ : E ↦ ψ ξ • F₂ ξ) = fun ξ : E ↦ F₂ ξ * φ ξ :=
    funext fun ξ ↦ by change ψ ξ • F₂ ξ = F₂ ξ * (ψ ξ : ℂ); rw [Complex.real_smul, mul_comm]
  rw [h1, h2]; exact heq φ
private theorem integrable_witness_mul_schwartz {s : ℝ} (hs : 0 ≤ s) {F : E → ℂ}
    (hF : LocallyIntegrable F volume) {g : Lp ℝ 2 (volume : Measure E)}
    (hg : (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F ξ) (φ : 𝓢(E, ℂ)) :
    Integrable (fun ξ : E ↦ F ξ * φ ξ) volume := by
  have hin : IntegrableOn (fun ξ : E ↦ F ξ * φ ξ) (closedBall (0 : E) 1) volume :=
    ((hF.integrableOn_isCompact (isCompact_closedBall (0 : E) 1)).continuousOn_smul
      φ.continuous.continuousOn (isCompact_closedBall (0 : E) 1)).congr_fun
        (fun ξ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]) isClosed_closedBall.measurableSet
  have hout : IntegrableOn (fun ξ : E ↦ F ξ * φ ξ) (closedBall (0 : E) 1)ᶜ volume := by
    refine ((Lp.memLp (𝓕 (Complex.ofRealCLM.compLp g))).norm.integrable_mul
      (φ.memLp 2 two_ne_zero volume).norm).integrableOn.mono'
      (hF.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable).restrict ?_
    rw [ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
    filter_upwards [hg] with ξ hξ hξ_out
    have hgt1 : 1 < ‖ξ‖ := by simpa [mem_closedBall_zero_iff] using hξ_out
    dsimp only [Pi.mul_apply]; rw [norm_mul, hξ, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow (by nlinarith [Real.two_le_pi]) (mul_nonneg zero_le_two hs)))
      (norm_nonneg _)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1)]; exact hin.union hout

/-- `HasSpectralFracLaplacianL2` respects almost-everywhere equality in `f`. -/
theorem HasSpectralFracLaplacianL2.congr_ae {s : ℝ} {f₁ f₂ : E → ℝ}
    {g : Lp ℝ 2 (volume : Measure E)} (h : HasSpectralFracLaplacianL2 s f₁ g)
    (hfg : f₁ =ᵐ[volume] f₂) : HasSpectralFracLaplacianL2 s f₂ g := by
  obtain ⟨hs, F, hF_loc, hF_pair, hF_ae⟩ := h
  refine ⟨hs, F, hF_loc, fun φ ↦ ?_, hF_ae⟩
  have hmul_ae : (fun x : E ↦ (f₁ x : ℂ) * 𝓕 φ x) =ᵐ[volume] fun x : E ↦ (f₂ x : ℂ) * 𝓕 φ x :=
    hfg.mono fun x hx ↦ by dsimp only; rw [hx]
  exact ⟨(hF_pair φ).1.congr hmul_ae, (integral_congr_ae hmul_ae.symm).trans (hF_pair φ).2⟩

/-- Uniqueness of the `L²` spectral fractional Laplacian. -/
theorem HasSpectralFracLaplacianL2.unique {s : ℝ} {f : E → ℝ} {g₁ g₂ : Lp ℝ 2 (volume : Measure E)}
    (h₁ : HasSpectralFracLaplacianL2 s f g₁) (h₂ : HasSpectralFracLaplacianL2 s f g₂) :
    g₁ = g₂ := by
  obtain ⟨_, F₁, hF₁_loc, hF₁_pair, hF₁_ae⟩ := h₁
  obtain ⟨_, F₂, hF₂_loc, hF₂_pair, hF₂_ae⟩ := h₂
  have hF_eq : F₁ =ᵐ[volume] F₂ :=
    ae_eq_of_schwartz_pairing_eq hF₁_loc hF₂_loc fun φ ↦ (hF₁_pair φ).2.symm.trans (hF₂_pair φ).2
  have hmid : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F₁ ξ) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F₂ ξ :=
    hF_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ]
  have hcomp_eq : Complex.ofRealCLM.compLp g₁ = Complex.ofRealCLM.compLp g₂ :=
    (Lp.fourierTransformₗᵢ E ℂ).injective (Lp.ext (hF₁_ae.trans (hmid.trans hF₂_ae.symm)))
  refine Lp.ext ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp g₁, Complex.ofRealCLM.coeFn_compLp g₂,
    (congrArg (fun w : Lp ℂ 2 volume ↦ ⇑w) hcomp_eq).eventuallyEq] with x hx1 hx2 hx3
  exact Complex.ofReal_injective ((hx1.symm.trans hx3).trans hx2)

/-- Spectral fractional Laplacian of `0` is `0`. -/
theorem HasSpectralFracLaplacianL2.zero {s : ℝ} (hs : 0 ≤ s) :
    HasSpectralFracLaplacianL2 s (0 : E → ℝ) (0 : Lp ℝ 2 (volume : Measure E)) := by
  refine ⟨hs, 0, locallyIntegrable_zero, fun φ ↦ ⟨by simp, by simp⟩, ?_⟩
  rw [show Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure E)) = 0 from
      map_zero (Complex.ofRealCLM.compLpL 2 (volume : Measure E)),
    show 𝓕 (0 : Lp ℂ 2 (volume : Measure E)) = 0 from map_zero (Lp.fourierTransformₗᵢ E ℂ)]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ; rw [hξ]; simp

/-- Additivity of `HasSpectralFracLaplacianL2`. -/
theorem HasSpectralFracLaplacianL2.add {s : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : Lp ℝ 2 (volume : Measure E)}
    (h₁ : HasSpectralFracLaplacianL2 s f₁ g₁) (h₂ : HasSpectralFracLaplacianL2 s f₂ g₂) :
    HasSpectralFracLaplacianL2 s (f₁ + f₂) (g₁ + g₂) := by
  obtain ⟨hs, F₁, hF₁_loc, hF₁_pair, hF₁_ae⟩ := h₁
  obtain ⟨_, F₂, hF₂_loc, hF₂_pair, hF₂_ae⟩ := h₂
  refine ⟨hs, F₁ + F₂, hF₁_loc.add hF₂_loc, fun φ ↦ ?_, ?_⟩
  · have hi₁ := (hF₁_pair φ).1; have hi₂ := (hF₂_pair φ).1
    have hwi₁ := integrable_witness_mul_schwartz hs hF₁_loc hF₁_ae φ
    have hwi₂ := integrable_witness_mul_schwartz hs hF₂_loc hF₂_ae φ
    refine ⟨(hi₁.add hi₂).congr (.of_forall fun x ↦ by
        dsimp only [Pi.add_apply]; push_cast; ring), ?_⟩
    rw [integral_congr_ae (.of_forall fun x ↦ show ((f₁ + f₂) x : ℂ) * 𝓕 φ x =
          (f₁ x : ℂ) * 𝓕 φ x + (f₂ x : ℂ) * 𝓕 φ x by dsimp only [Pi.add_apply]; push_cast; ring),
      integral_add hi₁ hi₂, (hF₁_pair φ).2, (hF₂_pair φ).2, ← integral_add hwi₁ hwi₂]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only [Pi.add_apply]; ring)
  · rw [show Complex.ofRealCLM.compLp (g₁ + g₂) =
        Complex.ofRealCLM.compLp g₁ + Complex.ofRealCLM.compLp g₂ from
        map_add (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) g₁ g₂,
      FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add (𝓕 (Complex.ofRealCLM.compLp g₁))
        (𝓕 (Complex.ofRealCLM.compLp g₂)), hF₁_ae, hF₂_ae] with ξ h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply, smul_add]

/-- Scalar-multiplication closure of `HasSpectralFracLaplacianL2`. -/
theorem HasSpectralFracLaplacianL2.smul {s : ℝ} (c : ℝ) {f : E → ℝ}
    {g : Lp ℝ 2 (volume : Measure E)} (h : HasSpectralFracLaplacianL2 s f g) :
    HasSpectralFracLaplacianL2 s (c • f) (c • g) := by
  obtain ⟨hs, F, hF_loc, hF_pair, hF_ae⟩ := h
  refine ⟨hs, (c : ℂ) • F, hF_loc.smul (c : ℂ), fun φ ↦ ?_, ?_⟩
  · refine ⟨((hF_pair φ).1.const_mul (c : ℂ)).congr (.of_forall fun x ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring), ?_⟩
    rw [integral_congr_ae (.of_forall fun x ↦ show ((c • f) x : ℂ) * 𝓕 φ x =
          (c : ℂ) * ((f x : ℂ) * 𝓕 φ x) by
            dsimp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring),
      integral_const_mul, (hF_pair φ).2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [mul_assoc])
  · have hc_lp : Complex.ofRealCLM.compLp (c • g) = (c : ℂ) • Complex.ofRealCLM.compLp g :=
      (map_smul (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) c g).trans
        (Complex.coe_smul _ _).symm
    rw [hc_lp, FourierTransform.fourier_smul]
    filter_upwards [Lp.coeFn_smul (c : ℂ) (𝓕 (Complex.ofRealCLM.compLp g)), hF_ae] with ξ h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply, smul_comm]

/-- Negation closure of `HasSpectralFracLaplacianL2`. -/
theorem HasSpectralFracLaplacianL2.neg {s : ℝ} {f : E → ℝ} {g : Lp ℝ 2 (volume : Measure E)}
    (h : HasSpectralFracLaplacianL2 s f g) : HasSpectralFracLaplacianL2 s (-f) (-g) := by
  simpa using h.smul (-1 : ℝ)

/-- Subtraction closure of `HasSpectralFracLaplacianL2`. -/
theorem HasSpectralFracLaplacianL2.sub {s : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : Lp ℝ 2 (volume : Measure E)}
    (h₁ : HasSpectralFracLaplacianL2 s f₁ g₁) (h₂ : HasSpectralFracLaplacianL2 s f₂ g₂) :
    HasSpectralFracLaplacianL2 s (f₁ - f₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
private theorem l2_schwartz_fourier_pairing (v : Lp ℝ 2 (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ (v x : ℂ) * 𝓕 φ x) volume ∧ ∫ x : E, (v x : ℂ) * 𝓕 φ x =
      ∫ ξ : E, (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure E)) ξ * φ ξ := by
  set v_ℂ : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLp v
  have hint_mul : Integrable (fun x : E ↦ (v x : ℂ) * 𝓕 φ x) volume :=
    ((Lp.memLp v_ℂ).integrable_mul ((𝓕 φ).memLp 2 two_ne_zero volume)).congr
      ((Complex.ofRealCLM.coeFn_compLp v).mono fun x hx ↦ by simp [v_ℂ, hx])
  have hdist : ((𝓕 v_ℂ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ =
      ((v_ℂ : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) (𝓕 φ) := by
    rw [← Lp.fourier_toTemperedDistribution_eq v_ℂ, TemperedDistribution.fourier_apply]
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_ofRealCLM_compLp_apply] at hdist
  exact ⟨hint_mul, (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)).trans
    (hdist.symm.trans (integral_congr_ae (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])))⟩

/-- Every `u : RealFracSobolev E (2 * s)` (`0 ≤ s`) satisfies `HasSpectralFracLaplacianL2`. -/
theorem RealFracSobolev.hasSpectralFracLaplacianL2 {s : ℝ} (hs : 0 ≤ s)
    (u : RealFracSobolev E (2 * s)) :
    HasSpectralFracLaplacianL2 s u (RealFracSobolev.fracLapLp hs u) := by
  refine ⟨hs, u.fourierLp, (Lp.memLp u.fourierLp).locallyIntegrable one_le_two,
    fun φ ↦ ?_, RealFracSobolev.fourier_fracLapLp_ae hs u⟩
  rw [RealFracSobolev.fourierLp_def]; exact l2_schwartz_fourier_pairing u.toLp φ

/-- `L²` characterization of `HasSpectralFracLaplacianL2` (`0 ≤ s`). -/
theorem hasSpectralFracLaplacianL2_iff_of_memLp_two {s : ℝ} (hs : 0 ≤ s) {f : E → ℝ}
    (hf₂ : MemLp f 2 volume) (g : Lp ℝ 2 (volume : Measure E)) :
    HasSpectralFracLaplacianL2 s f g ↔ ∃ u : RealFracSobolev E (2 * s),
      u.toLp = hf₂.toLp f ∧ RealFracSobolev.fracLapLp hs u = g := by
  constructor
  · intro hg; obtain ⟨_, F, hF_loc, hF_pair, hF_ae⟩ := id hg
    set v : Lp ℝ 2 (volume : Measure E) := hf₂.toLp f
    set F₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp v)
    have hF_eq : F =ᵐ[volume] F₀ :=
      ae_eq_of_schwartz_pairing_eq hF_loc ((Lp.memLp F₀).locallyIntegrable one_le_two) fun φ ↦
        (hF_pair φ).2.symm.trans <|
          (integral_congr_ae (hf₂.coeFn_toLp.symm.mono fun x hx ↦ by rw [hx])).trans
            (l2_schwartz_fourier_pairing v φ).2
    have hmid : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F ξ) =ᵐ[volume]
        fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F₀ ξ :=
      hF_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ]
    let u : RealFracSobolev E (2 * s) := ⟨v,
      (RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier (mul_nonneg zero_le_two hs) v).mpr
        ((Lp.memLp (𝓕 (Complex.ofRealCLM.compLp g))).ae_eq (hF_ae.trans hmid))⟩
    exact ⟨u, rfl,
      ((RealFracSobolev.hasSpectralFracLaplacianL2 hs u).congr_ae hf₂.coeFn_toLp).unique hg⟩
  · rintro ⟨u, hu_lp, rfl⟩
    exact (RealFracSobolev.hasSpectralFracLaplacianL2 hs u).congr_ae
      ((congrArg (fun w : Lp ℝ 2 volume ↦ ⇑w) hu_lp).eventuallyEq.trans hf₂.coeFn_toLp)
private theorem l1_schwartz_fourier_pairing {f : E → ℝ} (hf : Integrable f volume) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ (f x : ℂ) * 𝓕 φ x) volume ∧
      ∫ x : E, (f x : ℂ) * 𝓕 φ x = ∫ ξ : E, 𝓕 (fun x : E ↦ (f x : ℂ)) ξ * φ ξ := by
  have hf_ℂ : Integrable (fun x : E ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf
  have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
    simp only [innerₗ_apply_apply]; fun_prop
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hf_ℂ
  rw [flip_innerₗ] at hflip
  refine ⟨(hf_ℂ.smul_of_top_right ((𝓕 φ).memLp ⊤ ENNReal.top_ne_zero volume)).congr
    (.of_forall fun _ ↦ by simp [mul_comm]), ?_⟩
  calc ∫ x : E, (f x : ℂ) * 𝓕 φ x = ∫ x : E, 𝓕 φ x • (f x : ℂ) := integral_congr_ae
        (.of_forall fun _ ↦ by simp [SchwartzMap.fourier_coe, smul_eq_mul, mul_comm])
    _ = ∫ ξ : E, φ ξ • 𝓕 (fun x : E ↦ (f x : ℂ)) ξ := hflip
    _ = ∫ ξ : E, 𝓕 (fun x : E ↦ (f x : ℂ)) ξ * φ ξ :=
        integral_congr_ae (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])

/-- For `f ∈ L¹(E; ℝ)` satisfying `HasSpectralFracLaplacianL2 s f g`, the Bochner--Plancherel
transform of `g_ℂ` equals `p ↦ ‖p‖^{2s} • bochnerFourier f_ℂ p` a.e. -/
theorem HasSpectralFracLaplacianL2.bochnerPlancherel_ae_of_integrable {s : ℝ} {f : E → ℝ}
    {g : Lp ℝ 2 (volume : Measure E)} (hf : Integrable f volume)
    (hg : HasSpectralFracLaplacianL2 s f g) :
    (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E))
      =ᵐ[volume] fun p : E ↦ (‖p‖ ^ (2 * s) : ℝ) •
        MeasureTheory.bochnerFourier (fun x : E ↦ (f x : ℂ)) p := by
  obtain ⟨_, F, hF_loc, hF_pair, hF_ae⟩ := hg
  have hf_ℂ : Integrable (fun x : E ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf
  have hF_eq : F =ᵐ[volume] 𝓕 (fun x : E ↦ (f x : ℂ)) :=
    ae_eq_of_schwartz_pairing_eq hF_loc hf_ℂ.continuous_fourier.locallyIntegrable
      fun φ ↦ (hF_pair φ).2.symm.trans (l1_schwartz_fourier_pairing hf φ).2
  have hmid : (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • F ξ) =ᵐ[volume]
      fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) • 𝓕 (fun x : E ↦ (f x : ℂ)) ξ :=
    hF_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ]
  have h2pi_pos : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  have hc : (2 * π)⁻¹ ≠ 0 := inv_ne_zero h2pi_pos.ne'
  filter_upwards [coeFn_bochnerPlancherelEquiv_eq (Complex.ofRealCLM.compLp g),
    (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp (hF_ae.trans hmid)] with p h1 h2
  dsimp only [Function.comp_apply] at h2
  have hscale : |(2 * π)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [abs_of_pos (inv_pos.mpr h2pi_pos), Real.inv_rpow h2pi_pos.le, ← Real.rpow_neg h2pi_pos.le,
      neg_div]
  rw [h1, h2, two_pi_mul_norm_inv_smul, hscale, smul_comm,
    ← MeasureTheory.bochnerFourier_eq_smul_fourier (fun x : E ↦ (f x : ℂ)) p]

private theorem HasSpectralFracLaplacianL2.norm_sq_bochnerPlancherel_ae {s : ℝ} {f : E → ℝ}
    {g : Lp ℝ 2 (volume : Measure E)} (hf : Integrable f volume)
    (hg : HasSpectralFracLaplacianL2 s f g) :
    (fun p : E ↦ ‖(Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp g) :
      Lp ℂ 2 volume) p‖ ^ 2) =ᵐ[volume] fun p : E ↦ ‖p‖ ^ (4 * s) *
        ‖MeasureTheory.bochnerFourier (fun x : E ↦ (f x : ℂ)) p‖ ^ 2 :=
  (hg.bochnerPlancherel_ae_of_integrable hf).mono fun p hp ↦ by
    dsimp only; rw [hp, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _),
      mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p)]
    congr 2; push_cast; ring
private theorem HasSpectralFracLaplacianL2.integrable_rpow_norm_sq_bochnerFourier {s : ℝ}
    {f : E → ℝ} {g : Lp ℝ 2 (volume : Measure E)} (hf : Integrable f volume)
    (hg : HasSpectralFracLaplacianL2 s f g) : Integrable (fun p : E ↦ ‖p‖ ^ (4 * s) *
      ‖MeasureTheory.bochnerFourier (fun x : E ↦ (f x : ℂ)) p‖ ^ 2) volume :=
  ((Lp.memLp (Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLp g))).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top).congr
    ((hg.norm_sq_bochnerPlancherel_ae hf).mono fun _ hp ↦ by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hp)

/-- Plancherel norm-squared formula `‖g‖² = ∫ p, ‖p‖^{4s} ‖bochnerFourier f_ℂ p‖²` for `f ∈ L¹`. -/
theorem HasSpectralFracLaplacianL2.norm_sq_eq_integral_bochnerFourier_of_integrable {s : ℝ}
    {f : E → ℝ} {g : Lp ℝ 2 (volume : Measure E)} (hf : Integrable f volume)
    (hg : HasSpectralFracLaplacianL2 s f g) : ‖g‖ ^ 2 = ∫ p : E, ‖p‖ ^ (4 * s) *
      ‖MeasureTheory.bochnerFourier (fun x : E ↦ (f x : ℂ)) p‖ ^ 2 := by
  rw [← norm_ofReal_compLp g, ← Lp.norm_bochnerPlancherelEquiv (Complex.ofRealCLM.compLp g),
    lp_complex_norm_sq_eq_integral]
  exact integral_congr_ae (hg.norm_sq_bochnerPlancherel_ae hf)
private theorem memLp_ofReal_comp {f : E → ℝ} (hf₂ : MemLp f 2 (volume : Measure E)) :
    ∃ hf₂_ℂ : MemLp (fun x : E ↦ (f x : ℂ)) 2 volume,
      Complex.ofRealCLM.compLp (hf₂.toLp f) = hf₂_ℂ.toLp (fun x : E ↦ (f x : ℂ)) := by
  have hf₂_ℂ : MemLp (fun x : E ↦ (f x : ℂ)) 2 volume :=
    (Lp.memLp (Complex.ofRealCLM.compLp (hf₂.toLp f))).ae_eq <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp] with x h1 h2
      rw [h1, h2]; rfl
  refine ⟨hf₂_ℂ, Lp.ext ?_⟩
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp,
    hf₂_ℂ.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3]; rfl

private theorem memLp_two_of_integrable_and_memLp_bochnerFourier {s : ℝ} (hs : 0 ≤ s) {f : E → ℝ}
    (hf : Integrable f volume) (hmem : MemLp (fun p : E ↦ (‖p‖ ^ (2 * s) : ℝ) •
      MeasureTheory.bochnerFourier (fun x : E ↦ (f x : ℂ)) p) 2 volume) : MemLp f 2 volume := by
  set f_ℂ : E → ℂ := fun x ↦ (f x : ℂ)
  have hf_ℂ : Integrable f_ℂ volume := Complex.ofRealCLM.integrable_comp hf
  have h2pi_pos : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  have hBF_cont : Continuous (MeasureTheory.bochnerFourier f_ℂ) := by
    rw [show MeasureTheory.bochnerFourier f_ℂ = fun p : E ↦
        ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) • 𝓕 f_ℂ ((2 * π)⁻¹ • p) from
      funext (MeasureTheory.bochnerFourier_eq_smul_fourier f_ℂ)]
    exact (hf_ℂ.continuous_fourier.comp (continuous_id.const_smul (2 * π)⁻¹)).const_smul
      ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hint_sq : Integrable (fun p : E ↦ ‖MeasureTheory.bochnerFourier f_ℂ p‖ ^ 2) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
    refine IntegrableOn.union
      ((hBF_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)
        |>.mono_set ball_subset_closedBall) ?_
    have hdom : Integrable (fun p : E ↦
        ‖(‖p‖ ^ (2 * s) : ℝ) • MeasureTheory.bochnerFourier f_ℂ p‖ ^ 2) volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    refine hdom.integrableOn.mono' (hBF_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' isOpen_ball.measurableSet.compl]; refine .of_forall fun p hp ↦ ?_
    have hp1 : 1 ≤ ‖p‖ := by simpa [mem_ball_zero_iff] using hp
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _), mul_pow,
      ← Real.rpow_natCast (‖p‖ ^ (2 * s)) 2, ← Real.rpow_mul (norm_nonneg p)]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hp1 (by positivity))
  have hmem_BF : MemLp (MeasureTheory.bochnerFourier f_ℂ) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hBF_cont.aestronglyMeasurable).mpr hint_sq
  have hmem_four : MemLp (𝓕 f_ℂ) 2 volume := by
    refine (hmem_BF.unitaryDilate h2pi_pos.ne').congr_norm
      hf_ℂ.continuous_fourier.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [MeasureTheory.bochnerFourier_eq_smul_fourier, inv_smul_smul₀ h2pi_pos.ne' ξ, ← mul_smul,
      abs_two_pi_rpow_mul_neg, one_smul]
  set w : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ (hmem_four.toLp (𝓕 f_ℂ))
  have hw_ae : (⇑w : E → ℂ) =ᵐ[volume] f_ℂ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq w hf_ℂ.locallyIntegrable fun φ ↦ ?_
    calc (w : 𝓢'(E, ℂ)) φ = ((hmem_four.toLp (𝓕 f_ℂ)) : 𝓢'(E, ℂ)) (𝓕⁻ φ) := by
          rw [show (w : 𝓢'(E, ℂ)) = 𝓕⁻ ((hmem_four.toLp (𝓕 f_ℂ)) : 𝓢'(E, ℂ)) from
            (Lp.fourierInv_toTemperedDistribution_eq _).symm, TemperedDistribution.fourierInv_apply]
      _ = ∫ ξ : E, 𝓕 f_ℂ ξ * (𝓕⁻ φ) ξ := by
          rw [Lp.toTemperedDistribution_apply]
          exact integral_congr_ae (hmem_four.coeFn_toLp.mono fun ξ hξ ↦ by
            dsimp only; rw [hξ, smul_eq_mul, mul_comm])
      _ = ∫ x : E, (f x : ℂ) * 𝓕 (𝓕⁻ φ) x := (l1_schwartz_fourier_pairing hf (𝓕⁻ φ)).2.symm
      _ = ∫ x : E, φ x • f_ℂ x := by
          rw [FourierTransform.fourier_fourierInv_eq]
          exact integral_congr_ae (.of_forall fun _ ↦ by simp [f_ℂ, smul_eq_mul, mul_comm])
  have hmem_fℂ : MemLp f_ℂ 2 volume := (Lp.memLp w).ae_eq hw_ae
  refine (Lp.memLp (Complex.reCLM.compLp (hmem_fℂ.toLp f_ℂ))).ae_eq ?_
  filter_upwards [Complex.reCLM.coeFn_compLp (hmem_fℂ.toLp f_ℂ), hmem_fℂ.coeFn_toLp] with x h1 h2
  rw [h1, h2]; simp [f_ℂ]

/-- `L¹` Bochner--Fourier characterization of `HasSpectralFracLaplacianL2` (`0 ≤ s`). -/
theorem hasSpectralFracLaplacianL2_iff_memLp_bochnerFourier_of_integrable {s : ℝ} (hs : 0 ≤ s)
    {f : E → ℝ} (hf : Integrable f volume) :
    (∃ g : Lp ℝ 2 (volume : Measure E), HasSpectralFracLaplacianL2 s f g) ↔ MemLp (fun p : E ↦
      (‖p‖ ^ (2 * s) : ℝ) • MeasureTheory.bochnerFourier (fun x : E ↦ (f x : ℂ)) p) 2 volume := by
  constructor
  · rintro ⟨g, hg⟩; exact (Lp.memLp _).ae_eq (hg.bochnerPlancherel_ae_of_integrable hf)
  · intro hmem
    have hf₂ : MemLp f 2 volume := memLp_two_of_integrable_and_memLp_bochnerFourier hs hf hmem
    obtain ⟨hf₂_ℂ, heq_lp⟩ := memLp_ofReal_comp hf₂
    have h2pi_pos : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
    have hmem_sob : TemperedDistribution.MemSobolev (2 * s) 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hf₂.toLp f))) := by
      rw [RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier (mul_nonneg zero_le_two hs),
        heq_lp]; refine (hmem.unitaryDilate h2pi_pos.ne').ae_eq ?_
      have hf_ℂ : Integrable (fun x : E ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf
      filter_upwards [hf_ℂ.coeFn_fourier_toLp hf₂_ℂ] with ξ hξ
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le, MeasureTheory.bochnerFourier_eq_smul_fourier,
        inv_smul_smul₀ h2pi_pos.ne' ξ, smul_comm ((2 * π * ‖ξ‖) ^ (2 * s)), ← mul_smul,
        abs_two_pi_rpow_mul_neg, one_smul, ← hξ]
    let u : RealFracSobolev E (2 * s) := ⟨hf₂.toLp f, hmem_sob⟩
    exact ⟨RealFracSobolev.fracLapLp hs u,
      (RealFracSobolev.hasSpectralFracLaplacianL2 hs u).congr_ae hf₂.coeFn_toLp⟩

/-- **Frequency-splitting regularity bridge (`L¹ ∩ Ḣ^{2s} ⊆ L²`)**. -/
theorem HasSpectralFracLaplacianL2.memLp_two_of_integrable {s : ℝ} {f : E → ℝ}
    {g : Lp ℝ 2 (volume : Measure E)} (hf : Integrable f volume)
    (hg : HasSpectralFracLaplacianL2 s f g) : MemLp f 2 volume :=
  memLp_two_of_integrable_and_memLp_bochnerFourier hg.nonneg hf
    ((Lp.memLp _).ae_eq (hg.bochnerPlancherel_ae_of_integrable hf))

/-- **Frequency-splitting regularity bridge (`L¹ ∩ Ḣ^{2s} ⊆ H^{2s}`)** with uniqueness. -/
theorem HasSpectralFracLaplacianL2.existsUnique_realFracSobolev_of_integrable {s : ℝ} {f : E → ℝ}
    {g : Lp ℝ 2 (volume : Measure E)} (hf : Integrable f volume)
    (hg : HasSpectralFracLaplacianL2 s f g) : ∃! u : RealFracSobolev E (2 * s),
      u.toLp = (hg.memLp_two_of_integrable hf).toLp f ∧
        RealFracSobolev.fracLapLp hg.nonneg u = g := by
  obtain ⟨u, hu_lp, hu_fl⟩ :=
    (hasSpectralFracLaplacianL2_iff_of_memLp_two hg.nonneg (hg.memLp_two_of_integrable hf) g).mp hg
  exact ⟨u, ⟨hu_lp, hu_fl⟩, fun u' ⟨hu'_lp, _⟩ ↦
    RealFracSobolev.toLp_injective (hu'_lp.trans hu_lp.symm)⟩

/-- **Quantitative frequency-splitting `L²` bound** (`R > 0`). -/
theorem HasSpectralFracLaplacianL2.norm_toLp_sq_le_of_integrable {s : ℝ} {f : E → ℝ}
    {g : Lp ℝ 2 (volume : Measure E)} (hf : Integrable f volume)
    (hg : HasSpectralFracLaplacianL2 s f g) {R : ℝ} (hR : 0 < R) :
    ‖(hg.memLp_two_of_integrable hf).toLp f‖ ^ 2 ≤
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) * (volume (ball (0 : E) R)).toReal *
        (∫ x : E, |f x|) ^ 2 + R ^ (-(4 * s)) * ‖g‖ ^ 2 := by
  have hs : 0 ≤ s := hg.nonneg; have h2pi_pos : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  set hf₂ : MemLp f 2 volume := hg.memLp_two_of_integrable hf
  set f_ℂ : E → ℂ := fun x ↦ (f x : ℂ)
  have hf_ℂ : Integrable f_ℂ volume := Complex.ofRealCLM.integrable_comp hf
  obtain ⟨hf₂_ℂ, heq_lp⟩ := memLp_ofReal_comp hf₂
  set BF : E → ℂ := MeasureTheory.bochnerFourier f_ℂ
  have hnorm_eq : ‖hf₂.toLp f‖ ^ 2 = ∫ p : E, ‖BF p‖ ^ 2 := by
    rw [← norm_ofReal_compLp, heq_lp, lp_complex_norm_sq_eq_integral]
    exact (integral_congr_ae (hf₂_ℂ.coeFn_toLp.mono fun x hx ↦ by rw [hx])).trans
      (hf_ℂ.integral_norm_sq_bochnerFourier_eq hf₂_ℂ).symm
  have hint_BF_sq : Integrable (fun p : E ↦ ‖BF p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (hf_ℂ.memLp_bochnerFourier_two hf₂_ℂ).aestronglyMeasurable).mp
      (hf_ℂ.memLp_bochnerFourier_two hf₂_ℂ)
  have hint_high := hg.integrable_rpow_norm_sq_bochnerFourier hf
  have hsplit : ∫ p : E, ‖BF p‖ ^ 2 =
      (∫ p in ball (0 : E) R, ‖BF p‖ ^ 2) + ∫ p in (ball (0 : E) R)ᶜ, ‖BF p‖ ^ 2 := by
    rw [← setIntegral_union disjoint_compl_right isOpen_ball.measurableSet.compl
      hint_BF_sq.integrableOn hint_BF_sq.integrableOn, union_compl_self, Measure.restrict_univ]
  set M : ℝ := (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) * (∫ x : E, |f x|) ^ 2
  have hlow : ∫ p in ball (0 : E) R, ‖BF p‖ ^ 2 ≤ (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) *
      (volume (ball (0 : E) R)).toReal * (∫ x : E, |f x|) ^ 2 := by
    refine (setIntegral_mono_on hint_BF_sq.integrableOn
      (integrableOn_const (C := M) measure_ball_lt_top.ne) isOpen_ball.measurableSet
      fun p _ ↦ ?_).trans_eq (by
        rw [setIntegral_const, smul_eq_mul]; dsimp only [Measure.real, M]; ring)
    have hb : ‖BF p‖ ≤ (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ x : E, |f x| := by
      dsimp only [BF]; rw [MeasureTheory.bochnerFourier_eq_smul_fourier, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _)]; gcongr
      exact (Real.norm_fourier_le_integral_norm f_ℂ _).trans_eq
        (integral_congr_ae (.of_forall fun x ↦ Complex.norm_real (f x)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hrpow_sq : ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ 2 =
        (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]; congr 1; push_cast; ring
    rwa [mul_pow, hrpow_sq] at hsq
  have hhigh : ∫ p in (ball (0 : E) R)ᶜ, ‖BF p‖ ^ 2 ≤ R ^ (-(4 * s)) * ‖g‖ ^ 2 := by
    refine ((setIntegral_mono_on hint_BF_sq.integrableOn
      (hint_high.const_mul (R ^ (-(4 * s)))).integrableOn isOpen_ball.measurableSet.compl
      fun p hp ↦ ?_).trans (setIntegral_le_integral (hint_high.const_mul (R ^ (-(4 * s))))
        (.of_forall fun _ ↦ by positivity))).trans_eq
      (by rw [integral_const_mul, ← hg.norm_sq_eq_integral_bochnerFourier_of_integrable hf])
    have hpR : R ≤ ‖p‖ := by simpa [mem_ball_zero_iff] using hp
    have hR_le : R ^ (4 * s) ≤ ‖p‖ ^ (4 * s) := Real.rpow_le_rpow hR.le hpR (by positivity)
    have h1_le : 1 ≤ R ^ (-(4 * s)) * ‖p‖ ^ (4 * s) := by
      have : R ^ (-(4 * s)) * R ^ (4 * s) = 1 := by
        rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
      nlinarith [Real.rpow_pos_of_pos hR (-(4 * s))]
    dsimp only [BF]; nlinarith [sq_nonneg ‖MeasureTheory.bochnerFourier f_ℂ p‖]
  rw [hnorm_eq, hsplit]; exact add_le_add hlow hhigh
end GeneralSpectralFracLaplacian

namespace RealFracSobolev
section SupercriticalEmbedding
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Explicit Fourier supremum-embedding constant `√(∫ ξ, (1 + (2π‖ξ‖)^{2s})⁻¹)`. -/
def sobolevSupConst (s : ℝ) : ℝ := Real.sqrt (∫ ξ : E, (1 + (2 * π * ‖ξ‖) ^ (2 * s))⁻¹)

/-- Definitional formula for `RealFracSobolev.sobolevSupConst`. -/
theorem sobolevSupConst_def (s : ℝ) :
    sobolevSupConst E s = Real.sqrt (∫ ξ : E, (1 + (2 * π * ‖ξ‖) ^ (2 * s))⁻¹) := by rfl
private abbrev homWeight (s : ℝ) (ξ : E) : ℝ := 1 + (2 * π * ‖ξ‖) ^ (2 * s)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem homWeight_pos (s : ℝ) (ξ : E) : 0 < homWeight s ξ := by
  have : 0 ≤ (2 * π * ‖ξ‖) ^ (2 * s) := Real.rpow_nonneg (by positivity) _
  dsimp only [homWeight]; linarith
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_homWeight {s : ℝ} (hs0 : 0 ≤ s) : Continuous (homWeight s : E → ℝ) :=
  continuous_const.add ((continuous_const.mul continuous_norm).rpow_const
    fun _ ↦ Or.inr (mul_nonneg zero_le_two hs0))
private theorem one_add_sq_rpow_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (1 + r ^ 2) ^ s ≤ 2 ^ s * (1 + (2 * π * r) ^ (2 * s)) := by
  have hrpow_nn : 0 ≤ (2 * π * r) ^ (2 * s) := Real.rpow_nonneg (by positivity) (2 * s)
  by_cases h1 : r ^ 2 ≤ 1
  · exact (Real.rpow_le_rpow (by positivity) (by linarith) hs).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  · push Not at h1
    have hr_le : r ^ (2 * s) ≤ (2 * π * r) ^ (2 * s) :=
      Real.rpow_le_rpow hr (by nlinarith [Real.two_le_pi]) (mul_nonneg zero_le_two hs)
    calc (1 + r ^ 2) ^ s ≤ (2 * r ^ 2) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ = 2 ^ s * r ^ (2 * s) := by
          rw [Real.mul_rpow zero_le_two (sq_nonneg r), ← Real.rpow_natCast, ← Real.rpow_mul hr,
            Nat.cast_ofNat]
      _ ≤ 2 ^ s * (1 + (2 * π * r) ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left (hr_le.trans (by linarith)) (Real.rpow_nonneg zero_le_two s)

section SupercriticalAPI
variable {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
include hs

/-- In the supercritical regime `dim E < 2 * s`, `ξ ↦ (1 + (2π‖ξ‖)^{2s})⁻¹` is integrable. -/
theorem integrable_inv_one_add_rpow_two_pi_norm :
    Integrable (fun ξ : E ↦ (1 + (2 * π * ‖ξ‖) ^ (2 * s))⁻¹) volume := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hcont : Continuous (fun ξ : E ↦ (homWeight s ξ)⁻¹) :=
    (continuous_homWeight hs0).inv₀ fun ξ ↦ (homWeight_pos s ξ).ne'
  refine ((integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E)) hs).const_mul
    ((2 : ℝ) ^ s)).mono' hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hjb_pos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (homWeight_pos s ξ).le), show -(2 * s) / 2 = -s by ring,
    Real.rpow_neg hjb_pos.le, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (homWeight_pos s ξ) (Real.rpow_pos_of_pos hjb_pos s), one_mul]
  exact one_add_sq_rpow_le (norm_nonneg ξ) hs0

/-- In the supercritical regime `dim E < 2 * s`, `0 < sobolevSupConst E s`. -/
theorem sobolevSupConst_pos : 0 < sobolevSupConst E s := by
  rw [sobolevSupConst_def, Real.sqrt_pos]
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine integral_pos_of_ball_lower_bound (m := (1 + (2 * π) ^ (2 * s))⁻¹)
    (integrable_inv_one_add_rpow_two_pi_norm hs)
    (fun ξ ↦ inv_nonneg.mpr (homWeight_pos s ξ).le) (0 : E) zero_lt_one
    (inv_pos.mpr (by linarith [Real.rpow_nonneg (mul_pos zero_lt_two Real.pi_pos).le (2 * s)]))
    fun ξ hξ ↦ inv_anti₀ (homWeight_pos s ξ) ?_
  have hle : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π) ^ (2 * s) :=
    Real.rpow_le_rpow (mul_nonneg (mul_pos zero_lt_two Real.pi_pos).le (norm_nonneg ξ))
      (by nlinarith [Real.pi_pos, (mem_ball_zero_iff.mp hξ).le]) (mul_nonneg zero_le_two hs0)
  linarith
private theorem memLp_sqrt_weight_pair (u : RealFracSobolev E s) :
    MemLp (fun ξ : E ↦ (Real.sqrt (homWeight s ξ))⁻¹) 2 volume ∧
      MemLp (fun ξ : E ↦ Real.sqrt (homWeight s ξ) * ‖u.fourierLp ξ‖) 2 volume ∧
      Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2) volume ∧
      Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hw_cont : Continuous (fun ξ : E ↦ Real.sqrt (homWeight s ξ)) :=
    Real.continuous_sqrt.comp (continuous_homWeight hs0)
  have hw_inv : MemLp (fun ξ : E ↦ (Real.sqrt (homWeight s ξ))⁻¹) 2 volume := by
    have hc_inv : Continuous (fun ξ : E ↦ (Real.sqrt (homWeight s ξ))⁻¹) :=
      hw_cont.inv₀ fun ξ ↦ (Real.sqrt_pos.mpr (homWeight_pos s ξ)).ne'
    refine (memLp_two_iff_integrable_sq_norm hc_inv.aestronglyMeasurable).mpr <|
      (integrable_inv_one_add_rpow_two_pi_norm hs).congr (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (homWeight_pos s ξ).le]
  have hint1 : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hint2 : Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2) volume := by
    refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr ?_
    filter_upwards [weightedFourier_ae hs0 u] with ξ hξ
    rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]; congr 2; ring
  have hw_u : MemLp (fun ξ : E ↦ Real.sqrt (homWeight s ξ) * ‖u.fourierLp ξ‖) 2 volume := by
    have hm : AEStronglyMeasurable
        (fun ξ : E ↦ Real.sqrt (homWeight s ξ) * ‖u.fourierLp ξ‖) volume :=
      hw_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u.fourierLp).norm
    refine (memLp_two_iff_integrable_sq_norm hm).mpr
      ((hint1.add hint2).congr (.of_forall fun ξ ↦ ?_))
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (homWeight_pos s ξ).le]; dsimp only [homWeight]; ring
  exact ⟨hw_inv, hw_u, hint2, hint1⟩

/-- In the supercritical regime `dim E < 2 * s`, `u.fourierLp` is globally integrable. -/
theorem integrable_fourierLp (u : RealFracSobolev E s) : Integrable u.fourierLp volume := by
  obtain ⟨hw_inv, hw_u, _, _⟩ := memLp_sqrt_weight_pair hs u
  refine (hw_inv.integrable_mul hw_u).mono (Lp.aestronglyMeasurable u.fourierLp)
    (.of_forall fun ξ ↦ ?_); dsimp only [Pi.mul_apply]
  have hw_pos : 0 < Real.sqrt (homWeight s ξ) := Real.sqrt_pos.mpr (homWeight_pos s ξ)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hw_pos.le)
    (mul_nonneg hw_pos.le (norm_nonneg _))), ← mul_assoc, inv_mul_cancel₀ hw_pos.ne', one_mul]

/-- Quantitative `L¹` Fourier bound: `∫ ξ, ‖u.fourierLp ξ‖ ≤ sobolevSupConst E s * ‖u‖`. -/
theorem integral_norm_fourierLp_le (u : RealFracSobolev E s) :
    ∫ ξ : E, ‖u.fourierLp ξ‖ ≤ sobolevSupConst E s * ‖u‖ := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨hw_inv, hw_u, hint2, hint1⟩ := memLp_sqrt_weight_pair hs u
  set A : Lp ℝ 2 (volume : Measure E) := hw_inv.toLp _
  set B : Lp ℝ 2 (volume : Measure E) := hw_u.toLp _
  have hw_pos : ∀ ξ : E, 0 < Real.sqrt (homWeight s ξ) := fun ξ ↦
    Real.sqrt_pos.mpr (homWeight_pos s ξ)
  have hinner_eq : ⟪A, B⟫_ℝ = ∫ ξ : E, ‖u.fourierLp ξ‖ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hw_inv.coeFn_toLp, hw_u.coeFn_toLp] with ξ h1 h2
    change ⟪A ξ, B ξ⟫_ℝ = ‖u.fourierLp ξ‖
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (hw_pos ξ).ne', one_mul]
  have hnormA : ‖A‖ = sobolevSupConst E s := by
    refine (sq_eq_sq₀ (norm_nonneg _) (sobolevSupConst_pos hs).le).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, sobolevSupConst_def,
      Real.sq_sqrt (integral_nonneg fun ξ ↦ inv_nonneg.mpr (homWeight_pos s ξ).le)]
    refine integral_congr_ae (hw_inv.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    change ⟪A ξ, A ξ⟫_ℝ = (homWeight s ξ)⁻¹
    rw [RCLike.inner_apply, conj_trivial, hξ, ← sq, inv_pow, Real.sq_sqrt (homWeight_pos s ξ).le]
  have hnormB : ‖B‖ = ‖u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, norm_sq_eq, fracSeminormSq_eq_integral hs0,
      ← norm_fourierLp u, lp_complex_norm_sq_eq_integral, ← integral_add hint2 hint1]
    refine integral_congr_ae (hw_u.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    change ⟪B ξ, B ξ⟫_ℝ = (2 * π * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 + ‖u.fourierLp ξ‖ ^ 2
    rw [RCLike.inner_apply, conj_trivial, hξ, ← sq, mul_pow, Real.sq_sqrt (homWeight_pos s ξ).le]
    dsimp only [homWeight]; ring
  rw [← hinner_eq, ← hnormA, ← hnormB]; exact real_inner_le_norm A B
private def toZeroAtInftyFun (u : RealFracSobolev E s) : C₀(E, ℝ) where
  toFun x := (𝓕⁻ (u.fourierLp : E → ℂ) x).re
  continuous_toFun := Complex.continuous_re.comp (integrable_fourierLp hs u).continuous_fourierInv
  zero_at_infty' := by
    have h0 : Tendsto (𝓕⁻ (u.fourierLp : E → ℂ)) (cocompact E) (𝓝 0) :=
      Real.fourierInv_eq_fourier_comp_neg (u.fourierLp : E → ℂ) ▸
        tendsto_integral_exp_inner_smul_cocompact _
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h0
private theorem toZeroAtInftyFun_ae_eq (u : RealFracSobolev E s) :
    (toZeroAtInftyFun hs u : E → ℝ) =ᵐ[volume] u.toLp := by
  have hm1 : MemLp (u.fourierLp : E → ℂ) 1 volume :=
    memLp_one_iff_integrable.mpr (integrable_fourierLp hs u)
  set v : Lp ℂ 1 (volume : Measure E) := hm1.toLp (u.fourierLp : E → ℂ)
  have hfour_eq : 𝓕 ((Complex.ofRealCLM.compLp u.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (v : 𝓢'(E, ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq, ← fourierLp_def]; ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hm1.coeFn_toLp.symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hinv_eq : ∀ x : E, 𝓕⁻ (v : E → ℂ) x = 𝓕⁻ (u.fourierLp : E → ℂ) x := fun x ↦ by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hm1.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hfour_eq,
    Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx1 hx2
  change (𝓕⁻ (u.fourierLp : E → ℂ) x).re = u.toLp x
  rw [← hinv_eq x, ← hx1, hx2, Complex.ofRealCLM_apply, Complex.ofReal_re]
private theorem abs_toZeroAtInftyFun_le (u : RealFracSobolev E s) (x : E) :
    |toZeroAtInftyFun hs u x| ≤ sobolevSupConst E s * ‖u‖ := by
  change |(𝓕⁻ (u.fourierLp : E → ℂ) x).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_; rw [Real.fourierInv_eq_fourier_comp_neg]
  refine (Real.norm_fourier_le_integral_norm _ x).trans ?_
  rw [integral_neg_eq_self (fun ξ : E ↦ ‖(u.fourierLp : E → ℂ) ξ‖)]
  exact integral_norm_fourierLp_le hs u

/-- Continuous real-linear supercritical Sobolev embedding `RealFracSobolev E s →L[ℝ] C₀(E, ℝ)`. -/
def toZeroAtInftyCLM : RealFracSobolev E s →L[ℝ] C₀(E, ℝ) :=
  LinearMap.mkContinuous
    { toFun := toZeroAtInftyFun hs
      map_add' u v := ZeroAtInftyContinuousMap.ext <| congrFun <|
        (Continuous.ae_eq_iff_eq (volume : Measure E)
          (map_continuous _) (map_continuous _)).mp <| by
          filter_upwards [toZeroAtInftyFun_ae_eq hs (u + v), toZeroAtInftyFun_ae_eq hs u,
            toZeroAtInftyFun_ae_eq hs v, Lp.coeFn_add u.toLp v.toLp] with x h1 h2 h3 h4
          rw [h1, toLp_add, h4, Pi.add_apply, ← h2, ← h3, add_apply]
      map_smul' c u := ZeroAtInftyContinuousMap.ext <| congrFun <|
        (Continuous.ae_eq_iff_eq (volume : Measure E)
          (map_continuous _) (map_continuous _)).mp <| by
          filter_upwards [toZeroAtInftyFun_ae_eq hs (c • u), toZeroAtInftyFun_ae_eq hs u,
            Lp.coeFn_smul c u.toLp] with x h1 h2 h3
          rw [h1, toLp_smul, h3, Pi.smul_apply, ← h2, RingHom.id_apply, smul_apply] }
    (sobolevSupConst E s) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le
        (mul_nonneg (sobolevSupConst_pos hs).le (norm_nonneg u))).mpr fun x ↦ by
          simpa [Real.norm_eq_abs] using abs_toZeroAtInftyFun_le hs u x

/-- Pointwise formula for `toZeroAtInftyCLM`. -/
theorem toZeroAtInftyCLM_apply_apply (u : RealFracSobolev E s) (x : E) :
    toZeroAtInftyCLM hs u x = (𝓕⁻ (u.fourierLp : E → ℂ) x).re := by rfl

/-- Almost-everywhere agreement of `toZeroAtInftyCLM hs u` with `u.toLp`. -/
theorem toZeroAtInftyCLM_ae_eq (u : RealFracSobolev E s) :
    (toZeroAtInftyCLM hs u : E → ℝ) =ᵐ[volume] u.toLp := toZeroAtInftyFun_ae_eq hs u

/-- Uniqueness characterization of the `C₀(E, ℝ)` representative `toZeroAtInftyCLM hs u`. -/
theorem toZeroAtInftyCLM_eq_iff (u : RealFracSobolev E s) (g : C₀(E, ℝ)) :
    toZeroAtInftyCLM hs u = g ↔ (g : E → ℝ) =ᵐ[volume] u.toLp :=
  ⟨fun h ↦ h ▸ toZeroAtInftyCLM_ae_eq hs u, fun hg ↦
    ZeroAtInftyContinuousMap.ext <| congrFun <|
      (Continuous.ae_eq_iff_eq (volume : Measure E) (map_continuous _) g.continuous).mp
        ((toZeroAtInftyCLM_ae_eq hs u).trans hg.symm)⟩

/-- Injectivity of `toZeroAtInftyCLM`. -/
theorem toZeroAtInftyCLM_injective : Function.Injective (toZeroAtInftyCLM (E := E) hs) :=
  fun u v huv ↦ toLp_injective <| Lp.ext <| (toZeroAtInftyCLM_ae_eq hs u).symm.trans
    (huv ▸ toZeroAtInftyCLM_ae_eq hs v)

/-- Pointwise supremum bound: `|toZeroAtInftyCLM hs u x| ≤ sobolevSupConst E s * ‖u‖`. -/
theorem abs_toZeroAtInftyCLM_apply_le (u : RealFracSobolev E s) (x : E) :
    |toZeroAtInftyCLM hs u x| ≤ sobolevSupConst E s * ‖u‖ := abs_toZeroAtInftyFun_le hs u x

/-- Operator norm bound: `‖toZeroAtInftyCLM hs‖ ≤ sobolevSupConst E s`. -/
theorem norm_toZeroAtInftyCLM_le : ‖toZeroAtInftyCLM (E := E) hs‖ ≤ sobolevSupConst E s :=
  LinearMap.mkContinuous_norm_le _ (sobolevSupConst_pos hs).le _

/-- Almost-everywhere pointwise `L^∞` bound: `∀ᵐ x, |u x| ≤ sobolevSupConst E s * ‖u‖`. -/
theorem ae_abs_le_sobolevSupConst_mul_norm (u : RealFracSobolev E s) :
    ∀ᵐ x : E ∂volume, |u x| ≤ sobolevSupConst E s * ‖u‖ := by
  filter_upwards [toZeroAtInftyCLM_ae_eq hs u] with x hx
  rw [coe_apply, ← hx]; exact abs_toZeroAtInftyCLM_apply_le hs u x

/-- Essential-supremum `L^∞` bound on `u.toLp`. -/
theorem eLpNorm_toLp_top_le (u : RealFracSobolev E s) :
    eLpNorm u.toLp ⊤ (volume : Measure E) ≤ ENNReal.ofReal (sobolevSupConst E s * ‖u‖) := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u.toLp)]; refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_abs_le_sobolevSupConst_mul_norm hs u] with x hx
  rwa [Real.norm_eq_abs, ← coe_apply]

end SupercriticalAPI
end SupercriticalEmbedding
end RealFracSobolev
end TauCeti

namespace MeasureTheory

/-- **Multidimensional Gaussian Bochner--Fourier transform**: for `a > 0`,
`bochnerFourier (x ↦ exp(-a ‖x‖²)) p = (2a)^{-(dim E)/2} • exp(-‖p‖² / (4a))`. -/
theorem bochnerFourier_gaussian_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {a : ℝ}
    (ha : 0 < a) (p : E) :
    MeasureTheory.bochnerFourier (fun x : E ↦ (Real.exp (-(a * ‖x‖ ^ 2)) : ℂ)) p =
      ((2 * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (Real.exp (-(‖p‖ ^ 2 / (4 * a))) : ℂ) := by
  set d : ℕ := Module.finrank ℝ E; have h2pi_pos : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  rw [MeasureTheory.bochnerFourier_eq_smul_fourier]
  have hfn : (fun x : E ↦ (Real.exp (-(a * ‖x‖ ^ 2)) : ℂ)) =
      fun x : E ↦ Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [hfn, fourier_gaussian_innerProductSpace (b := (a : ℂ)) (by simpa using ha) ((2 * π)⁻¹ • p)]
  have hpow : ((π : ℂ) / (a : ℂ)) ^ ((d : ℂ) / 2) = (((π / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have hexp : Complex.exp (-(π : ℂ) ^ 2 * (‖(2 * π)⁻¹ • p‖ : ℂ) ^ 2 / (a : ℂ)) =
      (Real.exp (-(‖p‖ ^ 2 / (4 * a))) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le), Complex.ofReal_exp]
    congr 1; push_cast; field_simp [Real.pi_ne_zero, ha.ne']; ring
  rw [hpow, hexp, ← Complex.real_smul, smul_smul]; congr 1
  have h1 : (2 * π) ^ (-(d : ℝ) / 2) = ((2 * π)⁻¹) ^ ((d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg h2pi_pos.le, ← Real.inv_rpow h2pi_pos.le]
  have h2 : (2 * a) ^ (-(d : ℝ) / 2) = ((2 * a)⁻¹) ^ ((d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  change (2 * π) ^ (-(d : ℝ) / 2) * (π / a) ^ ((d : ℝ) / 2) = (2 * a) ^ (-(d : ℝ) / 2)
  rw [h1, h2, ← Real.mul_rpow (by positivity) (by positivity)]; congr 1
  field_simp [Real.pi_ne_zero, ha.ne']
end MeasureTheory

namespace TauCeti
section GaussianWitnessAndSharpness
private theorem norm_schwartz_gaussian_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : ℝ} (ha : 0 < a) (x : E) :
    ‖SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha) x‖ =
      Real.exp (-(a * ‖x‖ ^ 2)) := by
  rw [SchwartzMap.gaussian_apply, Complex.norm_exp]; congr 1; simp [← Complex.ofReal_pow]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `a > 0`, the real Gaussian `x ↦ exp(-a ‖x‖²)` is Lebesgue integrable on `E`. -/
theorem integrable_gaussian_innerProductSpace {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) volume :=
  (SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)).integrable.norm.congr
    (.of_forall (norm_schwartz_gaussian_eq ha))

/-- For `a > 0`, the real Gaussian `x ↦ exp(-a ‖x‖²)` belongs to `L²(E; ℝ)`. -/
theorem memLp_two_gaussian_innerProductSpace {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) 2 volume :=
  ((SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)).memLp 2 two_ne_zero)
    |>.norm.ae_eq (.of_forall (norm_schwartz_gaussian_eq ha))

/-- For `a > 0`, the first moment `x ↦ ‖x‖ * |exp(-a ‖x‖²)|` is Lebesgue integrable on `E`. -/
theorem integrable_norm_mul_gaussian_innerProductSpace {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ ‖x‖ * |Real.exp (-(a * ‖x‖ ^ 2))|) volume :=
  ((SchwartzMap.gaussian (V := E) (b := (a : ℂ)) (by simpa using ha)).integrable_pow_mul
    volume 1).congr (.of_forall fun x ↦ by
      dsimp only; rw [pow_one, norm_schwartz_gaussian_eq ha, abs_of_pos (Real.exp_pos _)])
private theorem memLp_rpow_bochnerFourier_gaussian {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    MemLp (fun p : E ↦ (‖p‖ ^ (2 * s) : ℝ) •
      MeasureTheory.bochnerFourier (fun x : E ↦ (Real.exp (-(a * ‖x‖ ^ 2)) : ℂ)) p) 2 volume := by
  set G : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := ((2 * a)⁻¹ : ℂ))
    (by simpa using inv_pos.mpr (by positivity : 0 < 2 * a))
  have hcont : Continuous (fun p : E ↦ (‖p‖ ^ (2 * s) : ℝ) •
      MeasureTheory.bochnerFourier (fun x : E ↦ (Real.exp (-(a * ‖x‖ ^ 2)) : ℂ)) p) := by
    simp_rw [MeasureTheory.bochnerFourier_gaussian_innerProductSpace ha]
    have hexp : Continuous (fun p : E ↦ (Real.exp (-(‖p‖ ^ 2 / (4 * a))) : ℂ)) := by fun_prop
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr (mul_nonneg zero_le_two hs)).smul
      (hexp.const_smul ((2 * a) ^ (-(Module.finrank ℝ E : ℝ) / 2)))
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  set C : ℝ := ((2 * a) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ 2
  refine (((G.integrable_pow_mul volume 0).add
    (G.integrable_pow_mul volume (Nat.ceil (4 * s)))).const_mul C).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hG : ‖G p‖ = (Real.exp (-(‖p‖ ^ 2 / (4 * a)))) ^ 2 := by
    dsimp only [G]; rw [SchwartzMap.gaussian_apply, Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1; simp [← Complex.ofReal_pow]; ring
  rw [Real.norm_of_nonneg (sq_nonneg _),
    MeasureTheory.bochnerFourier_gaussian_innerProductSpace ha, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _),
    Real.norm_of_nonneg (by positivity), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [Pi.add_apply, C]
  rw [pow_zero, one_mul, hG, mul_pow, mul_pow, ← Real.rpow_natCast (‖p‖ ^ (2 * s)) 2,
    ← Real.rpow_mul (norm_nonneg p), show 2 * s * (2 : ℕ) = 4 * s by push_cast; ring]
  have hrpow : ‖p‖ ^ (4 * s) ≤ 1 + ‖p‖ ^ Nat.ceil (4 * s) := by
    by_cases hp : ‖p‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg p) hp (mul_nonneg (by norm_num) hs)).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg p) (Nat.ceil (4 * s))))
    · push Not at hp
      linarith [Real.rpow_natCast ‖p‖ (Nat.ceil (4 * s)) ▸
        Real.rpow_le_rpow_of_exponent_le hp.le (Nat.le_ceil (4 * s))]
  set e : ℝ := (Real.exp (-(‖p‖ ^ 2 / (4 * a)))) ^ 2
  calc ‖p‖ ^ (4 * s) * (C * e) = C * (‖p‖ ^ (4 * s) * e) := by ring
    _ ≤ C * ((1 + ‖p‖ ^ Nat.ceil (4 * s)) * e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow (by positivity))
          (by dsimp only [C]; positivity)
    _ = C * (e + ‖p‖ ^ Nat.ceil (4 * s) * e) := by ring
private theorem gaussian_spectral_ne_zero {a s : ℝ} (ha : 0 < a) {g : Lp ℝ 2 (volume : Measure E)}
    (hg : HasSpectralFracLaplacianL2 s (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) g)
    (q : E) (r B m₀ : ℝ) (hr : 0 < r) (hm₀ : 0 < m₀)
    (hpt : ∀ p ∈ ball q r, m₀ ≤ ‖p‖ ^ (4 * s) ∧ ‖p‖ ≤ B) : g ≠ 0 := by
  intro hg0
  have hf_int := integrable_gaussian_innerProductSpace (E := E) ha
  have hnorm0 : ‖g‖ ^ 2 = 0 := by rw [hg0, norm_zero, zero_pow two_ne_zero]
  rw [hg.norm_sq_eq_integral_bochnerFourier_of_integrable hf_int] at hnorm0
  set m_low : ℝ := m₀ * ((2 * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-(B ^ 2 / (4 * a)))) ^ 2
  have hpos_int : 0 < ∫ p : E, ‖p‖ ^ (4 * s) *
      ‖MeasureTheory.bochnerFourier (fun x : E ↦ (Real.exp (-(a * ‖x‖ ^ 2)) : ℂ)) p‖ ^ 2 := by
    refine integral_pos_of_ball_lower_bound (hg.integrable_rpow_norm_sq_bochnerFourier hf_int)
      (fun _ ↦ by positivity) q hr (by positivity : 0 < m_low) fun p hp ↦ ?_
    obtain ⟨h_rpow, h_up⟩ := hpt p hp; have hB_nn : 0 ≤ B := (norm_nonneg p).trans h_up
    rw [MeasureTheory.bochnerFourier_gaussian_innerProductSpace ha, norm_smul,
      Real.norm_of_nonneg (by positivity), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [m_low]; gcongr
  linarith

/-- Non-vacuity witness (`[Nontrivial E]`, `a > 0`, `0 ≤ s`): `x ↦ exp(-a ‖x‖²)` admits a nonzero
`L²` spectral fractional Laplacian `g`. -/
theorem exists_nonzero_hasSpectralFracLaplacianL2_gaussian [Nontrivial E] {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) : ∃ g : Lp ℝ 2 (volume : Measure E),
      g ≠ 0 ∧ HasSpectralFracLaplacianL2 s (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) g := by
  obtain ⟨g, hg⟩ := (hasSpectralFracLaplacianL2_iff_memLp_bochnerFourier_of_integrable hs
    (integrable_gaussian_innerProductSpace (E := E) ha)).mpr
    (memLp_rpow_bochnerFourier_gaussian ha hs)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hr : 0 < ‖v₀‖ / 2 := half_pos (norm_pos_iff.mpr hv₀)
  refine ⟨g, gaussian_spectral_ne_zero ha hg v₀ (‖v₀‖ / 2) (3 * (‖v₀‖ / 2))
    ((‖v₀‖ / 2) ^ (4 * s)) hr (Real.rpow_pos_of_pos hr _) fun p hp ↦ ?_, hg⟩
  have hd : ‖p - v₀‖ < ‖v₀‖ / 2 := by simpa [mem_ball, dist_eq_norm] using hp
  have hp_ge : ‖v₀‖ / 2 ≤ ‖p‖ := by
    linarith [(congrArg norm (show v₀ = p - (p - v₀) by abel)).trans_le (norm_sub_le _ _)]
  exact ⟨Real.rpow_le_rpow hr.le hp_ge (by positivity), by linarith [norm_le_norm_sub_add p v₀]⟩

/-- Unconditional order-zero non-vacuity witness (`a > 0`, `s = 0`). -/
theorem exists_nonzero_hasSpectralFracLaplacianL2_gaussian_zero {a : ℝ} (ha : 0 < a) :
    ∃ g : Lp ℝ 2 (volume : Measure E),
      g ≠ 0 ∧ HasSpectralFracLaplacianL2 0 (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) g := by
  obtain ⟨g, hg⟩ := (hasSpectralFracLaplacianL2_iff_memLp_bochnerFourier_of_integrable le_rfl
    (integrable_gaussian_innerProductSpace (E := E) ha)).mpr
    (memLp_rpow_bochnerFourier_gaussian ha le_rfl)
  refine ⟨g, gaussian_spectral_ne_zero ha hg (0 : E) 1 1 1 zero_lt_one zero_lt_one (fun p hp ↦ by
    rw [mul_zero, Real.rpow_zero]; exact ⟨le_rfl, (mem_ball_zero_iff.mp hp).le⟩), hg⟩

/-- **Critical borderline sharpness at `2 * s = dim E`**. -/
theorem RealFracSobolev.not_integrable_inv_one_add_rpow_two_pi_norm_finrank [Nontrivial E] :
    ¬ Integrable (fun ξ : E ↦ (1 + (2 * π * ‖ξ‖) ^ (Module.finrank ℝ E : ℝ))⁻¹) volume := by
  intro hint; set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have htail : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-d)) (closedBall (0 : E) 1)ᶜ volume := by
    refine (hint.const_mul (2 * (2 * π) ^ d)).integrableOn.mono'
      (measurable_norm.pow_const (-d)).aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' isClosed_closedBall.measurableSet.compl]; refine .of_forall fun ξ hξ ↦ ?_
    have hξ1 : 1 < ‖ξ‖ := by simpa [mem_closedBall_zero_iff] using hξ
    have hrpow1 : 1 ≤ (2 * π * ‖ξ‖) ^ d :=
      Real.one_le_rpow (by nlinarith [Real.two_le_pi]) hd_pos.le
    have hden_le : 1 + (2 * π * ‖ξ‖) ^ d ≤ 2 * (2 * π) ^ d * ‖ξ‖ ^ d := by
      linarith [Real.mul_rpow (mul_pos zero_lt_two Real.pi_pos).le (norm_nonneg ξ) (z := d)]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _), Real.rpow_neg (norm_nonneg ξ),
      ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hξ1) d) (by linarith), one_mul]
    linarith
  exact lt_irrefl (-d) <| (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E)
    (mu := volume) (s := -d) zero_lt_one).mp htail
end GaussianWitnessAndSharpness
end TauCeti

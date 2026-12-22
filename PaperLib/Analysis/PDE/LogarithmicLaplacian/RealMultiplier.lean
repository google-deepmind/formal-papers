module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
public import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
public import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Hermitian-Symmetric Real Fourier Multipliers and Real $L^1 * L^2$ Convolution

This module establishes reality-preservation results on $L^2(E, \mathbb{C})$ and
$L^2(E, \mathbb{R})$ over the canonical upstream `MeasureTheory.Lp.ofRealLI`,
`MeasureTheory.Lp.reCLM`, `Real.fourier_star_apply`, and
`TauCeti.coeFn_fourier_convolutionLp` APIs:

* `MeasureTheory.Lp.fourier_star_ae_eq_star_neg`: Fourier conjugation symmetry
  $\mathcal{F}(\overline{w})(\xi) = \overline{(\mathcal{F} w)(-\xi)}$ a.e. on
  $L^2(E, \mathbb{C})$.
* `MeasureTheory.Lp.fourierInv_star_ae_eq_star_neg`: inverse Fourier conjugation symmetry
  $\mathcal{F}^{-1}(\overline{w})(x) = \overline{(\mathcal{F}^{-1} w)(-x)}$ a.e. on
  $L^2(E, \mathbb{C})$.
* `MeasureTheory.Lp.ae_im_eq_zero_iff_hermitian_fourier`: a function $w \in L^2(E, \mathbb{C})$
  has almost everywhere zero imaginary part iff
  $(\mathcal{F} w)(-\xi) = \overline{(\mathcal{F} w)(\xi)}$ a.e.
* `MeasureTheory.Lp.ae_im_eq_zero_of_fourierInv_hermitian_mul` and
  `MeasureTheory.Lp.ofRealLI_reCLM_fourierInv_hermitian_mul_eq`: any (possibly unbounded)
  multiplier $m : E \to \mathbb{C}$ satisfying $m(-\xi) = \overline{m(\xi)}$ a.e. maps
  $\iota_{\mathbb{R}} u$ (when $m \cdot \mathcal{F}(\iota_{\mathbb{R}} u) \in L^2$) to a vector
  whose inverse Fourier transform is real-valued a.e. and fixed by `Lp.ofRealLI ∘ Lp.reCLM`.
* `MeasureTheory.Lp.fourier_convolutionLp_real`: $L^1 * L^2$ Fourier convolution identity for
  `TauCeti.convolutionLp` on real $L^2$ functions via `Lp.ofRealLI`.

## References

* Yuming Chen, Vitali Vougalter, *Existence of solutions for a class of integro-differential
  equations with the logarithmic Laplacian and transport*, arXiv:2404.09019 (2024) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace ComplexConjugate Convolution

namespace MeasureTheory.Lp

section FourierConjugationAndHermitian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem fourier_star_local (w : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) =
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg (volume : Measure E))
        (star (𝓕 w : Lp ℂ 2 (volume : Measure E))) := by
  have hc : Continuous (fun f : Lp ℂ 2 (volume : Measure E) ↦
      (𝓕 (star f) : Lp ℂ 2 (volume : Measure E))) :=
    FourierTransform.continuous_fourier.comp continuous_star
  have hd : Continuous (fun f : Lp ℂ 2 (volume : Measure E) ↦
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg (volume : Measure E))
        (star (𝓕 f : Lp ℂ 2 (volume : Measure E)))) :=
    (Lp.isometry_compMeasurePreserving (Measure.measurePreserving_neg _)).continuous.comp
      (continuous_star.comp FourierTransform.continuous_fourier)
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := E) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer hc hd (funext fun φ ↦ ?_)) w
  let μ : Measure E := volume
  have hneg : MeasurePreserving (Neg.neg : E → E) μ μ := Measure.measurePreserving_neg μ
  have hm : MemLp (star (φ : E → ℂ)) 2 μ := (φ.memLp 2 two_ne_zero μ).star
  have hi : Integrable (star (φ : E → ℂ)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (φ.integrable (μ := μ))
  have he : star (φ.toLp 2 μ : Lp ℂ 2 μ) = hm.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (φ.toLp 2 μ : Lp ℂ 2 μ), φ.coeFn_toLp two_ne_zero μ,
      hm.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₃, Pi.star_apply, Pi.star_apply, h₂]
  dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  refine Lp.ext ?_
  change (𝓕 (star (φ.toLp 2 μ : Lp ℂ 2 μ)) : Lp ℂ 2 μ) =ᵐ[μ] _
  rw [he, SchwartzMap.toLp_fourier_eq]
  filter_upwards [hi.coeFn_fourier_toLp hm,
    Lp.coeFn_compMeasurePreserving (star ((𝓕 φ).toLp 2 μ)) hneg,
    hneg.quasiMeasurePreserving.ae (Lp.coeFn_star ((𝓕 φ).toLp 2 μ : Lp ℂ 2 μ)),
    hneg.quasiMeasurePreserving.ae ((𝓕 φ).coeFn_toLp two_ne_zero μ)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Function.comp_apply, h₃, Pi.star_apply, h₄]
  exact Real.fourier_star_apply φ x

/-- Fourier transform conjugation identity $\mathcal{F}(\overline{w})(\xi) =
\overline{(\mathcal{F} w)(-\xi)}$ a.e. on $L^2(E, \mathbb{C})$. -/
theorem fourier_star_ae_eq_star_neg (w : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ star ((𝓕 w : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by
  have hn := Measure.measurePreserving_neg (volume : Measure E)
  rw [fourier_star_local w]
  filter_upwards [Lp.coeFn_compMeasurePreserving (star (𝓕 w : Lp ℂ 2 (volume : Measure E))) hn,
    hn.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_star (𝓕 w : Lp ℂ 2 (volume : Measure E)))] with ξ ha hb
  simpa only [Function.comp_apply, Pi.star_apply] using ha.trans hb

/-- Inverse Fourier transform conjugation identity $\mathcal{F}^{-1}(\overline{w})(x) =
\overline{(\mathcal{F}^{-1} w)(-x)}$ a.e. on $L^2(E, \mathbb{C})$. -/
theorem fourierInv_star_ae_eq_star_neg (w : Lp ℂ 2 (volume : Measure E)) :
    (𝓕⁻ (star w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun x : E ↦ star ((𝓕⁻ w : Lp ℂ 2 (volume : Measure E)) (-x)) := by
  have hn := Measure.measurePreserving_neg (volume : Measure E)
  have h1 : (𝓕⁻ (star w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun x ↦ (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) (-x) :=
    Lp.coeFn_fourierInv (star w)
  have h3 := hn.quasiMeasurePreserving.ae_eq_comp (fourier_star_ae_eq_star_neg w)
  have h4 := hn.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_fourierInv w)
  filter_upwards [h1, h3, h4] with x hx1 hx3 hx4
  dsimp only [Function.comp_apply] at hx3 hx4
  rw [neg_neg] at hx3 hx4
  rw [hx1, hx3, hx4]

/-- A function $w \in L^2(E, \mathbb{C})$ has almost everywhere zero imaginary part iff its
Fourier transform satisfies $(\mathcal{F} w)(-\xi) = \overline{(\mathcal{F} w)(\xi)}$ a.e. -/
theorem ae_im_eq_zero_iff_hermitian_fourier (w : Lp ℂ 2 (volume : Measure E)) :
    (∀ᵐ x ∂(volume : Measure E), (w x).im = 0) ↔
      ∀ᵐ ξ ∂(volume : Measure E),
        (𝓕 w : Lp ℂ 2 (volume : Measure E)) (-ξ) =
          star ((𝓕 w : Lp ℂ 2 (volume : Measure E)) ξ) := by
  have hn := Measure.measurePreserving_neg (volume : Measure E)
  have hstar_ae := fourier_star_ae_eq_star_neg w
  have hstar_iff : star w = w ↔ ∀ᵐ x ∂(volume : Measure E), (w x).im = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
    · filter_upwards [Lp.coeFn_star w] with x hx
      have him := congrArg Complex.im
        (show star (w x) = w x by rw [← Pi.star_apply, ← hx, h])
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    · filter_upwards [Lp.coeFn_star w, h] with x hx him
      rw [hx, Pi.star_apply, Complex.star_def]
      exact Complex.conj_eq_iff_im.2 him
  rw [← hstar_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (Lp.fourierTransformₗᵢ E ℂ).injective <|
    show (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) = 𝓕 w from Lp.ext ?_⟩
  · have hF : (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) = (𝓕 w : Lp ℂ 2 volume) := by rw [h]
    have hneg := hn.quasiMeasurePreserving.ae_eq_comp hstar_ae
    have hnegF := hn.quasiMeasurePreserving.ae_eq_comp
      (show (𝓕 (star w) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] (𝓕 w : Lp ℂ 2 volume) by
        rw [hF])
    filter_upwards [hneg, hnegF] with ξ h₁ h₂
    dsimp only [Function.comp_apply] at h₁ h₂
    rw [neg_neg] at h₁
    exact h₂.symm.trans h₁
  · filter_upwards [hstar_ae, hn.quasiMeasurePreserving.ae_eq_comp h] with ξ h₁ h₂
    dsimp only [Function.comp_apply] at h₂
    rw [neg_neg] at h₂
    exact h₁.trans h₂.symm

/-- A Hermitian-symmetric multiplier $m$ satisfying $m(-\xi) = \overline{m(\xi)}$ a.e. maps any
real $L^2$ function (whenever $m \cdot \mathcal{F}(\iota_{\mathbb{R}} u) \in L^2$) to a vector
whose inverse Fourier transform has vanishing imaginary part almost everywhere. -/
theorem ae_im_eq_zero_of_fourierInv_hermitian_mul {m : E → ℂ}
    (hm : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = star (m ξ))
    {u : Lp ℝ 2 (volume : Measure E)} {h : Lp ℂ 2 (volume : Measure E)}
    (hh : (h : E → ℂ) =ᵐ[volume] fun ξ ↦
      m ξ * ((𝓕 (Lp.ofRealLI ℂ 2 volume u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) :
    ∀ᵐ x ∂(volume : Measure E), ((𝓕⁻ h : Lp ℂ 2 (volume : Measure E)) x).im = 0 := by
  have hu_im : ∀ᵐ x ∂(volume : Measure E), ((Lp.ofRealLI ℂ 2 volume u : E → ℂ) x).im = 0 := by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) u] with x hx
    simp [hx]
  have hu_symm := (ae_im_eq_zero_iff_hermitian_fourier (Lp.ofRealLI ℂ 2 volume u)).mp hu_im
  rw [ae_im_eq_zero_iff_hermitian_fourier, FourierTransform.fourier_fourierInv_eq]
  have hqmp := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  have hh_neg := hqmp.ae_eq_comp hh
  filter_upwards [hm, hu_symm, hh, hh_neg] with ξ hmξ huξ hh₁ hh₂
  dsimp only [Function.comp_apply] at hh₂
  rw [hh₂, hh₁, hmξ, huξ, star_mul', mul_comm]

/-- Re-embedding `Lp.reCLM` of `𝓕⁻ h` via `Lp.ofRealLI` recovers `𝓕⁻ h` under the
Hermitian-symmetry hypothesis. -/
theorem ofRealLI_reCLM_fourierInv_hermitian_mul_eq {m : E → ℂ}
    (hm : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = star (m ξ))
    {u : Lp ℝ 2 (volume : Measure E)} {h : Lp ℂ 2 (volume : Measure E)}
    (hh : (h : E → ℂ) =ᵐ[volume] fun ξ ↦
      m ξ * ((𝓕 (Lp.ofRealLI ℂ 2 volume u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) :
    Lp.ofRealLI ℂ 2 volume (Lp.reCLM ℂ 2 volume (𝓕⁻ h)) = 𝓕⁻ h := by
  have him := ae_im_eq_zero_of_fourierInv_hermitian_mul hm hh
  have hsa : IsSelfAdjoint (𝓕⁻ h) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (𝓕⁻ h), him] with x h1 h2
    rw [h1, Pi.star_apply, Complex.star_def, Complex.conj_eq_iff_im.2 h2]
  exact Lp.ofRealLI_reCLM_of_mem_selfAdjoint ⟨𝓕⁻ h, hsa⟩

end FourierConjugationAndHermitian

/-! ### Real $L^1 * L^2$ Convolution Fourier Identity -/

section ConvolutionFourier

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Real-valued version of `TauCeti.coeFn_fourier_convolutionLp`: for $k \in L^1(E, \mathbb{R})$
and $u \in L^2(E, \mathbb{R})$, the complexified Young convolution $\iota_{\mathbb{R}}(k * u)$
transforms on the Fourier side to $\widehat{k}(\xi) \mathcal{F}(\iota_{\mathbb{R}} u)(\xi)$ a.e. -/
theorem fourier_convolutionLp_real {k : E → ℝ} (hk : Integrable k (volume : Measure E))
    (u : Lp ℝ 2 (volume : Measure E)) :
    ((𝓕 (Lp.ofRealLI ℂ 2 volume (convolutionLp (F := ℝ) ENNReal.ofNat_ne_top k volume u)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ 𝓕 (fun x ↦ (k x : ℂ)) ξ *
        ((𝓕 (Lp.ofRealLI ℂ 2 volume u) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  have hofReal : ∀ v : Lp ℝ 2 (volume : Measure E),
      Lp.ofRealLI ℂ 2 volume v = Complex.ofRealCLM.compLpL 2 volume v := fun v ↦
    Lp.ext <| by
      filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) v, Complex.ofRealCLM.coeFn_compLpL v] with x h1 h2
      simpa only [Complex.ofRealCLM_apply] using h1.trans h2.symm
  have heq : Lp.ofRealLI ℂ 2 volume (convolutionLp (F := ℝ) ENNReal.ofNat_ne_top k volume u) =
      convolutionLp (F := ℂ) ENNReal.ofNat_ne_top k volume (Lp.ofRealLI ℂ 2 volume u) := by
    rw [hofReal, hofReal]
    exact compLpL_convolutionLp ENNReal.ofNat_ne_top k _ u
  rw [heq]
  simpa only [smul_eq_mul] using coeFn_fourier_convolutionLp hk (Lp.ofRealLI ℂ 2 volume u)

end ConvolutionFourier

end MeasureTheory.Lp

end


module

public import PaperLib.Analysis.PDE.Nonlocal
public import PaperLib.Analysis.RadonTransform.RealPlanar

import PaperLib.Analysis.RadonTransform.GaussianInversion
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Planar Radon Normal Operator and Inverse Half-Laplacian

This module establishes the Fourier-multiplier inverse half-Laplacian $(-\Delta)^{-1/2}$, the
Riesz-potential representation of the planar Radon normal operator $R^* R$, the 1D and planar
Radon–Fourier Plancherel pairing identities, and the exact normal-operator identity
$R^* R f = 4\pi (-\Delta)^{-1/2} f$ on $\mathbb{R}^2$, verified on a radial Gaussian witness:

1. **Fourier-multiplier inverse half-Laplacian (`MeasureTheory.invSqrtLaplacian`,
   `MeasureTheory.invSqrtLaplacianC`)**: defined via the fractional Laplacian symbol
   $\sigma_{-1/2}(\xi) = (2\pi \|\xi\|)^{-1}$ (`TauCeti.PDE.fractionalLaplacianSymbol`), with
   unfolding/evaluation lemmas, continuity under $L^1$ symbol-weighted Fourier decay,
   real-valuedness for real inputs, and `MeasureTheory.fourier_invSqrtLaplacian`.
2. **Real planar Radon normal operator Riesz-potential formula**: bridges
   `MeasureTheory.realDualRadonTransform` and `MeasureTheory.realRadonTransform` to the $1$-Riesz
   integral $2 \int_{\mathbb{R}^2} \|x - y\|^{-1} f(y)\,dy$, together with continuity of
   backprojections of bounded continuous profiles and local integrability of $R^* R f$ for
   $f \in L^1(\mathbb{R}^2)$.
3. **Plancherel–Radon pairing and $R^* R f = 4\pi (-\Delta)^{-1/2} f$**: proves the 1D Plancherel
   inner-product bridge `MeasureTheory.integral_mul_conj_eq_integral_fourier`, the planar
   Radon–Fourier Plancherel identity
   `MeasureTheory.integral_realRadonTransform_mul_eq_four_pi_mul_integral_fourier`,
   almost-everywhere and pointwise equality $R^* R f = 4\pi (-\Delta)^{-1/2} f$, and a full
   non-vacuity and constant-sharpness verification on the radial Gaussian $f(x) = e^{-\|x\|^2}$.

## Main declarations

- `MeasureTheory.invSqrtLaplacianC`, `MeasureTheory.invSqrtLaplacian`,
  `MeasureTheory.continuous_invSqrtLaplacian`, `MeasureTheory.fourier_invSqrtLaplacianC`,
  `MeasureTheory.fourier_invSqrtLaplacian`.
- `MeasureTheory.realDualRadonTransform_realRadonTransform_eq_two_mul_riesz_integral`,
  `MeasureTheory.continuous_realDualRadonTransform`,
  `MeasureTheory.locallyIntegrable_realDualRadonTransform_realRadonTransform`.
- `MeasureTheory.integral_mul_conj_eq_integral_fourier`,
  `MeasureTheory.ae_memLp_two_realRadonTransform_of_memLp_four_thirds`,
  `MeasureTheory.integral_realRadonTransform_mul_eq_four_pi_mul_integral_fourier`.
- `MeasureTheory.integral_mul_realDualRadonTransform_realRadonTransform_eq`,
  `MeasureTheory.realDualRadonTransform_realRadonTransform_ae_eq_four_pi_mul_invSqrtLaplacian`,
  `MeasureTheory.realDualRadonTransform_realRadonTransform_eq_four_pi_mul_invSqrtLaplacian`,
  `MeasureTheory.exists_gaussian_radon_normal_operator_witness`.

## References

* Chelsea Drum, Lucas Onisk, Ariana N. Brown, James G. Nagy, *Optical Fourier Transform-Based
  Preconditioning for Large-Scale Inverse Problems*, arXiv:2610.17275 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace

section InverseHalfLaplacian

/-- Evaluation of the fractional Laplacian symbol at order $s = -1/2$:
$\sigma_{-1/2}(\xi) = (2\pi \|\xi\|)^{-1}$. -/
theorem fractionalLaplacianSymbol_neg_one_half {E : Type*} [SeminormedAddCommGroup E] (ξ : E) :
    TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ = (2 * Real.pi * ‖ξ‖)⁻¹ := by
  rw [TauCeti.PDE.fractionalLaplacianSymbol_apply, show 2 * (-1 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]

/-- Complex-valued Fourier-multiplier inverse half-Laplacian $(-\Delta)^{-1/2} F$ on
$\mathbb{R}^n$, defined by inverting the symbol $\sigma_{-1/2}(\xi) = (2\pi \|\xi\|)^{-1}$. -/
noncomputable def invSqrtLaplacianC {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕⁻ (fun ξ ↦ (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) x

/-- Function-level unfolding of `MeasureTheory.invSqrtLaplacianC`. -/
lemma invSqrtLaplacianC_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℂ) :
    invSqrtLaplacianC F = fun x : EuclideanSpace ℝ (Fin n) ↦
      𝓕⁻ (fun ξ ↦ (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) x := rfl

/-- Pointwise evaluation of `MeasureTheory.invSqrtLaplacianC`. -/
@[simp, grind =]
theorem invSqrtLaplacianC_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invSqrtLaplacianC F x =
      𝓕⁻ (fun ξ ↦ (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) x := rfl

/-- Real-valued Fourier-multiplier inverse half-Laplacian $(-\Delta)^{-1/2} f$ on
$\mathbb{R}^n$, defined as the real part of `MeasureTheory.invSqrtLaplacianC` applied to
$y \mapsto (f(y) : \mathbb{C})$. -/
noncomputable def invSqrtLaplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x).re

/-- Function-level unfolding of `MeasureTheory.invSqrtLaplacian`. -/
lemma invSqrtLaplacian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    invSqrtLaplacian f = fun x : EuclideanSpace ℝ (Fin n) ↦
      (𝓕⁻ (fun ξ ↦ (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ (f y : ℂ)) ξ) x).re := rfl

/-- Pointwise evaluation of `MeasureTheory.invSqrtLaplacian`. -/
@[simp, grind =]
theorem invSqrtLaplacian_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invSqrtLaplacian f x =
      (𝓕⁻ (fun ξ ↦ (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ (f y : ℂ)) ξ) x).re := rfl

theorem invSqrtLaplacian_eq_re_invSqrtLaplacianC {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invSqrtLaplacian f x = (invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x).re := rfl

/-- Equivalence between integrability of the symbol-weighted Fourier transform and integrability of
its scalar norm $(2\pi \|\xi\|)^{-1} \|\mathcal{F} F(\xi)\|$ when $F \in L^1(\mathbb{R}^n)$. -/
theorem integrable_invSqrtSymbol_smul_fourier_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ}
    (hF : Integrable F volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) volume ↔
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (2 * Real.pi * ‖ξ‖)⁻¹ * ‖𝓕 F ξ‖) volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) volume := by
    simp_rw [fractionalLaplacianSymbol_neg_one_half]
    have hm1 : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi * ‖ξ‖)⁻¹ :=
      (continuous_const.mul continuous_norm).measurable.inv
    exact (Complex.continuous_ofReal.measurable.comp hm1).aestronglyMeasurable.smul
      hF.continuous_fourier.aestronglyMeasurable
  rw [← integrable_norm_iff hmeas]
  refine integrable_congr (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_smul, Complex.norm_real, fractionalLaplacianSymbol_neg_one_half,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]

/-- Continuity of `invSqrtLaplacianC F` whenever
$\xi \mapsto \sigma_{-1/2}(\xi)\,\mathcal{F} F(\xi)$ is integrable on $\mathbb{R}^n$. -/
theorem continuous_invSqrtLaplacianC {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ}
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) volume) :
    Continuous (invSqrtLaplacianC F) := by
  rw [invSqrtLaplacianC_def]
  exact hG.continuous_fourierInv

/-- Continuity of `invSqrtLaplacianC F` when $F \in L^1(\mathbb{R}^n)$ and
$\xi \mapsto (2\pi \|\xi\|)^{-1}\|\mathcal{F} F(\xi)\|$ is integrable. -/
theorem continuous_invSqrtLaplacianC_of_integrable_norm {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ}
    (hF : Integrable F volume)
    (hnorm : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi * ‖ξ‖)⁻¹ * ‖𝓕 F ξ‖) volume) :
    Continuous (invSqrtLaplacianC F) :=
  continuous_invSqrtLaplacianC ((integrable_invSqrtSymbol_smul_fourier_iff hF).mpr hnorm)

/-- Continuity of `invSqrtLaplacian f` whenever $f \in L^1(\mathbb{R}^n)$ and
$\xi \mapsto (2\pi \|\xi\|)^{-1}\|\mathcal{F} f_\mathbb{C}(\xi)\|$ is integrable. -/
theorem continuous_invSqrtLaplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f volume)
    (hnorm : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi * ‖ξ‖)⁻¹ * ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖) volume) :
    Continuous (invSqrtLaplacian f) := by
  rw [funext (invSqrtLaplacian_eq_re_invSqrtLaplacianC f)]
  exact Complex.continuous_re.comp
    (continuous_invSqrtLaplacianC_of_integrable_norm (Complex.ofRealCLM.integrable_comp hf) hnorm)

/-- Continuity of `invSqrtLaplacian f` from direct integrability of the symbol-weighted Fourier
transform. -/
theorem continuous_invSqrtLaplacian_of_integrable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ (f y : ℂ)) ξ) volume) :
    Continuous (invSqrtLaplacian f) := by
  rw [funext (invSqrtLaplacian_eq_re_invSqrtLaplacianC f)]
  exact Complex.continuous_re.comp (continuous_invSqrtLaplacianC hG)

/-- For a real-valued function $f$, `invSqrtLaplacianC (ofReal ∘ f)` is real-valued, so it agrees
with the coercion of `invSqrtLaplacian f`. -/
theorem invSqrtLaplacianC_ofReal_eq_ofReal_invSqrtLaplacian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x = (invSqrtLaplacian f x : ℂ) := by
  have hconj_F : ∀ ξ : EuclideanSpace ℝ (Fin n),
      starRingEnd ℂ (𝓕 (fun y ↦ (f y : ℂ)) ξ) = 𝓕 (fun y ↦ (f y : ℂ)) (-ξ) := fun ξ ↦ by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun y ↦ (f y : ℂ)) ξ
  have hconj_G : ∀ ξ : EuclideanSpace ℝ (Fin n), starRingEnd ℂ (G ξ) = G (-ξ) := fun ξ ↦ by
    simp only [G, smul_eq_mul, map_mul, Complex.conj_ofReal, hconj_F,
      fractionalLaplacianSymbol_neg_one_half, norm_neg]
  have hconj_inv : starRingEnd ℂ (invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x) =
      invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x := by
    rw [invSqrtLaplacianC_apply, Real.fourierInv_eq, ← integral_conj]
    change (∫ ξ : EuclideanSpace ℝ (Fin n),
        starRingEnd ℂ (𝐞 ⟪ξ, x⟫_ℝ • G ξ)) = ∫ ξ : EuclideanSpace ℝ (Fin n), 𝐞 ⟪ξ, x⟫_ℝ • G ξ
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ starRingEnd ℂ (𝐞 ⟪ξ, x⟫_ℝ • G ξ)) =
        fun ξ ↦ 𝐞 ⟪-ξ, x⟫_ℝ • G (-ξ) := by
      ext ξ
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hconj_G, ← Circle.coe_inv_eq_conj,
        ← AddChar.map_neg_eq_inv, inner_neg_left]
    rw [hpt]
    exact MeasureTheory.integral_neg_eq_self (fun ξ ↦ 𝐞 ⟪ξ, x⟫_ℝ • G ξ) volume
  rw [invSqrtLaplacian_eq_re_invSqrtLaplacianC]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hconj_inv
    simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith

/-- Fourier multiplier identity for `invSqrtLaplacianC` when the weighted symbol
$\xi \mapsto \sigma_{-1/2}(\xi)\,\mathcal{F} F(\xi)$ is globally continuous and integrable. -/
theorem fourier_invSqrtLaplacianC_of_continuous {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ}
    (hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ))
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) volume)
    (hinv : Integrable (invSqrtLaplacianC F) volume) :
    𝓕 (invSqrtLaplacianC F) = fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) * 𝓕 F ξ := by
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ
  have hFG : Integrable (𝓕 G) volume := by
    have heq : 𝓕 G = fun x ↦ invSqrtLaplacianC F (-x) := by
      ext x
      rw [invSqrtLaplacianC_apply, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    exact hinv.comp_neg
  simpa only [invSqrtLaplacianC_def, smul_eq_mul] using hcont.fourier_fourierInv_eq hG hFG

/-- Fourier multiplier identity for `invSqrtLaplacianC` at every nonzero frequency $\xi \neq 0$,
via `Integrable.fourier_fourierInv_eq`. -/
theorem fourier_invSqrtLaplacianC {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℂ}
    (hF : Integrable F volume)
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 F ξ) volume)
    (hinv : Integrable (invSqrtLaplacianC F) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕 (invSqrtLaplacianC F) ξ =
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) * 𝓕 F ξ := by
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun η ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) η : ℂ) • 𝓕 F η
  have hFG : Integrable (𝓕 G) volume := by
    have heq : 𝓕 G = fun x ↦ invSqrtLaplacianC F (-x) := by
      ext x
      rw [invSqrtLaplacianC_apply, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    exact hinv.comp_neg
  have hcontAt : ContinuousAt G ξ := by
    have hneq : 2 * Real.pi * ‖ξ‖ ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' (norm_ne_zero_iff.mpr hξ)
    have hsym : ContinuousAt
        (fun η : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) η : ℂ)) ξ := by
      simp_rw [fractionalLaplacianSymbol_neg_one_half]
      exact Complex.continuous_ofReal.continuousAt.comp
        ((continuous_const.mul continuous_norm).continuousAt.inv₀ hneq)
    exact (hsym.mul hF.continuous_fourier.continuousAt).congr (.of_forall fun _ ↦ rfl)
  rw [invSqrtLaplacianC_def F]
  exact hG.fourier_fourierInv_eq hFG hcontAt

/-- Fourier multiplier identity for `invSqrtLaplacian` at every nonzero frequency $\xi \neq 0$. -/
theorem fourier_invSqrtLaplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f volume)
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun y ↦ (f y : ℂ)) ξ) volume)
    (hinv : Integrable (invSqrtLaplacian f) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕 (fun x ↦ (invSqrtLaplacian f x : ℂ)) ξ =
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) *
        𝓕 (fun y ↦ (f y : ℂ)) ξ := by
  have heq : (fun x ↦ (invSqrtLaplacian f x : ℂ)) =
      invSqrtLaplacianC (fun y ↦ (f y : ℂ)) :=
    funext fun x ↦ (invSqrtLaplacianC_ofReal_eq_ofReal_invSqrtLaplacian f x).symm
  rw [heq]
  exact fourier_invSqrtLaplacianC (Complex.ofRealCLM.integrable_comp hf) hG
    (heq ▸ Complex.ofRealCLM.integrable_comp hinv) hξ

end InverseHalfLaplacian

section PlanarNormalRiesz

private noncomputable def perpUnit2Isometry :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := perpUnit2
  map_add' x y := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  invFun x := -perpUnit2 x
  left_inv x := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  right_inv x := by ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  norm_map' := norm_perpUnit2

private noncomputable def sphereEquiv
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun u := ⟨U u.val, by simp⟩
  invFun u := ⟨U.symm u.val, by simp⟩
  left_inv u := Subtype.ext (U.symm_apply_apply u.val)
  right_inv u := Subtype.ext (U.apply_symm_apply u.val)
  measurable_toFun := (U.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  measurable_invFun := (U.symm.continuous.comp continuous_subtypeVal).measurable.subtype_mk

private lemma norm_smul_add_smul_perpUnit2_sq
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s t : ℝ) :
    ‖s • u.val + t • perpUnit2 u.val‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpUnit2_right, norm_smul,
    norm_smul, norm_perpUnit2, norm_eq_of_mem_sphere, RCLike.conj_to_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

private lemma inner_planarFrameEquiv
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (q : ℝ × ℝ) :
    ⟪planarFrameEquiv u q, u.val⟫_ℝ = q.1 := by
  change ⟪q.1 • u.val + q.2 • perpUnit2 u.val, u.val⟫_ℝ = q.1
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
    inner_perpUnit2_left, mul_zero, add_zero]

private lemma inner_smul_add_inner_perpUnit2 (x : EuclideanSpace ℝ (Fin 2))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪x, u.val⟫_ℝ • u.val + ⟪x, perpUnit2 u.val⟫_ℝ • perpUnit2 u.val = x := by
  have hu : u.val.ofLp 0 ^ 2 + u.val.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖u.val‖ ^ 2 = 1 := by simp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hi0 : ⟪x, u.val⟫_ℝ = x.ofLp 0 * u.val.ofLp 0 + x.ofLp 1 * u.val.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hi1 : ⟪x, perpUnit2 u.val⟫_ℝ = x.ofLp 0 * (-u.val.ofLp 1) + x.ofLp 1 * u.val.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one, mul_comm]
  ext i
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, perpUnit2_ofLp_zero, perpUnit2_ofLp_one, hi0, hi1]
  · linear_combination x.ofLp 0 * hu
  · linear_combination x.ofLp 1 * hu

private lemma integral_eq_add_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} (hpos : IntegrableOn G (Set.Ioi 0) volume)
    (hneg : IntegrableOn (fun t : ℝ ↦ G (-t)) (Set.Ioi 0) volume) :
    (∫ t : ℝ, G t) = (∫ t in Set.Ioi 0, G t) + ∫ t in Set.Ioi 0, G (-t) := by
  have hIic : IntegrableOn G (Set.Iic 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici (0 : ℝ) := by ext t; simp
    have hci : IntegrableOn (fun r : ℝ ↦ G (-r)) (Set.Ici 0) volume :=
      hneg.congr_set_ae Ioi_ae_eq_Ici.symm
    have hc := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Iic 0) (f := G)).mp
    rw [hpre] at hc
    exact hc hci
  have h_full : (∫ t : ℝ, G t) = (∫ t in Set.Iic 0, G t) + ∫ t in Set.Ioi 0, G t := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl 0 (lt_of_lt_of_le h2 h1))
        measurableSet_Ioi hIic hpos]
  have h_neg_val : (∫ t in Set.Iic 0, G t) = ∫ r in Set.Ioi 0, G (-r) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 G).symm
  rw [h_full, h_neg_val, add_comm]

private lemma integral_toSphere_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F ⟨U u.val, by simp⟩ ∂Measure.toSphere volume) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F u ∂Measure.toSphere volume :=
  (measurePreserving_toSphere_linearIsometryEquiv U).integral_comp
    (sphereEquiv U).measurableEmbedding F

private lemma integrable_toSphere_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E}
    (hF : Integrable F (Measure.toSphere volume)) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ F ⟨U u.val, by simp⟩)
      (Measure.toSphere volume) :=
  ((measurePreserving_toSphere_linearIsometryEquiv U).integrable_comp_emb
    (sphereEquiv U).measurableEmbedding).mpr hF

private lemma integrableOn_Ioi_of_prod_volumeIoiPow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H F : EuclideanSpace ℝ (Fin 2) → E)
    (hprod : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Set.Ioi (0 : ℝ) ↦ H (p.2.val • p.1.val))
      ((Measure.toSphere volume).prod
        (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1))))
    (h_eq : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : ℝ),
      0 < r → r • H (r • u.val) = F (r • u.val)) :
    ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
      IntegrableOn (fun r : ℝ ↦ F (r • u.val)) (Set.Ioi 0) volume := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hvol : Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) =
      (Measure.comap Subtype.val volume).withDensity (ENNReal.ofReal ∘ fun r : Set.Ioi (0 : ℝ) ↦
        r.val ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1)) := rfl
  filter_upwards [hprod.prod_right_ae] with u hu
  rw [hvol, integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const _))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hu
  have hu' : IntegrableOn (fun r : ℝ ↦
      (ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1))).toReal •
        H (r • u.val)) (Set.Ioi 0) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hu
  refine hu'.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [hdim, pow_one, ENNReal.toReal_ofReal (le_of_lt hr)]
  exact h_eq u r hr

private lemma integral_sphere_line_eq_two_mul_integral_inv_norm
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : AEStronglyMeasurable h volume)
    (hh_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖⁻¹ * |h z|) volume) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ t : ℝ, h (t • u.val)) ∂Measure.toSphere volume) =
      2 * ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖⁻¹ * h z := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖⁻¹ * h z
  have hg_meas : AEStronglyMeasurable g volume :=
    (continuous_norm.measurable.inv.aestronglyMeasurable).mul hh_meas
  have hg_int : Integrable g volume := by
    refine hh_int.mono' hg_meas (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  obtain ⟨hg_prod, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere g hg_int
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have h_cancel : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : ℝ),
      0 < r → r • g (r • u.val) = h (r • u.val) := fun u r hr ↦ by
    rw [smul_eq_mul]
    dsimp only [g]
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le,
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  let H : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦
    ∫ r in Set.Ioi (0 : ℝ), h (r • u.val)
  have hH_int : Integrable H (Measure.toSphere volume) := by
    refine hg_prod.integral_prod_left.congr (.of_forall fun u ↦ ?_)
    dsimp only
    rw [TauCeti.integral_volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1)
      (fun r ↦ g (r • u.val))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hdim, pow_one]
    exact h_cancel u r hr
  have h_polar_H : ∫ z, g z = ∫ u, H u ∂Measure.toSphere volume := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi g hg_int]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hdim, pow_one]
    exact h_cancel u r hr
  have h_ae_Ioi : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
      IntegrableOn (fun r : ℝ ↦ h (r • u.val)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_prod_volumeIoiPow g h hg_prod h_cancel
  let Oneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))
  have hneg_mp := measurePreserving_toSphere_linearIsometryEquiv Oneg
  have hH_neg_int : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      H ⟨-u.val, by simp⟩) (Measure.toSphere volume) :=
    integrable_toSphere_linearIsometryEquiv Oneg hH_int
  have hH_neg_eq : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      H ⟨-u.val, by simp⟩ ∂Measure.toSphere volume) =
      ∫ u, H u ∂Measure.toSphere volume :=
    integral_toSphere_linearIsometryEquiv Oneg H
  have h_ae_neg_Ioi :
      ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
        IntegrableOn (fun r : ℝ ↦ h (r • (-u.val))) (Set.Ioi 0) volume :=
    hneg_mp.quasiMeasurePreserving.ae h_ae_Ioi
  have h_line_split :
      ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
        (∫ t : ℝ, h (t • u.val)) = H u + H ⟨-u.val, by simp⟩ := by
    filter_upwards [h_ae_Ioi, h_ae_neg_Ioi] with u hpos hneg
    simpa only [H, neg_smul, smul_neg] using integral_eq_add_Ioi_neg hpos
      (hneg.congr_fun (fun r _ ↦ by simp [neg_smul, smul_neg]) measurableSet_Ioi)
  rw [integral_congr_ae h_line_split, integral_add hH_int hH_neg_int, hH_neg_eq, ← two_mul,
    h_polar_H]

/-- **Riesz-potential representation of the real planar Radon normal operator.**
For an a.e. strongly measurable function $f : \mathbb{R}^2 \to \mathbb{R}$ and $x \in \mathbb{R}^2$
such that $y \mapsto \|x - y\|^{-1} |f(y)|$ is integrable on $\mathbb{R}^2$,
$R^* R f(x) = 2 \int_{\mathbb{R}^2} \|x - y\|^{-1} f(y)\,dy$. -/
theorem realDualRadonTransform_realRadonTransform_eq_two_mul_riesz_integral
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : AEStronglyMeasurable f volume)
    (x : EuclideanSpace ℝ (Fin 2))
    (h_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖⁻¹ * |f y|) volume) :
    realDualRadonTransform (realRadonTransform f) x =
      2 * ∫ y : EuclideanSpace ℝ (Fin 2), ‖x - y‖⁻¹ * f y := by
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ f (x + z)
  have hadd_mp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) ↦ x + z) volume volume :=
    measurePreserving_add_left volume x
  have hadd_emb : MeasurableEmbedding (fun z : EuclideanSpace ℝ (Fin 2) ↦ x + z) :=
    (Homeomorph.addLeft x).measurableEmbedding
  have hh_meas : AEStronglyMeasurable h volume :=
    hf.comp_quasiMeasurePreserving hadd_mp.quasiMeasurePreserving
  have hh_abs_int : Integrable (fun z ↦ ‖z‖⁻¹ * |h z|) volume := by
    have hcomp := (hadd_mp.integrable_comp_emb hadd_emb
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖⁻¹ * |f y|)).mpr h_int
    refine hcomp.congr (.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply, h]
    rw [sub_add_cancel_left, norm_neg]
  have hh_eq_riesz : ∫ y : EuclideanSpace ℝ (Fin 2), ‖x - y‖⁻¹ * f y = ∫ z, ‖z‖⁻¹ * h z := by
    rw [← hadd_mp.integral_comp hadd_emb (fun y ↦ ‖x - y‖⁻¹ * f y)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [h]
    rw [sub_add_cancel_left, norm_neg]
  have h_sph := integral_sphere_line_eq_two_mul_integral_inv_norm hh_meas hh_abs_int
  have h_rot :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ t : ℝ, h (t • perpUnit2 u.val)) ∂Measure.toSphere volume) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ t : ℝ, h (t • u.val)) ∂Measure.toSphere volume :=
    integral_toSphere_linearIsometryEquiv perpUnit2Isometry (fun u ↦ ∫ t : ℝ, h (t • u.val))
  have h_shift : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫ t : ℝ, h (t • perpUnit2 u.val)) = realRadonTransform f u ⟪x, u.val⟫_ℝ := fun u ↦ by
    rw [realRadonTransform_apply]
    let t₀ : ℝ := ⟪x, perpUnit2 u.val⟫_ℝ
    have heq : (fun t : ℝ ↦ h (t • perpUnit2 u.val)) =
        fun t : ℝ ↦ f (⟪x, u.val⟫_ℝ • u.val + (t₀ + t) • perpUnit2 u.val) := by
      ext t
      dsimp only [h]
      conv_lhs => rw [← inner_smul_add_inner_perpUnit2 x u, add_assoc, ← add_smul]
    rw [heq, integral_add_left_eq_self
      (fun r : ℝ ↦ f (⟪x, u.val⟫_ℝ • u.val + r • perpUnit2 u.val)) t₀]
  have h_dual_eq : realDualRadonTransform (realRadonTransform f) x =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ t : ℝ, h (t • perpUnit2 u.val)) ∂Measure.toSphere volume := by
    rw [realDualRadonTransform_apply]
    exact integral_congr_ae (.of_forall fun u ↦ (h_shift u).symm)
  rw [h_dual_eq, h_rot, h_sph, hh_eq_riesz]

/-- Continuity of the real planar dual Radon transform $R^* g$ whenever $g$ is uniformly bounded,
$s \mapsto g(u, s)$ is continuous for each $u \in \mathbb{S}^1$, and
$u \mapsto g(u, \langle x, u \rangle)$ is a.e. strongly measurable for every
$x \in \mathbb{R}^2$. -/
theorem continuous_realDualRadonTransform
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg_meas : ∀ x : EuclideanSpace ℝ (Fin 2),
      AEStronglyMeasurable (fun u ↦ g u ⟪x, u.val⟫_ℝ) (Measure.toSphere volume))
    (hg_cont : ∀ u, Continuous (g u)) {M : ℝ} (hg_bdd : ∀ u s, |g u s| ≤ M) :
    Continuous (realDualRadonTransform g) := by
  rw [realDualRadonTransform_def g]
  refine continuous_of_dominated (bound := fun _ ↦ M) hg_meas
    (fun x ↦ .of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hg_bdd u ⟪x, u.val⟫_ℝ)
    (integrable_const M) (.of_forall fun u ↦ ?_)
  exact (hg_cont u).comp (continuous_id.inner continuous_const)

private lemma ae_comp_inner_of_ae_radonMeasure2
    {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ}
    (huv : u =ᵐ[radonMeasure2] v) :
    (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        u (p.2, ⟪p.1, p.2.val⟫_ℝ)) =ᵐ[volume.prod (Measure.toSphere volume)]
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        v (p.2, ⟪p.1, p.2.val⟫_ℝ)) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null huv
  let indN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have h_ind_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        indN (p.2, ⟪p.1, p.2.val⟫_ℝ)) :=
    hindN.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))
  have h_zero : ∫⁻ p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      indN (p.2, ⟪p.1, p.2.val⟫_ℝ) ∂(volume.prod (Measure.toSphere volume)) = 0 := by
    rw [lintegral_prod_symm _ h_ind_meas.aemeasurable]
    have hN_slices : ∀ᵐ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
        ∂Measure.toSphere volume, ∫⁻ s : ℝ, indN (dir, s) = 0 :=
      (lintegral_eq_zero_iff hindN.lintegral_prod_right').mp <| by
        rw [← lintegral_prod _ hindN.aemeasurable, ← radonMeasure2_def,
          lintegral_indicator_one hN_meas, hN_zero]
    refine (lintegral_eq_zero_iff (h_ind_meas.comp measurable_swap).lintegral_prod_right').mpr
      (hN_slices.mono fun dir hdir ↦ ?_)
    change ∫⁻ x : EuclideanSpace ℝ (Fin 2), indN (dir, ⟪x, dir.val⟫_ℝ) = 0
    rw [← (measurePreserving_planarFrameEquiv dir).lintegral_comp_emb
      (planarFrameEquiv dir).measurableEmbedding (fun x ↦ indN (dir, ⟪x, dir.val⟫_ℝ))]
    simp_rw [inner_planarFrameEquiv]
    have h_pm : Measurable (fun a : ℝ × ℝ ↦ indN (dir, a.1)) :=
      hindN.comp (measurable_const.prodMk measurable_fst)
    rw [lintegral_prod _ h_pm.aemeasurable]
    exact (lintegral_eq_zero_iff h_pm.lintegral_prod_right').mpr
      (((lintegral_eq_zero_iff (hindN.comp (measurable_const.prodMk measurable_id))).mp hdir).mono
        fun s hs ↦ by simpa using hs)
  refine ((lintegral_eq_zero_iff h_ind_meas).mp h_zero).mono fun p hp ↦ by_contra fun hne ↦ by
    have hmem : (p.2, ⟪p.1, p.2.val⟫_ℝ) ∈ N := hN_sub hne
    simp [indN, Set.indicator_of_mem hmem] at hp

private lemma lintegral_ball_comp_inner_lt_top
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume)
    (hRf : AEStronglyMeasurable (Function.uncurry (realRadonTransform f)) radonMeasure2)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hw_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      w x ≤ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun _ ↦ ENNReal.ofReal M) x) :
    (∫⁻ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          w x * ‖hRf.mk (Function.uncurry (realRadonTransform f)) (dir, ⟪x, dir.val⟫_ℝ)‖ₑ)
        ∂Measure.toSphere volume) < ⊤ := by
  let g₀ := hRf.mk (Function.uncurry (realRadonTransform f))
  have hg₀_meas : StronglyMeasurable g₀ := hRf.stronglyMeasurable_mk
  have h_slice : ∀ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), w x * ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ) ≤
        ENNReal.ofReal (2 * R * M) * ∫⁻ s : ℝ, ‖g₀ (dir, s)‖ₑ := fun dir ↦ by
    rw [← (measurePreserving_planarFrameEquiv dir).lintegral_comp_emb
      (planarFrameEquiv dir).measurableEmbedding
      (fun x ↦ w x * ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ)]
    have h_le_box : ∀ q : ℝ × ℝ,
        w (planarFrameEquiv dir q) * ‖g₀ (dir, ⟪planarFrameEquiv dir q, dir.val⟫_ℝ)‖ₑ ≤
          (Set.Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal M) q.2 * ‖g₀ (dir, q.1)‖ₑ := by
      intro q
      rw [inner_planarFrameEquiv]
      gcongr
      refine (hw_le _).trans ?_
      by_cases hq2 : q.2 ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hq2]
        exact Set.indicator_le_self _ _ _
      · rw [Set.indicator_of_notMem hq2, Set.indicator_of_notMem]
        intro hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hq2_sq : q.2 ^ 2 ≤ R ^ 2 := by
          have hnorm : ‖planarFrameEquiv dir q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
            norm_smul_add_smul_perpUnit2_sq dir q.1 q.2
          have hsq : ‖planarFrameEquiv dir q‖ ^ 2 ≤ R ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (planarFrameEquiv dir q)]) hmem
          linarith [sq_nonneg q.1]
        exact hq2 (abs_le.mp ((sq_le_sq.mp hq2_sq).trans_eq (abs_of_nonneg hR)))
    refine (lintegral_mono h_le_box).trans ?_
    have hm_box : Measurable (fun q : ℝ × ℝ ↦
        (Set.Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal M) q.2 * ‖g₀ (dir, q.1)‖ₑ) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_snd |>.mul
        ((hg₀_meas.measurable.comp (measurable_const.prodMk measurable_fst)).eNorm)
    rw [lintegral_prod _ hm_box.aemeasurable]
    have h_in_s : ∀ s : ℝ,
        (∫⁻ t : ℝ, (Set.Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal M) t * ‖g₀ (dir, s)‖ₑ) =
          ENNReal.ofReal (2 * R * M) * ‖g₀ (dir, s)‖ₑ := fun s ↦ by
      rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Icc),
        lintegral_indicator measurableSet_Icc, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
        show R - -R = 2 * R by ring, ← ENNReal.ofReal_mul (by positivity), mul_comm M (2 * R)]
    simp_rw [h_in_s, lintegral_const_mul' (ENNReal.ofReal (2 * R * M)) _ ENNReal.ofReal_ne_top]
    exact le_rfl
  refine (lintegral_mono h_slice).trans_lt ?_
  rw [lintegral_const_mul' (ENNReal.ofReal (2 * R * M)) _ ENNReal.ofReal_ne_top,
    ← lintegral_prod _ hg₀_meas.measurable.eNorm.aemeasurable, ← radonMeasure2_def]
  have heq_rad : (∫⁻ p, ‖g₀ p‖ₑ ∂radonMeasure2) =
      ∫⁻ p, ‖Function.uncurry (realRadonTransform f) p‖ₑ ∂radonMeasure2 :=
    lintegral_congr_ae (hRf.ae_eq_mk.symm.mono fun p hp ↦ by dsimp only [g₀]; rw [hp])
  rw [heq_rad, radonMeasure2_def,
    lintegral_prod _ (by simpa only [radonMeasure2_def] using hRf.eNorm)]
  have h_rad_eq : (∫⁻ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ s : ℝ, ‖Function.uncurry (realRadonTransform f) (dir, s)‖ₑ)
        ∂Measure.toSphere volume) =
      ∫⁻ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ s : ℝ, ‖radonTransform (fun y ↦ (f y : ℂ)) dir.val s‖ₑ) ∂Measure.toSphere volume := by
    refine lintegral_congr fun dir ↦ lintegral_congr fun s ↦ ?_
    dsimp only [Function.uncurry_apply_pair]
    rw [radonTransform_ofReal_eq_realRadonTransform, ← ofReal_norm, ← ofReal_norm,
      Complex.norm_real]
  rw [h_rad_eq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_sphere_radonTransform_lt_top (Complex.ofRealCLM.integrable_comp hf))

/-- For every $f \in L^1(\mathbb{R}^2)$, the normal-operator image $R^* R f$ is locally
integrable on $\mathbb{R}^2$. -/
theorem locallyIntegrable_realDualRadonTransform_realRadonTransform
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume) :
    LocallyIntegrable (realDualRadonTransform (realRadonTransform f)) volume := by
  have hRf := aestronglyMeasurable_realRadonTransform hf.aestronglyMeasurable
  have h_meas := aestronglyMeasurable_realDualRadonTransform hRf
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R : ℝ := max R₀ 0
  have hR : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  refine (IntegrableOn.mono_set ?_ hR).mono_set le_rfl
  refine ⟨h_meas.restrict, ?_⟩
  let g₀ := hRf.mk (Function.uncurry (realRadonTransform f))
  have h_ae_dual : realDualRadonTransform (realRadonTransform f) =ᵐ[volume]
      realDualRadonTransform (Function.curry g₀) :=
    ae_realDualRadonTransform_congr hRf.ae_eq_mk
  have h_norm_le :
      (∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          ‖realDualRadonTransform (realRadonTransform f) x‖ₑ) =
        ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          ‖realDualRadonTransform (Function.curry g₀) x‖ₑ :=
    lintegral_congr_ae (ae_restrict_of_ae (h_ae_dual.mono fun x hx ↦ by dsimp only; rw [hx]))
  rw [HasFiniteIntegral, h_norm_le]
  have hg₀_meas : StronglyMeasurable g₀ := hRf.stronglyMeasurable_mk
  have h_comp_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖g₀ (p.2, ⟪p.1, p.2.val⟫_ℝ)‖ₑ) :=
    (hg₀_meas.measurable.comp (measurable_snd.prodMk
      (Continuous.measurable (by fun_prop)))).eNorm
  have h_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖realDualRadonTransform (Function.curry g₀) x‖ₑ ≤
        ∫⁻ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ ∂Measure.toSphere volume := fun x ↦ by
    rw [realDualRadonTransform_apply]
    exact eNorm_integral_le_lintegral_eNorm _
  refine (setLIntegral_mono' measurableSet_closedBall fun x _ ↦ h_pt x).trans_lt ?_
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun _ ↦ 1)
  have hχ_meas : Measurable χ := measurable_const.indicator measurableSet_closedBall
  have h_swap :
      (∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          ∫⁻ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ ∂Measure.toSphere volume) =
        ∫⁻ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ x : EuclideanSpace ℝ (Fin 2), χ x * ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ)
          ∂Measure.toSphere volume := by
    rw [← lintegral_indicator measurableSet_closedBall]
    have hl : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (Metric.closedBall 0 R).indicator
          (fun x ↦ ∫⁻ dir, ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ ∂Measure.toSphere volume) x) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ∫⁻ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            χ x * ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ ∂Measure.toSphere volume := by
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
      · simp [χ, Set.indicator_of_mem hx]
      · simp [χ, Set.indicator_of_notMem hx]
    rw [hl, lintegral_lintegral_swap ((hχ_meas.comp measurable_fst).mul h_comp_meas).aemeasurable]
  rw [h_swap]
  exact lintegral_ball_comp_inner_lt_top hf hRf (le_max_right R₀ 0) zero_le_one
    (fun x ↦ le_of_eq (by simp only [χ, ENNReal.ofReal_one]; rfl))

end PlanarNormalRiesz

section PlancherelRadon

/-- One-dimensional Plancherel inner-product bridge on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$:
$\int_{\mathbb{R}} u(s)\,\overline{v(s)}\,ds =
\int_{\mathbb{R}} \mathcal{F} u(\sigma)\,\overline{\mathcal{F} v(\sigma)}\,d\sigma$. -/
theorem integral_mul_conj_eq_integral_fourier {u v : ℝ → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) :
    ∫ s : ℝ, u s * starRingEnd ℂ (v s) = ∫ σ : ℝ, 𝓕 u σ * starRingEnd ℂ (𝓕 v σ) := by
  have hinner := (MeasureTheory.Lp.inner_fourier_eq (hv₂.toLp v) (hu₂.toLp u)).symm
  rw [L2.inner_def, L2.inner_def] at hinner
  have hlhs : (∫ s : ℝ, ⟪(hv₂.toLp v) s, (hu₂.toLp u) s⟫_ℂ) =
      ∫ s : ℝ, u s * starRingEnd ℂ (v s) := by
    refine integral_congr_ae ?_
    filter_upwards [hv₂.coeFn_toLp, hu₂.coeFn_toLp] with s hsv hsu
    rw [hsv, hsu, RCLike.inner_apply, mul_comm]
  have hrhs : (∫ σ : ℝ, ⟪(𝓕 (hv₂.toLp v) : Lp ℂ 2 volume) σ,
      (𝓕 (hu₂.toLp u) : Lp ℂ 2 volume) σ⟫_ℂ) =
      ∫ σ : ℝ, 𝓕 u σ * starRingEnd ℂ (𝓕 v σ) := by
    refine integral_congr_ae ?_
    filter_upwards [hv₁.coeFn_fourier_toLp hv₂, hu₁.coeFn_fourier_toLp hu₂] with σ hfv hfu
    rw [hfv, hfu, RCLike.inner_apply, mul_comm]
  exact hlhs.symm.trans (hinner.trans hrhs)

/-- For $f \in L^{4/3}(\mathbb{R}^2)$, the Radon slice $s \mapsto R f(u, s)$ belongs to
$L^2(\mathbb{R})$ for $\sigma$-almost every $u \in \mathbb{S}^1$. -/
theorem ae_memLp_two_realRadonTransform_of_memLp_four_thirds
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume) :
    ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
      MemLp (realRadonTransform f u) 2 volume := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_realRadonTransform_l43_to_l2
  have hRf_sm : AEStronglyMeasurable (Function.uncurry (realRadonTransform f)) radonMeasure2 :=
    aestronglyMeasurable_realRadonTransform hf.aestronglyMeasurable
  have h_norm_lt : eLpNorm (Function.uncurry (realRadonTransform f)) 2 radonMeasure2 < ⊤ :=
    (hC f hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)
  have hRf_mem : MemLp (Function.uncurry (realRadonTransform f)) 2 radonMeasure2 :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr h_norm_lt
  have hsq_int : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      realRadonTransform f p.1 p.2 ^ 2) ((Measure.toSphere volume).prod volume) := by
    rw [← radonMeasure2_def]
    exact (memLp_two_iff_integrable_sq hRf_sm).mp hRf_mem
  have h_ae_meas :
      ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
        AEStronglyMeasurable (realRadonTransform f u) volume := by
    let g₀ := hRf_sm.mk (Function.uncurry (realRadonTransform f))
    have h_ae_prod : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦ g₀ p) =ᵐ[
        (Measure.toSphere volume).prod volume] Function.uncurry (realRadonTransform f) := by
      rw [← radonMeasure2_def]
      exact hRf_sm.ae_eq_mk.symm
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae_prod] with u hu
    exact (hRf_sm.stronglyMeasurable_mk.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr hu
  filter_upwards [h_ae_meas, hsq_int.prod_right_ae] with u hum husq
  exact (memLp_two_iff_integrable_sq hum).mpr husq

private lemma ray_scaling_invSqrtSymbol_mul
    (P : EuclideanSpace ℝ (Fin 2) → ℂ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {σ : ℝ} (hσ : 0 < σ) :
    σ • ((TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) (σ • u.val) : ℂ) * P (σ • u.val)) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * P (σ • u.val) := by
  rw [Complex.real_smul, fractionalLaplacianSymbol_neg_one_half, norm_smul,
    norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hσ.le, mul_inv_rev,
    Complex.ofReal_mul, Complex.ofReal_inv]
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  calc
    (σ : ℂ) * (((σ : ℂ)⁻¹ * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)) * P (σ • u.val))
      = ((σ : ℂ) * (σ : ℂ)⁻¹) * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * P (σ • u.val) := by ring
    _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * P (σ • u.val) := by
        rw [mul_inv_cancel₀ hσc, one_mul]

private lemma realRadonTransform_slice_mul_eq_add_ray
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfC₁ : Integrable (fun x ↦ (f x : ℂ)) volume)
    (hgC₁ : Integrable (fun x ↦ (g x : ℂ)) volume)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hf2 : MemLp (realRadonTransform f u) 2 volume)
    (hg2 : MemLp (realRadonTransform g u) 2 volume)
    (hpos : IntegrableOn (fun σ : ℝ ↦
      (𝓕 (fun x ↦ (f x : ℂ)) (σ • u.val) *
        starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) (σ • u.val)))) (Set.Ioi 0) volume)
    (hneg : IntegrableOn (fun σ : ℝ ↦
      (𝓕 (fun x ↦ (f x : ℂ)) (σ • (-u.val)) *
        starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) (σ • (-u.val))))) (Set.Ioi 0) volume) :
    ((∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s : ℝ) : ℂ) =
      (∫ σ in Set.Ioi (0 : ℝ), 𝓕 (fun x ↦ (f x : ℂ)) (σ • u.val) *
        starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) (σ • u.val))) +
        ∫ σ in Set.Ioi (0 : ℝ), 𝓕 (fun x ↦ (f x : ℂ)) (σ • (-u.val)) *
          starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) (σ • (-u.val))) := by
  let fC : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (f x : ℂ)
  let gC : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (g x : ℂ)
  let u₁ : ℝ → ℂ := fun s ↦ (realRadonTransform f u s : ℂ)
  let v₁ : ℝ → ℂ := fun s ↦ (realRadonTransform g u s : ℂ)
  have hu₁ : Integrable u₁ volume :=
    (integrable_radonTransform u.val (by simp) hfC₁).congr
      (.of_forall fun s ↦ radonTransform_ofReal_eq_realRadonTransform f u s)
  have hv₁ : Integrable v₁ volume :=
    (integrable_radonTransform u.val (by simp) hgC₁).congr
      (.of_forall fun s ↦ radonTransform_ofReal_eq_realRadonTransform g u s)
  have h1d := integral_mul_conj_eq_integral_fourier hu₁ (Complex.ofRealCLM.comp_memLp' hf2)
    hv₁ (Complex.ofRealCLM.comp_memLp' hg2)
  have h_real_eq : ((∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s : ℝ) : ℂ) =
      ∫ s : ℝ, u₁ s * starRingEnd ℂ (v₁ s) := by
    calc
      ((∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s : ℝ) : ℂ)
        = ∫ s : ℝ, ((realRadonTransform f u s * realRadonTransform g u s : ℝ) : ℂ) :=
            (integral_ofReal (𝕜 := ℂ)).symm
      _ = ∫ s : ℝ, u₁ s * starRingEnd ℂ (v₁ s) :=
            integral_congr_ae (.of_forall fun s ↦ by simp [u₁, v₁])
  have h_fourier_eq : (∫ σ : ℝ, 𝓕 u₁ σ * starRingEnd ℂ (𝓕 v₁ σ)) =
      ∫ σ : ℝ, 𝓕 fC (σ • u.val) * starRingEnd ℂ (𝓕 gC (σ • u.val)) := by
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    have hu_eq : u₁ = radonTransform fC u.val :=
      funext fun s ↦ (radonTransform_ofReal_eq_realRadonTransform f u s).symm
    have hv_eq : v₁ = radonTransform gC u.val :=
      funext fun s ↦ (radonTransform_ofReal_eq_realRadonTransform g u s).symm
    dsimp only
    rw [hu_eq, hv_eq, fourier_radonTransform u.val (by simp) hfC₁ σ,
      fourier_radonTransform u.val (by simp) hgC₁ σ]
  have hsplit := integral_eq_add_Ioi_neg hpos
    (hneg.congr_fun (fun σ _ ↦ by simp [neg_smul, smul_neg]) measurableSet_Ioi)
  rw [h_real_eq, h1d, h_fourier_eq, hsplit]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
  simp [neg_smul, smul_neg]

/-- **Planar Radon–Fourier Plancherel identity.**
For $f, g \in L^1(\mathbb{R}^2)$ such that $R f(u, \cdot), R g(u, \cdot) \in L^2(\mathbb{R})$
for $\sigma$-almost every $u \in \mathbb{S}^1$ and
$\xi \mapsto \sigma_{-1/2}(\xi)\,\mathcal{F} f_\mathbb{C}(\xi)\,
\overline{\mathcal{F} g_\mathbb{C}(\xi)}$ is integrable on $\mathbb{R}^2$,
$\int_{\mathbb{S}^1} \int_{\mathbb{R}} R f(u, s)\,R g(u, s)\,ds\,d\sigma(u) =
4\pi\,\mathrm{Re}\int_{\mathbb{R}^2} \sigma_{-1/2}(\xi)\,\mathcal{F} f_\mathbb{C}(\xi)\,
\overline{\mathcal{F} g_\mathbb{C}(\xi)}\,d\xi$. -/
theorem integral_realRadonTransform_mul_eq_four_pi_mul_integral_fourier
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : Integrable f volume) (hg₁ : Integrable g volume)
    (hfR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform f u) 2 volume)
    (hgR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform g u) 2 volume)
    (hH : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) *
        𝓕 (fun x ↦ (f x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) ξ)) volume) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s)
        ∂Measure.toSphere volume =
      4 * Real.pi *
        (∫ ξ : EuclideanSpace ℝ (Fin 2),
          (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) *
            𝓕 (fun x ↦ (f x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) ξ)).re := by
  let fC : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (f x : ℂ)
  let gC : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (g x : ℂ)
  have hfC₁ : Integrable fC volume := Complex.ofRealCLM.integrable_comp hf₁
  have hgC₁ : Integrable gC volume := Complex.ofRealCLM.integrable_comp hg₁
  let P : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ 𝓕 fC ξ * starRingEnd ℂ (𝓕 gC ξ)
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) * P ξ
  have hH_eq : H = fun ξ ↦ (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) *
      𝓕 fC ξ * starRingEnd ℂ (𝓕 gC ξ) := by
    ext ξ; dsimp [H, P]; ring
  have hH_int : Integrable H volume := hH_eq ▸ hH
  obtain ⟨hH_prod, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere H hH_int
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h2pi_cancel : (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast; exact mul_inv_cancel₀ h2pi
  let Ray : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ := fun u ↦
    ∫ σ in Set.Ioi (0 : ℝ), P (σ • u.val)
  have hRay_int : Integrable Ray (Measure.toSphere volume) := by
    have h_prod_left : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ∫ r : Set.Ioi (0 : ℝ), H (r.val • u.val) ∂Measure.volumeIoiPow 1)
        (Measure.toSphere volume) := by
      rw [← hdim]
      exact hH_prod.integral_prod_left
    have h_scaled : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Ray u) (Measure.toSphere volume) := by
      refine h_prod_left.congr (.of_forall fun u ↦ ?_)
      dsimp only
      rw [TauCeti.integral_volumeIoiPow 1 (fun σ ↦ H (σ • u.val))]
      have h_inner : (∫ σ in Set.Ioi (0 : ℝ), σ ^ 1 • H (σ • u.val)) =
          ∫ σ in Set.Ioi (0 : ℝ), (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * P (σ • u.val) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
        simpa only [pow_one] using ray_scaling_invSqrtSymbol_mul P u hσ
      rw [h_inner, integral_const_mul]
    refine (h_scaled.const_mul (2 * Real.pi : ℂ)).congr (.of_forall fun u ↦ ?_)
    dsimp only; rw [← mul_assoc, h2pi_cancel, one_mul]
  have h_ae_Ioi : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
      IntegrableOn (fun σ : ℝ ↦ P (σ • u.val)) (Set.Ioi 0) volume := by
    have h_scaled := integrableOn_Ioi_of_prod_volumeIoiPow H
      (fun ξ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * P ξ) hH_prod fun u σ hσ ↦ by
        simpa only [H] using ray_scaling_invSqrtSymbol_mul P u hσ
    filter_upwards [h_scaled] with u hu
    refine IntegrableOn.congr_fun (hu.const_mul (2 * Real.pi : ℂ)) (fun σ _ ↦ ?_)
      measurableSet_Ioi
    rw [← mul_assoc, h2pi_cancel, one_mul]
  let Oneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))
  have hneg_mp := measurePreserving_toSphere_linearIsometryEquiv Oneg
  have hRay_neg_int : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      Ray ⟨-u.val, by simp⟩) (Measure.toSphere volume) :=
    integrable_toSphere_linearIsometryEquiv Oneg hRay_int
  have hRay_neg_eq : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Ray ⟨-u.val, by simp⟩ ∂Measure.toSphere volume) =
      ∫ u, Ray u ∂Measure.toSphere volume :=
    integral_toSphere_linearIsometryEquiv Oneg Ray
  have h_ae_neg_Ioi :
      ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
        IntegrableOn (fun σ : ℝ ↦ P (σ • (-u.val))) (Set.Ioi 0) volume :=
    hneg_mp.quasiMeasurePreserving.ae h_ae_Ioi
  have h_slice_C :
      ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
        ((∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s : ℝ) : ℂ) =
          Ray u + Ray ⟨-u.val, by simp⟩ := by
    filter_upwards [hfR₂, hgR₂, h_ae_Ioi, h_ae_neg_Ioi] with u hf2 hg2 hpos hneg
    exact realRadonTransform_slice_mul_eq_add_ray hfC₁ hgC₁ hf2 hg2 hpos hneg
  have h_polar_Ray : (∫ ξ : EuclideanSpace ℝ (Fin 2), H ξ) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ u, Ray u ∂Measure.toSphere volume := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi H hH_int]
    have h_in : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫ σ in Set.Ioi (0 : ℝ),
          σ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) • H (σ • u.val)) =
          (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Ray u := fun u ↦ by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
      simpa only [hdim, pow_one] using ray_scaling_invSqrtSymbol_mul P u hσ
    simp_rw [h_in]
    exact integral_const_mul _ _
  have hC_eq :
      ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s)
            ∂Measure.toSphere volume : ℝ) : ℂ) =
        (4 * Real.pi : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin 2), H ξ := by
    calc
      ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s)
            ∂Measure.toSphere volume : ℝ) : ℂ)
        = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ((∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s : ℝ) : ℂ)
              ∂Measure.toSphere volume := (integral_ofReal (𝕜 := ℂ)).symm
      _ = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (Ray u + Ray ⟨-u.val, by simp⟩) ∂Measure.toSphere volume :=
            integral_congr_ae h_slice_C
      _ = 2 * ∫ u, Ray u ∂Measure.toSphere volume := by
            rw [integral_add hRay_int hRay_neg_int, hRay_neg_eq, ← two_mul]
      _ = (4 * Real.pi : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin 2), H ξ := by
            rw [h_polar_Ray, ← mul_assoc]
            have hcoef : (4 * Real.pi : ℂ) * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) = 2 := by
              push_cast; field_simp [h2pi]; ring
            rw [hcoef]
  have h_re := congrArg Complex.re hC_eq
  simp only [Complex.ofReal_re] at h_re
  have h_re' : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫ s : ℝ, realRadonTransform f u s * realRadonTransform g u s)
        ∂Measure.toSphere volume) =
      ((4 * Real.pi : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin 2), H ξ).re := h_re
  simpa only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hH_eq]
    using h_re'

end PlancherelRadon

section NormalOperator

private lemma realRadonTransform_hasCompactSupport_of_hasCompactSupport
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∃ (R M : ℝ), 0 < R ∧ 0 ≤ M ∧ (∀ x, R < ‖x‖ → φ x = 0) ∧ (∀ x, |φ x| ≤ M) ∧
      (∀ u, Continuous (realRadonTransform φ u)) ∧
      (∀ u, MemLp (realRadonTransform φ u) 2 volume) := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by linarith [le_max_right R₀ 0]
  have hφ_zero : ∀ x : EuclideanSpace ℝ (Fin 2), R - 1 < ‖x‖ → φ x = 0 := by
    intro x hx
    by_contra hne
    have hball := hR₀ (subset_tsupport φ (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    linarith [le_max_left R₀ 0]
  have hφ_zero_R : ∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ → φ x = 0 := fun x hx ↦
    hφ_zero x (by linarith)
  obtain ⟨M₀, hM₀⟩ := hφ_supp.isCompact.bddAbove_image hφ_cont.abs.continuousOn
  let M : ℝ := max M₀ 0
  have hφ_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), |φ x| ≤ M := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left M₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_right M₀ 0
  have h_eq_ivl : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
      realRadonTransform φ u s = ∫ t in -R..R, φ (s • u.val + t • perpUnit2 u.val) := fun u s ↦ by
    rw [realRadonTransform_apply, intervalIntegral.integral_of_le (by linarith),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc (-R) R
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hgt : R - 1 < |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt] at ht
        rcases ht with h1 | h2
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl (by linarith))
      have hnorm : R - 1 < ‖s • u.val + t • perpUnit2 u.val‖ := by
        have hsq : (R - 1) ^ 2 < ‖s • u.val + t • perpUnit2 u.val‖ ^ 2 := by
          rw [norm_smul_add_smul_perpUnit2_sq]
          have ht2 : (R - 1) ^ 2 < |t| ^ 2 := sq_lt_sq' (by linarith [le_max_right R₀ 0]) hgt
          rw [sq_abs] at ht2
          linarith [sq_nonneg s]
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
      exact hφ_zero _ hnorm
  have hR_zero : ∀ u s, R < |s| → realRadonTransform φ u s = 0 := fun u s hs ↦ by
    rw [realRadonTransform_apply]
    have hzero : ∀ t : ℝ, φ (s • u.val + t • perpUnit2 u.val) = 0 := fun t ↦ by
      have hs2 : R ^ 2 < |s| ^ 2 := sq_lt_sq' (by linarith) hs
      rw [sq_abs] at hs2
      have hnorm : R < ‖s • u.val + t • perpUnit2 u.val‖ := by
        have hsq : R ^ 2 < ‖s • u.val + t • perpUnit2 u.val‖ ^ 2 := by
          rw [norm_smul_add_smul_perpUnit2_sq]; linarith [sq_nonneg t]
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
      exact hφ_zero_R _ hnorm
    have hzero' : (fun t : ℝ ↦ φ (s • u.val + t • perpUnit2 u.val)) = fun _ ↦ 0 := funext hzero
    rw [hzero', integral_zero]
  have hR_cont : ∀ u, Continuous (realRadonTransform φ u) := fun u ↦ by
    rw [funext (h_eq_ivl u)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ φ (s • u.val + t • perpUnit2 u.val))
      (hφ_cont.comp ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const))) (-R) R
  have hR_memLp : ∀ u, MemLp (realRadonTransform φ u) 2 volume := fun u ↦ by
    have hsupp : HasCompactSupport (realRadonTransform φ u) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun s hs ↦ by
          by_contra hc
          have habs : R < |s| := by
            rw [Set.mem_Icc, not_and_or] at hc
            rcases hc with h1 | h2
            · exact lt_abs.mpr (Or.inr (by linarith))
            · exact lt_abs.mpr (Or.inl (by linarith))
          exact hs (hR_zero u s habs)
    exact (hR_cont u).memLp_of_hasCompactSupport hsupp
  exact ⟨R, M, hR_pos, le_max_right M₀ 0, hφ_zero_R, hφ_bdd, hR_cont, hR_memLp⟩

private lemma integrable_mul_realRadonTransform_inner
    {f φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₁ : Integrable f volume) (hφ_cont : Continuous φ)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hφ_zero : ∀ x, R < ‖x‖ → φ x = 0) (hφ_bdd : ∀ x, |φ x| ≤ M) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        φ p.1 * realRadonTransform f p.2 ⟪p.1, p.2.val⟫_ℝ)
      (volume.prod (Measure.toSphere volume)) := by
  have hRf := aestronglyMeasurable_realRadonTransform hf₁.aestronglyMeasurable
  let g₀ := hRf.mk (Function.uncurry (realRadonTransform f))
  have h_ae_comp := ae_comp_inner_of_ae_radonMeasure2 hRf.ae_eq_mk
  have hg₀_meas : StronglyMeasurable g₀ := hRf.stronglyMeasurable_mk
  have h_prod_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        φ p.1 * g₀ (p.2, ⟪p.1, p.2.val⟫_ℝ))
      (volume.prod (Measure.toSphere volume)) :=
    (hφ_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((hg₀_meas.measurable.comp (measurable_snd.prodMk
        (Continuous.measurable (by fun_prop)))).aestronglyMeasurable)
  have hm_enorm : Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ‖φ p.1‖ₑ * ‖g₀ (p.2, ⟪p.1, p.2.val⟫_ℝ)‖ₑ) :=
    (hφ_cont.measurable.comp measurable_fst).eNorm.mul
      ((hg₀_meas.measurable.comp (measurable_snd.prodMk
        (Continuous.measurable (by fun_prop)))).eNorm)
  have h_lint : (∫⁻ p : EuclideanSpace ℝ (Fin 2) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖φ p.1 * g₀ (p.2, ⟪p.1, p.2.val⟫_ℝ)‖ₑ
          ∂(volume.prod (Measure.toSphere volume))) < ⊤ := by
    simp_rw [eNorm_mul]
    have hm_enorm' : Measurable
        (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ‖φ p.1‖ₑ * ‖g₀ (p.2, ⟪p.1, p.2.val⟫_ℝ)‖ₑ) := hm_enorm
    rw [lintegral_prod_symm _ hm_enorm'.aemeasurable]
    change (∫⁻ (dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ∫⁻ (x : EuclideanSpace ℝ (Fin 2)),
          ‖φ x‖ₑ * ‖g₀ (dir, ⟪x, dir.val⟫_ℝ)‖ₑ ∂volume ∂Measure.toSphere volume) < ⊤
    refine lintegral_ball_comp_inner_lt_top hf₁ hRf hR.le hM fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
    · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hφ_bdd x)
    · rw [Set.indicator_of_notMem hx]
      have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [hφ_zero x hgt, eNorm_zero]
  have hg₀_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        φ p.1 * g₀ (p.2, ⟪p.1, p.2.val⟫_ℝ))
      (volume.prod (Measure.toSphere volume)) := ⟨h_prod_meas, h_lint⟩
  refine hg₀_int.congr (h_ae_comp.symm.mono fun p hp ↦ ?_)
  dsimp only [g₀, Function.uncurry_apply_pair] at hp ⊢
  rw [hp]

/-- Weak pairing identity for the planar Radon normal operator: for any $f \in L^1(\mathbb{R}^2)$
with $R f(u, \cdot) \in L^2(\mathbb{R})$ a.e. and integrable symbol-weighted Fourier
transform $\sigma_{-1/2} \mathcal{F} f_\mathbb{C} \in L^1(\mathbb{R}^2)$, and any continuous
compactly supported test function $\varphi : \mathbb{R}^2 \to \mathbb{R}$,
$\int_{\mathbb{R}^2} \varphi(x) (R^* R f)(x)\,dx =
4\pi \int_{\mathbb{R}^2} \varphi(x)\,(-\Delta)^{-1/2} f(x)\,dx$. -/
theorem integral_mul_realDualRadonTransform_realRadonTransform_eq
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : Integrable f volume)
    (hfR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform f u) 2 volume)
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun x ↦ (f x : ℂ)) ξ) volume)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    ∫ x, φ x * realDualRadonTransform (realRadonTransform f) x =
      4 * Real.pi * ∫ x, φ x * invSqrtLaplacian f x := by
  obtain ⟨R, M, hR, hM, hφ_zero, hφ_bdd, _, hφR₂⟩ :=
    realRadonTransform_hasCompactSupport_of_hasCompactSupport hφ_cont hφ_supp
  have hφ₁ : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have hfC₁ : Integrable (fun x ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf₁
  have hφC₁ : Integrable (fun x ↦ (φ x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hφ₁
  have h_adj := integral_mul_realDualRadonTransform_iterated
    (integrable_mul_realRadonTransform_inner hf₁ hφ_cont hR hM hφ_zero hφ_bdd)
  have h_planch_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) *
        𝓕 (fun x ↦ (φ x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x ↦ (f x : ℂ)) ξ)) volume := by
    let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun x ↦ (f x : ℂ)) ξ
    have hG_conj : Integrable (fun ξ ↦ starRingEnd ℂ (G ξ)) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hG
    have h_norm_int := hG_conj.mul_bdd hφC₁.continuous_fourier.aestronglyMeasurable
      (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm _ ξ)
    refine h_norm_int.congr (.of_forall fun ξ ↦ ?_)
    simp only [G, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  have h_planch := integral_realRadonTransform_mul_eq_four_pi_mul_integral_fourier
    hφ₁ hf₁ (.of_forall hφR₂) hfR₂ h_planch_int
  have h_conj_fourier : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      starRingEnd ℂ (𝓕 (fun x ↦ (φ x : ℂ)) ξ) = 𝓕⁻ (fun x ↦ (φ x : ℂ)) ξ := fun ξ ↦ by
    rw [Real.fourier_eq, Real.fourierInv_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) • 𝓕 (fun x ↦ (f x : ℂ)) ξ
  have h_fubini := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (V := EuclideanSpace ℝ (Fin 2)) (W := EuclideanSpace ℝ (Fin 2)) (F := ℂ)
    (e := Real.fourierChar) (μ := volume) (ν := volume) (L := -innerₗ (EuclideanSpace ℝ (Fin 2)))
    Real.continuous_fourierChar (continuous_inner.neg) hG hφC₁
  have h_flip : (-innerₗ (EuclideanSpace ℝ (Fin 2))).flip = -innerₗ (EuclideanSpace ℝ (Fin 2)) := by
    ext x y
    simp [LinearMap.flip_apply, real_inner_comm]
  rw [h_flip] at h_fubini
  have h_fubini_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
      (φ x : ℂ) * invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ * 𝓕⁻ (fun x ↦ (φ x : ℂ)) ξ := by
    calc
      (∫ x : EuclideanSpace ℝ (Fin 2), (φ x : ℂ) * invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x)
        = ∫ x : EuclideanSpace ℝ (Fin 2),
            VectorFourier.fourierIntegral Real.fourierChar volume
              (-innerₗ (EuclideanSpace ℝ (Fin 2))) G x • (φ x : ℂ) := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [invSqrtLaplacianC_apply, smul_eq_mul, mul_comm]; rfl
      _ = ∫ ξ : EuclideanSpace ℝ (Fin 2),
            G ξ • VectorFourier.fourierIntegral Real.fourierChar volume
              (-innerₗ (EuclideanSpace ℝ (Fin 2))) (fun y ↦ (φ y : ℂ)) ξ := h_fubini
      _ = ∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ * 𝓕⁻ (fun x ↦ (φ x : ℂ)) ξ := by
            refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
            dsimp only
            rw [smul_eq_mul]; rfl
  have h_re_match :
      (∫ ξ : EuclideanSpace ℝ (Fin 2),
          (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) *
            𝓕 (fun x ↦ (φ x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x ↦ (f x : ℂ)) ξ)).re =
        ∫ x : EuclideanSpace ℝ (Fin 2), φ x * invSqrtLaplacian f x := by
    have h_conj_int : (∫ ξ : EuclideanSpace ℝ (Fin 2),
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) *
          𝓕 (fun x ↦ (φ x : ℂ)) ξ * starRingEnd ℂ (𝓕 (fun x ↦ (f x : ℂ)) ξ)).re =
        (∫ ξ : EuclideanSpace ℝ (Fin 2), G ξ * 𝓕⁻ (fun x ↦ (φ x : ℂ)) ξ).re := by
      rw [← Complex.conj_re, ← integral_conj]
      congr 1
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [G, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj, h_conj_fourier]
      ring
    have h_prod_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (φ x : ℂ) * invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x) volume := by
      refine Integrable.mul_bdd hφC₁ (continuous_invSqrtLaplacianC hG).aestronglyMeasurable
        (c := ∫ ξ, ‖G ξ‖) (.of_forall fun x ↦ ?_)
      rw [invSqrtLaplacianC_apply, Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm G (-x)
    have h_re_comm : (∫ x : EuclideanSpace ℝ (Fin 2),
        (φ x : ℂ) * invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x).re =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          ((φ x : ℂ) * invSqrtLaplacianC (fun y ↦ (f y : ℂ)) x).re :=
      (Complex.reCLM.integral_comp_comm h_prod_int).symm
    rw [h_conj_int, ← h_fubini_eq, h_re_comm]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.re_ofReal_mul, invSqrtLaplacian_eq_re_invSqrtLaplacianC]
  rw [h_adj, h_planch, h_re_match]

/-- **Almost-everywhere Radon normal operator identity** $R^* R f = 4\pi (-\Delta)^{-1/2} f$
on $\mathbb{R}^2$. -/
theorem realDualRadonTransform_realRadonTransform_ae_eq_four_pi_mul_invSqrtLaplacian
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : Integrable f volume)
    (hfR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform f u) 2 volume)
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun x ↦ (f x : ℂ)) ξ) volume) :
    realDualRadonTransform (realRadonTransform f) =ᵐ[volume]
      fun x ↦ 4 * Real.pi * invSqrtLaplacian f x := by
  refine ae_eq_of_integral_contDiff_smul_eq
    (locallyIntegrable_realDualRadonTransform_realRadonTransform hf₁)
    ((continuous_const.mul (continuous_invSqrtLaplacian_of_integrable hG)).locallyIntegrable)
    fun φ hφ_diff hφ_supp ↦ ?_
  simp_rw [smul_eq_mul]
  rw [integral_mul_realDualRadonTransform_realRadonTransform_eq hf₁ hfR₂ hG hφ_diff.continuous
    hφ_supp, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

/-- **Pointwise Radon normal operator identity** $R^* R f(x) = 4\pi (-\Delta)^{-1/2} f(x)$ for
every $x \in \mathbb{R}^2$ whenever $R^* R f$ is continuous on $\mathbb{R}^2$. -/
theorem realDualRadonTransform_realRadonTransform_eq_four_pi_mul_invSqrtLaplacian
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₁ : Integrable f volume)
    (hfR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform f u) 2 volume)
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun x ↦ (f x : ℂ)) ξ) volume)
    (hcont : Continuous (realDualRadonTransform (realRadonTransform f)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    realDualRadonTransform (realRadonTransform f) x = 4 * Real.pi * invSqrtLaplacian f x :=
  congrFun ((hcont.ae_eq_iff_eq volume
    (continuous_const.mul (continuous_invSqrtLaplacian_of_integrable hG))).mp
      (realDualRadonTransform_realRadonTransform_ae_eq_four_pi_mul_invSqrtLaplacian hf₁ hfR₂ hG)) x

/-- Closed-form planar Radon transform of the radial Gaussian $f(x) = e^{-\|x\|^2}$ via
`GaussianInversion.lean`. -/
theorem realRadonTransform_gaussian_eq
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    realRadonTransform (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2)) u s =
      Real.sqrt Real.pi * Real.exp (-s ^ 2) := by
  let z : ℂ := (u.val.ofLp 0 : ℂ) + (u.val.ofLp 1 : ℂ) * Complex.I
  have hz_norm_sq : Complex.normSq z = 1 := by
    have h1 : ‖u.val‖ ^ 2 = 1 := by simp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    simp only [z, Complex.normSq_add_mul_I]
    linarith
  have hz_norm : ‖z‖ = 1 := by rw [Complex.norm_def, hz_norm_sq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  let θ : ℝ := Complex.arg z
  have hu_eq : u.val = planarEuclideanEquiv (planarUnitNormal θ) := by
    ext i
    fin_cases i
    · change u.val.ofLp 0 = (planarEuclideanEquiv (planarUnitNormal θ)).ofLp 0
      have hcos : Real.cos θ = u.val.ofLp 0 := by
        simpa [θ, z, hz_norm] using Complex.cos_arg hz_ne
      rw [planarEuclideanEquiv_ofLp_zero, planarUnitNormal_fst, hcos]
    · change u.val.ofLp 1 = (planarEuclideanEquiv (planarUnitNormal θ)).ofLp 1
      have hsin : Real.sin θ = u.val.ofLp 1 := by
        simpa [θ, z, hz_norm] using Complex.sin_arg z
      rw [planarEuclideanEquiv_ofLp_one, planarUnitNormal_snd, hsin]
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (-‖x‖ ^ 2) : ℂ)) =
      fun v : EuclideanSpace ℝ (Fin 2) ↦ (planarGaussian 1 (planarEuclideanEquiv.symm v) : ℂ) := by
    ext v
    have hnv : ‖v‖ ^ 2 = (planarEuclideanEquiv.symm v).1 ^ 2 +
        (planarEuclideanEquiv.symm v).2 ^ 2 := by
      rw [← norm_planarEuclideanEquiv_pair_sq (planarEuclideanEquiv.symm v),
        ContinuousLinearEquiv.apply_symm_apply]
    simp [planarGaussian_apply, hnv]
  apply Complex.ofReal_injective
  rw [← radonTransform_ofReal_eq_realRadonTransform, hf_eq, hu_eq,
    radonTransform_comp_planarEuclideanEquiv_symm, planarRadonTransform_planarGaussian, div_one,
    neg_one_mul]

/-- Integrability of the radial Gaussian $x \mapsto e^{-\|x\|^2}$ on $\mathbb{R}^2$. -/
theorem integrable_gaussian_two :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2)) volume := by
  have hC1 : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-1 * (‖v‖ : ℂ) ^ 2)) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin 2))
      (b := 1) (by norm_num) 0 0
  refine (Complex.reCLM.integrable_comp hC1).congr (.of_forall fun x ↦ ?_)
  dsimp only [Complex.reCLM_apply]
  norm_cast
  simp

private lemma integrable_inv_norm_mul_gaussian :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖ξ‖⁻¹ * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) volume := by
  refine (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (f := fun r : ℝ ↦ r⁻¹ * Real.exp (-Real.pi ^ 2 * r ^ 2))).mpr ?_
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [hdim]
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi ^ 2)).integrableOn.congr_fun
    (fun r hr ↦ ?_) measurableSet_Ioi
  rw [pow_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private lemma integrable_inv_norm_sub_mul_gaussian (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖⁻¹ * |Real.exp (-‖y‖ ^ 2)|) volume := by
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - y‖⁻¹ * |Real.exp (-‖y‖ ^ 2)|) :=
    ((continuous_const.sub continuous_id).measurable.norm.inv).mul
      (Continuous.measurable (by fun_prop))
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball x 1), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hball_inv : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x‖⁻¹)
        (Metric.ball x 1) volume := by
      rw [TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume) (f := fun r : ℝ ↦ r⁻¹)]
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
        rw [finrank_euclideanSpace, Fintype.card_fin]
      rw [hdim]
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioo
      rw [pow_one, smul_eq_mul, mul_inv_cancel₀ hr.1.ne']
    refine hball_inv.mono' hm.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun y _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      abs_abs, abs_of_pos (Real.exp_pos _), norm_sub_rev]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _))
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖]))
  · refine integrable_gaussian_two.integrableOn.mono' hm.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_
    have hge : 1 ≤ ‖x - y‖ := by
      simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      abs_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hge)

/-- **Non-vacuity and sharpness witness on $\mathbb{R}^2$.**
For the radial Gaussian $f(x) = e^{-\|x\|^2}$, every hypothesis of the Radon normal-operator
identity and Riesz-potential formula holds, $R^* R f(x) = 4\pi (-\Delta)^{-1/2} f(x)$ holds for
every $x \in \mathbb{R}^2$, both sides equal $2\pi^{3/2} = 2 \int_{\mathbb{R}^2} \|y\|^{-1}
e^{-\|y\|^2}\,dy$ at $x = 0$, and the incorrect prefactor $2\pi$ fails at $x = 0$. -/
theorem exists_gaussian_radon_normal_operator_witness :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      Integrable f volume ∧
      (∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        MemLp (realRadonTransform f u) 2 volume) ∧
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
          𝓕 (fun x ↦ (f x : ℂ)) ξ) volume ∧
      Continuous (realDualRadonTransform (realRadonTransform f)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        realDualRadonTransform (realRadonTransform f) x = 4 * Real.pi * invSqrtLaplacian f x) ∧
      realDualRadonTransform (realRadonTransform f) 0 = 2 * Real.pi * Real.sqrt Real.pi ∧
      invSqrtLaplacian f 0 = Real.sqrt Real.pi / 2 ∧
      realDualRadonTransform (realRadonTransform f) 0 =
        2 * ∫ y : EuclideanSpace ℝ (Fin 2), ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖⁻¹ * f y ∧
      realDualRadonTransform (realRadonTransform f) 0 ≠ 2 * Real.pi * invSqrtLaplacian f 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hf₁ : Integrable f volume := integrable_gaussian_two
  have hfR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform f u) 2 volume := by
    refine .of_forall fun u ↦ ?_
    rw [funext (realRadonTransform_gaussian_eq u)]
    refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul Real.pi).congr
      (.of_forall fun s ↦ ?_)
    dsimp only
    symm
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, ← exp_natCast_mul]
    congr 2; ring
  have hf_fourier : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      𝓕 (fun x ↦ (f x : ℂ)) ξ = ((Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    intro ξ
    have hgf := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2))
      (b := 1) (by norm_num) ξ
    have hfn : (fun v : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-1 * (‖v‖ : ℂ) ^ 2)) =
        fun x ↦ (f x : ℂ) := by
      ext x; dsimp [f]; norm_cast; simp
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℂ) = 1 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
    rw [hfn, hdim, div_one, Complex.cpow_one, div_one] at hgf
    rw [hgf]
    push_cast
    ring_nf
  have hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun x ↦ (f x : ℂ)) ξ) volume := by
    have hfC : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (f x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hf₁
    rw [integrable_invSqrtSymbol_smul_fourier_iff hfC]
    have h_eq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (2 * Real.pi * ‖ξ‖)⁻¹ * ‖𝓕 (fun x ↦ (f x : ℂ)) ξ‖) =
        fun ξ ↦ 2⁻¹ * (‖ξ‖⁻¹ * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
      ext ξ
      rw [hf_fourier ξ, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)]
      by_cases hξ : ‖ξ‖ = 0 <;> [simp [hξ]; field_simp [Real.pi_ne_zero, hξ]]
    rw [h_eq]
    exact integrable_inv_norm_mul_gaussian.const_mul 2⁻¹
  have hcont : Continuous (realDualRadonTransform (realRadonTransform f)) := by
    refine continuous_realDualRadonTransform ?_ ?_ (M := Real.sqrt Real.pi) ?_
    · intro x
      have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          realRadonTransform f u ⟪x, u.val⟫_ℝ) =
          fun u ↦ Real.sqrt Real.pi * Real.exp (-⟪x, u.val⟫_ℝ ^ 2) :=
        funext fun u ↦ realRadonTransform_gaussian_eq u _
      rw [heq]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · intro u; rw [funext (realRadonTransform_gaussian_eq u)]; fun_prop
    · intro u s
      rw [realRadonTransform_gaussian_eq u s, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s]))
  have h_all := fun x ↦
    realDualRadonTransform_realRadonTransform_eq_four_pi_mul_invSqrtLaplacian hf₁ hfR₂ hG hcont x
  have h_zero_lhs : realDualRadonTransform (realRadonTransform f) 0 =
      2 * Real.pi * Real.sqrt Real.pi := by
    rw [realDualRadonTransform_apply]
    have h_const : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        realRadonTransform f u ⟪(0 : EuclideanSpace ℝ (Fin 2)), u.val⟫_ℝ) =
        fun _ ↦ Real.sqrt Real.pi := by
      ext u
      rw [inner_zero_left, realRadonTransform_gaussian_eq]
      norm_num
    rw [h_const, integral_const, smul_eq_mul, toSphere_volume_two_real_univ]
  have h_zero_rhs : invSqrtLaplacian f 0 = Real.sqrt Real.pi / 2 := by
    have h_eq4 := (h_all 0).symm.trans h_zero_lhs
    have hpi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    apply mul_left_cancel₀ hpi
    linarith
  have h_riesz_0 : realDualRadonTransform (realRadonTransform f) 0 =
      2 * ∫ y : EuclideanSpace ℝ (Fin 2), ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖⁻¹ * f y :=
    realDualRadonTransform_realRadonTransform_eq_two_mul_riesz_integral
      hf₁.aestronglyMeasurable 0 (integrable_inv_norm_sub_mul_gaussian 0)
  have h_neq_two_pi : realDualRadonTransform (realRadonTransform f) 0 ≠
      2 * Real.pi * invSqrtLaplacian f 0 := by
    rw [h_zero_lhs, h_zero_rhs]
    have hpos : 0 < Real.pi * Real.sqrt Real.pi :=
      mul_pos Real.pi_pos (Real.sqrt_pos.mpr Real.pi_pos)
    linarith
  exact ⟨f, hf₁, hfR₂, hG, hcont, h_all, h_zero_lhs, h_zero_rhs, h_riesz_0, h_neq_two_pi⟩

end NormalOperator

end MeasureTheory

module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.IntegralEquation.IntegroDifferential.Convolution
import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Compactly Fourier-Supported Schwartz Functions and $L^1 + L^2$ Inversion

On a finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E$ equipped
with Lebesgue measure and a complex normed or Hilbert space $H$, this module studies the subspace
$\mathcal{F}_B^{-1} C_c^\infty(E; H) \subseteq \mathcal{S}(E; H)$ of Schwartz functions whose
angular-frequency Bochner–Fourier transform is compactly supported, together with the well-defined
inverse Bochner–Fourier transform on $L^1(E; H) + L^2(E; H)$.

## Main declarations

* `SchwartzMap.bochnerFourierCLM`, `SchwartzMap.bochnerFourierInvCLM`: continuous
  $\mathbb{C}$-linear Bochner–Fourier and inverse Bochner–Fourier operators on $\mathcal{S}(E, H)$,
  with mutual inversion when $H$ is complete.
* `SchwartzMap.HasCompactFourierSupport`, `SchwartzMap.compactFourierSubspace`,
  `SchwartzMap.ofCompactFourier`: predicate, $\mathbb{C}$-submodule, and constructor for
  compactly Fourier-supported Schwartz functions.
* `MeasureTheory.bochnerFourier_dilate`, `MeasureTheory.bochnerFourier_translate_neg`,
  `SchwartzMap.dilateCLM`, `SchwartzMap.exists_symm_nonneg_bochnerFourier_mollifier`: invariance
  under translation, reflection, and dilation, plus a symmetric non-negative Fourier mollifier.
* `SchwartzMap.dense_hasCompactFourierSupport`, `SchwartzMap.dense_toLp_compactFourierSubspace`,
  `SchwartzMap.exists_hasCompactFourierSupport_eLpNorm_sub_lt`,
  `SchwartzMap.exists_countable_dense_hasCompactFourierSupport`,
  `SchwartzMap.exists_countable_separating_hasCompactFourierSupport_ball`: $L^p$-density for
  $1 \le p < \infty$, countable $L^2$-dense sequences, and countable separating families on balls.
* `MeasureTheory.MemL1AddL2`, `MeasureTheory.bochnerFourierInvL1L2`: the sum space
  $L^1(E; H) + L^2(E; H)$ and its unambiguous inverse Bochner–Fourier transform.
* `SchwartzMap.exists_nonzero_hasCompactFourierSupport`,
  `SchwartzMap.exists_schwartz_not_hasCompactFourierSupport_real`,
  `MeasureTheory.exists_memL1AddL2_not_integrable_not_memLp_two`: canonical witnesses.

## Formalization notes

None.

## References

* Jae-Hwan Choi, Ildoo Kim, *Well-Posedness for Cauchy Problems with Singular Time-Measurable
  Pseudo-Differential Operators in Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces*,
  arXiv:2608.19717 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Metric
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace MeasureTheory

open PaperLib.MeasureTheory (bochnerFourier_const_smul)

section BochnerPointwise

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Physical-space translation modulates `bochnerFourier` by `exp (-i ⟪x₀, ξ⟫)`. -/
theorem bochnerFourier_comp_sub (f : E → H) (x₀ ξ : E) :
    bochnerFourier (fun x : E ↦ f (x - x₀)) ξ =
      Complex.exp (-(⟪x₀, ξ⟫_ℝ : ℂ) * Complex.I) • bochnerFourier f ξ := by
  rw [bochnerFourier_def, bochnerFourier_def, smul_comm]; congr 1
  rw [← integral_smul]
  have hsh := integral_sub_right_eq_self (μ := (volume : Measure E))
    (fun y : E ↦ Complex.exp (-(⟪y + x₀, ξ⟫_ℝ : ℂ) * Complex.I) • f y) x₀
  have hlhs : (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (x - x₀)) =
      ∫ x : E, Complex.exp (-(⟪x - x₀ + x₀, ξ⟫_ℝ : ℂ) * Complex.I) • f (x - x₀) :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [sub_add_cancel])
  rw [hlhs, hsh]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only
    rw [inner_add_left, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add,
      mul_comm (Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I)), smul_smul])

/-- Physical-space reflection reflects frequency in `bochnerFourier`. -/
theorem bochnerFourier_comp_neg (f : E → H) (ξ : E) :
    bochnerFourier (fun x : E ↦ f (-x)) ξ = bochnerFourier f (-ξ) := by
  rw [bochnerFourier_def, bochnerFourier_def]; congr 1
  rw [← integral_neg_eq_self (fun x : E ↦ Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * Complex.I) • f x)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [inner_neg_left, inner_neg_right, neg_neg])

/-- Pointwise `L¹`-normalized dilation law for `bochnerFourier` (`ε ≠ 0`). -/
theorem bochnerFourier_dilate (f : E → H) {ε : ℝ} (hε : ε ≠ 0) (ξ : E) :
    bochnerFourier (fun x : E ↦ |ε ^ Module.finrank ℝ E|⁻¹ • f (ε⁻¹ • x)) ξ =
      bochnerFourier f (ε • ξ) := by
  rw [bochnerFourier_def, bochnerFourier_def]; congr 1
  have hpull : (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
        (|ε ^ Module.finrank ℝ E|⁻¹ • f (ε⁻¹ • x))) =
      |ε ^ Module.finrank ℝ E|⁻¹ •
        ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (ε⁻¹ • x) := by
    rw [← integral_smul]; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_comm])
  have hchg := Measure.integral_comp_smul (volume : Measure E)
    (fun y : E ↦ Complex.exp (-(⟪y, ε • ξ⟫_ℝ : ℂ) * Complex.I) • f y) ε⁻¹
  have hrew : (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (ε⁻¹ • x)) =
      ∫ x : E, Complex.exp (-(⟪ε⁻¹ • x, ε • ξ⟫_ℝ : ℂ) * Complex.I) • f (ε⁻¹ • x) :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hε, one_mul])
  rw [hpull, hrew, hchg, show |(ε⁻¹ ^ Module.finrank ℝ E)⁻¹| = |ε ^ Module.finrank ℝ E| by
    rw [inv_pow, inv_inv], smul_smul, inv_mul_cancel₀ (abs_ne_zero.mpr (pow_ne_zero _ hε)),
    one_smul]

/-- Positive dilation law for `bochnerFourier` (`0 < ε`). -/
theorem bochnerFourier_dilate_pos (f : E → H) {ε : ℝ} (hε : 0 < ε) (ξ : E) :
    bochnerFourier (fun x : E ↦ (ε ^ Module.finrank ℝ E)⁻¹ • f (ε⁻¹ • x)) ξ =
      bochnerFourier f (ε • ξ) := by
  simpa [abs_of_pos (pow_pos hε (Module.finrank ℝ E))] using bochnerFourier_dilate f hε.ne' ξ

/-- Pointwise Bochner–Fourier transform of the reflected translate `x ↦ f (x₀ - x)`. -/
theorem bochnerFourier_translate_neg (f : E → H) (x₀ ξ : E) :
    bochnerFourier (fun x : E ↦ f (x₀ - x)) ξ =
      Complex.exp (-(⟪x₀, ξ⟫_ℝ : ℂ) * Complex.I) • bochnerFourier f (-ξ) := by
  let g : E → H := fun y ↦ f (-y)
  have h1 : (fun x : E ↦ f (x₀ - x)) = fun x : E ↦ g (x - x₀) := by ext x; simp [g, neg_sub]
  rw [h1, bochnerFourier_comp_sub g x₀ ξ, bochnerFourier_comp_neg f ξ]

/-- `bochnerFourierInv` scales complex-linearly. -/
theorem bochnerFourierInv_const_smul (c : ℂ) (f : E → H) :
    bochnerFourierInv (c • f) = c • bochnerFourierInv f := by
  ext ξ
  rw [Pi.smul_apply, bochnerFourierInv_eq_bochnerFourier_neg,
    bochnerFourierInv_eq_bochnerFourier_neg, bochnerFourier_const_smul]

/-- `bochnerFourierInv` negates under negation of the function. -/
theorem bochnerFourierInv_neg (f : E → H) : bochnerFourierInv (-f) = -bochnerFourierInv f := by
  simpa only [neg_one_smul] using bochnerFourierInv_const_smul (-1) f

/-- On integrable functions, `bochnerFourierInv` is continuous. -/
theorem Integrable.continuous_bochnerFourierInv {f : E → H} (hf : Integrable f) :
    Continuous (bochnerFourierInv f) := by
  rw [funext (bochnerFourierInv_eq_bochnerFourier_neg f)]
  exact (PaperLib.MeasureTheory.Integrable.continuous_bochnerFourier hf).comp continuous_neg

/-- On integrable functions, `bochnerFourierInv` is additive. -/
theorem Integrable.bochnerFourierInv_add {f g : E → H} (hf : Integrable f) (hg : Integrable g) :
    bochnerFourierInv (f + g) = bochnerFourierInv f + bochnerFourierInv g := by
  ext ξ; simp only [bochnerFourierInv_eq_smul_fourierInv, Pi.add_apply,
    Real.fourierInv_eq_fourier_neg, hf.fourier_add hg, smul_add]

/-- On integrable functions, `bochnerFourierInv` preserves subtraction. -/
theorem Integrable.bochnerFourierInv_sub {f g : E → H} (hf : Integrable f) (hg : Integrable g) :
    bochnerFourierInv (f - g) = bochnerFourierInv f - bochnerFourierInv g := by
  rw [sub_eq_add_neg, hf.bochnerFourierInv_add hg.neg, bochnerFourierInv_neg, ← sub_eq_add_neg]

end BochnerPointwise

end MeasureTheory

namespace SchwartzMap

section BochnerFourierCLM

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (E H) in
/-- The unitary angular-frequency Bochner–Fourier transform on `𝓢(E, H)`. -/
@[expose]
def bochnerFourierCLM : 𝓢(E, H) →L[ℂ] 𝓢(E, H) :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (by positivity)) : E ≃L[ℝ] E) ∘L
      FourierTransform.fourierCLM ℂ 𝓢(E, H))

/-- Definitional unfolding of `bochnerFourierCLM`. -/
theorem bochnerFourierCLM_def :
    bochnerFourierCLM E H =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
        (compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.smulLeft
              (Units.mk0 (2 * Real.pi)⁻¹ (by positivity)) : E ≃L[ℝ] E) ∘L
          FourierTransform.fourierCLM ℂ 𝓢(E, H)) := rfl

/-- Pointwise evaluation of `bochnerFourierCLM` equals `bochnerFourier`. -/
@[simp, grind =]
theorem bochnerFourierCLM_apply (φ : 𝓢(E, H)) (ξ : E) :
    bochnerFourierCLM E H φ ξ = bochnerFourier (φ : E → H) ξ := by
  rw [bochnerFourierCLM_def, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, FourierTransform.fourierCLM_apply,
    Complex.coe_smul, bochnerFourier_eq_smul_fourier, SchwartzMap.fourier_coe]
  rfl

/-- Coercion of `bochnerFourierCLM E H φ` equals `bochnerFourier (φ : E → H)`. -/
theorem coe_bochnerFourierCLM (φ : 𝓢(E, H)) :
    (bochnerFourierCLM E H φ : E → H) = bochnerFourier (φ : E → H) :=
  funext (bochnerFourierCLM_apply φ)

variable (E H) in
/-- The unitary angular-frequency inverse Bochner–Fourier transform on `𝓢(E, H)`. -/
@[expose]
def bochnerFourierInvCLM : 𝓢(E, H) →L[ℂ] 𝓢(E, H) :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    (compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (by positivity)) : E ≃L[ℝ] E) ∘L
      FourierTransform.fourierInvCLM ℂ 𝓢(E, H))

/-- Definitional unfolding of `bochnerFourierInvCLM`. -/
theorem bochnerFourierInvCLM_def :
    bochnerFourierInvCLM E H =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
        (compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.smulLeft
              (Units.mk0 (2 * Real.pi)⁻¹ (by positivity)) : E ≃L[ℝ] E) ∘L
          FourierTransform.fourierInvCLM ℂ 𝓢(E, H)) := rfl

/-- Pointwise evaluation of `bochnerFourierInvCLM` equals `bochnerFourierInv`. -/
@[simp, grind =]
theorem bochnerFourierInvCLM_apply (φ : 𝓢(E, H)) (ξ : E) :
    bochnerFourierInvCLM E H φ ξ = bochnerFourierInv (φ : E → H) ξ := by
  rw [bochnerFourierInvCLM_def, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, FourierTransform.fourierInvCLM_apply,
    Complex.coe_smul, bochnerFourierInv_eq_smul_fourierInv, SchwartzMap.fourierInv_coe]
  rfl

/-- Coercion of `bochnerFourierInvCLM E H φ` equals `bochnerFourierInv (φ : E → H)`. -/
theorem coe_bochnerFourierInvCLM (φ : 𝓢(E, H)) :
    (bochnerFourierInvCLM E H φ : E → H) = bochnerFourierInv (φ : E → H) :=
  funext (bochnerFourierInvCLM_apply φ)

section Inversion

variable [CompleteSpace H]

private theorem bochnerFourier_bochnerFourierInv_schwartz (φ : 𝓢(E, H)) (x : E) :
    bochnerFourier (bochnerFourierInv (φ : E → H)) x = φ x := by
  let Fφ : 𝓢(E, H) := 𝓕⁻ φ
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hψ : bochnerFourierInv (φ : E → H) = fun ξ : E ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (Fφ : E → H) ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ; rw [bochnerFourierInv_eq_smul_fourierInv, ← SchwartzMap.fourierInv_coe]
  rw [hψ, bochnerFourier_def]
  have hpull : (∫ ξ : E, Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
          (Fφ : E → H) ((2 * Real.pi)⁻¹ • ξ))) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ ξ : E, Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
          (Fφ : E → H) ((2 * Real.pi)⁻¹ • ξ) := by
    rw [← integral_smul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [smul_comm])
  have hchg := Measure.integral_comp_smul (volume : Measure E)
    (fun η : E ↦ Complex.exp (-(⟪(2 * Real.pi) • η, x⟫_ℝ : ℂ) * Complex.I) • (Fφ : E → H) η)
    (2 * Real.pi)⁻¹
  have hrew : (∫ ξ : E, Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
        (Fφ : E → H) ((2 * Real.pi)⁻¹ • ξ)) =
      ∫ ξ : E, Complex.exp (-(⟪(2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ), x⟫_ℝ : ℂ) * Complex.I) •
        (Fφ : E → H) ((2 * Real.pi)⁻¹ • ξ) :=
    integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [smul_smul, mul_inv_cancel₀ hpi_pos.ne', one_smul])
  have hc : |((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E)⁻¹| = (2 * Real.pi) ^ Module.finrank ℝ E := by
    rw [inv_pow, inv_inv, abs_pow, abs_of_pos hpi_pos]
  have hcoeff : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (2 * Real.pi) ^ Module.finrank ℝ E = 1 := by
    rw [← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_add hpi_pos, ← Real.rpow_add hpi_pos]
    rw [show -(Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 +
      (Module.finrank ℝ E : ℝ) = 0 by ring, Real.rpow_zero]
  rw [hpull, hrew, hchg, hc, smul_smul, smul_smul, hcoeff, one_smul]
  have hfour : (∫ η : E, Complex.exp (-(⟪(2 * Real.pi) • η, x⟫_ℝ : ℂ) * Complex.I) •
        (Fφ : E → H) η) = 𝓕 (Fφ : E → H) x := by
    rw [Real.fourier_eq']
    exact integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; congr 2; rw [real_inner_smul_left]; push_cast; ring)
  rw [hfour, ← congrFun (SchwartzMap.fourier_coe Fφ) x]
  exact congrFun (congrArg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq φ)) x

/-- Forward then inverse Bochner–Fourier inversion on Schwartz space. -/
@[simp]
theorem bochnerFourierCLM_bochnerFourierInvCLM (φ : 𝓢(E, H)) :
    bochnerFourierCLM E H (bochnerFourierInvCLM E H φ) = φ := by
  ext x; rw [bochnerFourierCLM_apply, coe_bochnerFourierInvCLM]
  exact bochnerFourier_bochnerFourierInv_schwartz φ x

/-- Inverse then forward Bochner–Fourier inversion on Schwartz space. -/
@[simp]
theorem bochnerFourierInvCLM_bochnerFourierCLM (φ : 𝓢(E, H)) :
    bochnerFourierInvCLM E H (bochnerFourierCLM E H φ) = φ := by
  ext x
  let ψ : 𝓢(E, H) :=
    compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv φ
  have h1 : bochnerFourier (φ : E → H) = bochnerFourierInv (ψ : E → H) := by
    ext ξ; rw [bochnerFourierInv_eq_bochnerFourier_neg, ← bochnerFourier_comp_neg]
    congr 1; ext y; simp [ψ]
  rw [bochnerFourierInvCLM_apply, coe_bochnerFourierCLM, bochnerFourierInv_eq_bochnerFourier_neg,
    h1, bochnerFourier_bochnerFourierInv_schwartz ψ (-x)]
  simp [ψ]

end Inversion

end BochnerFourierCLM

section CompactFourierSupport

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A Schwartz function `φ : 𝓢(E, H)` has compactly supported Fourier transform if
`bochnerFourier (φ : E → H)` has compact support in `E`. -/
@[expose]
def HasCompactFourierSupport (φ : 𝓢(E, H)) : Prop :=
  HasCompactSupport (bochnerFourier (φ : E → H))

/-- Definitional unfolding of `HasCompactFourierSupport`. -/
theorem hasCompactFourierSupport_def (φ : 𝓢(E, H)) :
    HasCompactFourierSupport φ = HasCompactSupport (bochnerFourier (φ : E → H)) := rfl

/-- `HasCompactFourierSupport φ` is equivalent to `HasCompactSupport (𝓕 (φ : E → H))`. -/
theorem hasCompactFourierSupport_iff_fourier (φ : 𝓢(E, H)) :
    HasCompactFourierSupport φ ↔ HasCompactSupport (𝓕 (φ : E → H)) := by
  have hc_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
  have h1 := funext (bochnerFourier_eq_smul_fourier (φ : E → H))
  have h2 : 𝓕 (φ : E → H) = fun η : E ↦
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ)⁻¹) •
        bochnerFourier (φ : E → H) ((2 * Real.pi) • η) := by
    ext η; rw [h1]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul, smul_smul,
      inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]
  exact ⟨fun hφ ↦ h2 ▸ (hφ.comp_homeomorph (Homeomorph.smulOfNeZero (2 * Real.pi)
      (by positivity))).comp_left (smul_zero _),
    fun hφ ↦ by
      rw [hasCompactFourierSupport_def, h1]
      exact (hφ.comp_homeomorph (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹
        (by positivity))).comp_left (smul_zero _)⟩

/-- The zero Schwartz function has compactly supported Fourier transform. -/
@[simp]
theorem HasCompactFourierSupport.zero : HasCompactFourierSupport (0 : 𝓢(E, H)) := by
  rw [hasCompactFourierSupport_def, ← coe_bochnerFourierCLM, map_zero, FunLike.coe_zero]
  exact HasCompactSupport.zero

/-- `HasCompactFourierSupport` is closed under addition. -/
theorem HasCompactFourierSupport.add {φ ψ : 𝓢(E, H)}
    (hφ : HasCompactFourierSupport φ) (hψ : HasCompactFourierSupport ψ) :
    HasCompactFourierSupport (φ + ψ) := by
  rw [hasCompactFourierSupport_def, ← coe_bochnerFourierCLM, map_add, FunLike.coe_add,
    coe_bochnerFourierCLM, coe_bochnerFourierCLM]
  exact HasCompactSupport.add hφ hψ

/-- `HasCompactFourierSupport` is closed under negation. -/
theorem HasCompactFourierSupport.neg {φ : 𝓢(E, H)} (hφ : HasCompactFourierSupport φ) :
    HasCompactFourierSupport (-φ) := by
  rw [hasCompactFourierSupport_def, ← coe_bochnerFourierCLM, map_neg, FunLike.coe_neg,
    coe_bochnerFourierCLM]
  exact HasCompactSupport.neg hφ

/-- `HasCompactFourierSupport` is closed under subtraction. -/
theorem HasCompactFourierSupport.sub {φ ψ : 𝓢(E, H)}
    (hφ : HasCompactFourierSupport φ) (hψ : HasCompactFourierSupport ψ) :
    HasCompactFourierSupport (φ - ψ) := sub_eq_add_neg φ ψ ▸ hφ.add hψ.neg

/-- `HasCompactFourierSupport` is closed under complex scalar multiplication. -/
theorem HasCompactFourierSupport.smul (c : ℂ) {φ : 𝓢(E, H)}
    (hφ : HasCompactFourierSupport φ) : HasCompactFourierSupport (c • φ) := by
  rw [hasCompactFourierSupport_def, ← coe_bochnerFourierCLM, map_smul, FunLike.coe_smul,
    coe_bochnerFourierCLM]
  exact HasCompactSupport.smul_left hφ

variable (E H) in
/-- The `ℂ`-vector subspace of `𝓢(E, H)` of Schwartz functions with compactly supported
Bochner–Fourier transform. -/
@[expose]
def compactFourierSubspace : Submodule ℂ 𝓢(E, H) where
  carrier := {φ | HasCompactFourierSupport φ}
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := HasCompactFourierSupport.zero
  smul_mem' c _ hφ := hφ.smul c

/-- Membership in `compactFourierSubspace E H` is `HasCompactFourierSupport`. -/
@[simp, grind =]
theorem mem_compactFourierSubspace {φ : 𝓢(E, H)} :
    φ ∈ compactFourierSubspace E H ↔ HasCompactFourierSupport φ := Iff.rfl

section OfCompactFourier

variable [CompleteSpace H]

/-- Applying `bochnerFourierInvCLM` to a compactly supported Schwartz function gives
`HasCompactFourierSupport`. -/
theorem hasCompactFourierSupport_bochnerFourierInvCLM {η : 𝓢(E, H)}
    (hη : HasCompactSupport (η : E → H)) :
    HasCompactFourierSupport (bochnerFourierInvCLM E H η) := by
  rwa [hasCompactFourierSupport_def, ← coe_bochnerFourierCLM,
    bochnerFourierCLM_bochnerFourierInvCLM]

/-- Construct a member of `compactFourierSubspace E H` from a compactly supported `η : 𝓢(E, H)`. -/
@[expose]
def ofCompactFourier (η : 𝓢(E, H)) (hη : HasCompactSupport (η : E → H)) :
    compactFourierSubspace E H :=
  ⟨bochnerFourierInvCLM E H η, hasCompactFourierSupport_bochnerFourierInvCLM hη⟩

/-- Definitional unfolding of `ofCompactFourier`. -/
theorem ofCompactFourier_def (η : 𝓢(E, H)) (hη : HasCompactSupport (η : E → H)) :
    ofCompactFourier η hη =
      ⟨bochnerFourierInvCLM E H η, hasCompactFourierSupport_bochnerFourierInvCLM hη⟩ := rfl

/-- Underlying Schwartz function of `ofCompactFourier η hη`. -/
@[simp, grind =]
theorem coe_ofCompactFourier (η : 𝓢(E, H)) (hη : HasCompactSupport (η : E → H)) :
    (ofCompactFourier η hη : 𝓢(E, H)) = bochnerFourierInvCLM E H η := rfl

/-- `ofCompactFourier η hη` has `bochnerFourier` equal to `η` everywhere. -/
theorem bochnerFourier_ofCompactFourier (η : 𝓢(E, H)) (hη : HasCompactSupport (η : E → H)) :
    bochnerFourier ((ofCompactFourier η hη : 𝓢(E, H)) : E → H) = η := by
  rw [coe_ofCompactFourier, ← coe_bochnerFourierCLM, bochnerFourierCLM_bochnerFourierInvCLM]

end OfCompactFourier

end CompactFourierSupport

section DilateCLM

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (E H) in
/-- `L¹`-normalized dilation on Schwartz space: for `ε ≠ 0`, sends `φ` to
`x ↦ |ε ^ d|⁻¹ • φ (ε⁻¹ • x)` (and `0` when `ε = 0`). -/
@[expose]
def dilateCLM (ε : ℝ) : 𝓢(E, H) →L[ℂ] 𝓢(E, H) := by
  classical
  exact if hε : ε = 0 then 0 else
    ((|ε ^ Module.finrank ℝ E|⁻¹ : ℝ) : ℂ) •
      compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_ne_zero hε)) : E ≃L[ℝ] E)

/-- Definitional unfolding of `dilateCLM`. -/
theorem dilateCLM_def (ε : ℝ) :
    dilateCLM E H ε = by
      classical
      exact if hε : ε = 0 then 0 else
        ((|ε ^ Module.finrank ℝ E|⁻¹ : ℝ) : ℂ) •
          compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.smulLeft (Units.mk0 ε⁻¹ (inv_ne_zero hε)) : E ≃L[ℝ] E) := rfl

/-- At `ε = 0`, `dilateCLM` vanishes by convention. -/
@[simp, grind =]
theorem dilateCLM_zero : dilateCLM E H 0 = 0 := by classical simp [dilateCLM_def]

/-- Pointwise evaluation of `dilateCLM` for `ε ≠ 0`. -/
@[simp, grind =]
theorem dilateCLM_apply {ε : ℝ} (hε : ε ≠ 0) (φ : 𝓢(E, H)) (x : E) :
    dilateCLM E H ε φ x = |ε ^ Module.finrank ℝ E|⁻¹ • φ (ε⁻¹ • x) := by
  classical
  rw [dilateCLM_def, dite_eq_right hε, smul_apply, smul_apply,
    compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, Complex.coe_smul]; rfl

/-- Pointwise evaluation of `dilateCLM` for `0 < ε`. -/
theorem dilateCLM_apply_of_pos {ε : ℝ} (hε : 0 < ε) (φ : 𝓢(E, H)) (x : E) :
    dilateCLM E H ε φ x = (ε ^ Module.finrank ℝ E)⁻¹ • φ (ε⁻¹ • x) := by
  rw [dilateCLM_apply hε.ne', abs_of_pos (pow_pos hε _)]

end DilateCLM

section TransformationsAndMollifier

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- `HasCompactFourierSupport` is invariant under translation `x ↦ φ (x - x₀)`. -/
theorem HasCompactFourierSupport.comp_sub {φ : 𝓢(E, H)} (hφ : HasCompactFourierSupport φ)
    (x₀ : E) : HasCompactFourierSupport (φ.compSubConstCLM ℂ x₀) := by
  rw [hasCompactFourierSupport_def]
  have h : bochnerFourier ((φ.compSubConstCLM ℂ x₀ : 𝓢(E, H)) : E → H) =
      fun ξ : E ↦ Complex.exp (-(⟪x₀, ξ⟫_ℝ : ℂ) * Complex.I) • bochnerFourier (φ : E → H) ξ := by
    ext ξ; simpa [compSubConstCLM_apply] using bochnerFourier_comp_sub (φ : E → H) x₀ ξ
  rw [h]; exact HasCompactSupport.smul_left hφ

/-- `HasCompactFourierSupport` is invariant under reflection `x ↦ φ (-x)`. -/
theorem HasCompactFourierSupport.comp_neg {φ : 𝓢(E, H)} (hφ : HasCompactFourierSupport φ) :
    HasCompactFourierSupport
      (compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv φ) := by
  rw [hasCompactFourierSupport_def]
  have h : bochnerFourier
      ((compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv φ : 𝓢(E, H)) :
        E → H) = fun ξ : E ↦ bochnerFourier (φ : E → H) (-ξ) := by
    ext ξ; simpa [compCLMOfContinuousLinearEquiv_apply] using bochnerFourier_comp_neg (φ : E → H) ξ
  rw [h]; exact hφ.comp_homeomorph (Homeomorph.neg E)

/-- `HasCompactFourierSupport` is invariant under reflected translation `x ↦ φ (x₀ - x)`. -/
theorem HasCompactFourierSupport.translate_neg {φ : 𝓢(E, H)} (hφ : HasCompactFourierSupport φ)
    (x₀ : E) :
    HasCompactFourierSupport
      ((compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv φ).compSubConstCLM ℂ x₀) :=
  (HasCompactFourierSupport.comp_neg hφ).comp_sub x₀

/-- Bochner–Fourier transform of `dilateCLM E H ε φ` for `ε ≠ 0`. -/
theorem bochnerFourier_dilateCLM {ε : ℝ} (hε : ε ≠ 0) (φ : 𝓢(E, H)) (ξ : E) :
    bochnerFourier (dilateCLM E H ε φ : E → H) ξ = bochnerFourier (φ : E → H) (ε • ξ) := by
  rw [funext (dilateCLM_apply hε φ)]; exact bochnerFourier_dilate (φ : E → H) hε ξ

/-- `HasCompactFourierSupport` is invariant under `dilateCLM`. -/
theorem HasCompactFourierSupport.dilate {φ : 𝓢(E, H)} (hφ : HasCompactFourierSupport φ)
    (ε : ℝ) : HasCompactFourierSupport (dilateCLM E H ε φ) := by
  by_cases hε : ε = 0
  · subst hε; simp [dilateCLM_zero]
  · rw [hasCompactFourierSupport_def, funext (bochnerFourier_dilateCLM hε φ)]
    exact hφ.comp_homeomorph (Homeomorph.smulOfNeZero ε hε)

/-- **Symmetric non-negative Fourier mollifier**: on any finite-dimensional real inner product space
`E` (including dimension `0`), there exists `χ : 𝓢(E, ℂ)` with compactly supported real
non-negative even Bochner–Fourier transform satisfying `bochnerFourier χ 0 = 1` and
`∫ x, χ x = (2π)^{d/2}`. -/
theorem exists_symm_nonneg_bochnerFourier_mollifier :
    ∃ χ : 𝓢(E, ℂ),
      HasCompactFourierSupport χ ∧
      (∀ ξ : E, (bochnerFourier (χ : E → ℂ) ξ).im = 0 ∧
        0 ≤ (bochnerFourier (χ : E → ℂ) ξ).re) ∧
      (∀ ξ : E, bochnerFourier (χ : E → ℂ) (-ξ) = bochnerFourier (χ : E → ℂ) ξ) ∧
      (∀ x : E, χ (-x) = χ x) ∧
      bochnerFourier (χ : E → ℂ) 0 = 1 ∧
      ∫ x : E, (χ x : ℂ) = ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) := by
  let η₀ : E → ℝ := fun ξ ↦ Real.smoothTransition (2 - ‖ξ‖ ^ 2)
  let η : E → ℂ := fun ξ ↦ (η₀ ξ : ℂ)
  have hη_smooth : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 2) fun ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; have hgt : (2 : ℝ) < ‖ξ‖ := lt_of_not_ge hlt
      have hsq : (2 : ℝ) ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
      exact hξ (by simp [η, η₀, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hsq)])
  let ηS : 𝓢(E, ℂ) := hη_supp.toSchwartzMap hη_smooth
  have hηS_coe : (ηS : E → ℂ) = η := rfl
  have hηS_supp : HasCompactSupport (ηS : E → ℂ) := hη_supp
  let χ : 𝓢(E, ℂ) := (ofCompactFourier ηS hηS_supp : 𝓢(E, ℂ))
  have hF : bochnerFourier (χ : E → ℂ) = η := by
    change bochnerFourier ((ofCompactFourier ηS hηS_supp : 𝓢(E, ℂ)) : E → ℂ) = η
    rw [bochnerFourier_ofCompactFourier, hηS_coe]
  refine ⟨χ, (ofCompactFourier ηS hηS_supp).property, fun ξ ↦ ?_, fun ξ ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · rw [hF]; exact ⟨Complex.ofReal_im _, Real.smoothTransition.nonneg _⟩
  · rw [hF]; simp [η, η₀]
  · change bochnerFourierInvCLM E ℂ ηS (-x) = bochnerFourierInvCLM E ℂ ηS x
    rw [bochnerFourierInvCLM_apply, bochnerFourierInvCLM_apply,
      bochnerFourierInv_eq_bochnerFourier_neg, bochnerFourierInv_eq_bochnerFourier_neg,
      neg_neg, bochnerFourier_def, bochnerFourier_def]; congr 1
    rw [← integral_neg_eq_self]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only
      rw [inner_neg_left, inner_neg_right, hηS_coe]
      simp [η, η₀])
  · rw [hF]; simp [η, η₀, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  · have h0 : bochnerFourier (χ : E → ℂ) 0 = 1 := by
      rw [hF]; simp [η, η₀, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [PaperLib.MeasureTheory.bochnerFourier_zero_apply, Complex.real_smul] at h0
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul := congrArg ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ·) h0
    have hpow : (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hpi, show (Module.finrank ℝ E : ℝ) / 2 +
        -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    change (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ∫ x : E, (χ x : ℂ)) =
        (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * 1 at hmul
    rwa [← mul_assoc, ← Complex.ofReal_mul, hpow, Complex.ofReal_one, one_mul, mul_one] at hmul

end TransformationsAndMollifier

section Density

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section BanachRange

variable [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- Schwartz functions with compactly supported Bochner–Fourier transform are dense in
`𝓢(E, H)`. -/
theorem dense_hasCompactFourierSupport :
    Dense {φ : 𝓢(E, H) | HasCompactFourierSupport φ} := fun ψ ↦ by
  have him := image_closure_subset_closure_image (bochnerFourierInvCLM E H).continuous
    ⟨_, SchwartzMap.dense_hasCompactSupport (bochnerFourierCLM E H ψ), rfl⟩
  rw [bochnerFourierInvCLM_bochnerFourierCLM] at him
  refine closure_mono ?_ him
  rintro _ ⟨η, hη, rfl⟩
  exact hasCompactFourierSupport_bochnerFourierInvCLM hη

/-- **Density in `Lᵖ(E; H)` (`1 ≤ p < ∞`)**: compactly Fourier-supported Schwartz functions form a
dense subset of `Lp H p volume`. -/
theorem dense_toLp_compactFourierSubspace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense {f : Lp H p volume |
      ∃ φ : 𝓢(E, H), HasCompactFourierSupport φ ∧ φ.toLp p volume = f} := by
  have hsub : Set.range (toLpCLM ℝ H p volume) ⊆
      closure {f : Lp H p volume |
        ∃ φ : 𝓢(E, H), HasCompactFourierSupport φ ∧ φ.toLp p volume = f} := by
    intro g hg
    obtain ⟨ψ, rfl⟩ := hg
    refine closure_mono ?_ (image_closure_subset_closure_image (toLpCLM ℝ H p volume).continuous
      ⟨ψ, dense_hasCompactFourierSupport ψ, rfl⟩)
    intro y hy
    rcases hy with ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, rfl⟩
  exact fun f ↦ closure_minimal hsub isClosed_closure (SchwartzMap.denseRange_toLpCLM hp f)

/-- Function-level `Lᵖ`-approximation (`1 ≤ p < ∞`) by compactly Fourier-supported Schwartz
functions. -/
theorem exists_hasCompactFourierSupport_eLpNorm_sub_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f : E → H} (hf : MemLp f p volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓢(E, H), HasCompactFourierSupport φ ∧
      eLpNorm (f - (φ : E → H)) p volume < ENNReal.ofReal ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.1 (dense_toLp_compactFourierSubspace hp (hf.toLp f)) ε hε
  rw [Lp.dist_def,
    eLpNorm_congr_ae (hf.coeFn_toLp.sub (φ.coeFn_toLp (p := p) hp0 volume))] at hdist
  exact ⟨φ, hφ, (ENNReal.lt_ofReal_iff_toReal_lt
    (hf.sub (φ.memLp p hp0 volume)).eLpNorm_ne_top).mpr hdist⟩

/-- **Countable `L²`-dense sequence**: when `H` is second-countable, there exists a sequence of
compactly Fourier-supported Schwartz functions whose `L²` classes are dense in `Lp H 2 volume`. -/
theorem exists_countable_dense_hasCompactFourierSupport [SecondCountableTopology H] :
    ∃ φ : ℕ → 𝓢(E, H),
      (∀ n, HasCompactFourierSupport (φ n)) ∧
      Dense (Set.range fun n ↦ (φ n).toLp 2 volume) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have _ : SecondCountableTopology (Lp H 2 (volume : Measure E)) := Lp.SecondCountableTopology
  let S : Set (Lp H 2 volume) :=
    {f : Lp H 2 volume | ∃ φ : 𝓢(E, H), HasCompactFourierSupport φ ∧ φ.toLp 2 volume = f}
  have hS_dense : Dense S :=
    dense_toLp_compactFourierSubspace (E := E) (H := H) ENNReal.ofNat_ne_top
  have : Nonempty S := ⟨0, 0, HasCompactFourierSupport.zero, map_zero (toLpCLM ℝ H 2 volume)⟩
  let seq : ℕ → S := TopologicalSpace.denseSeq S
  choose φ hφ_supp hφ_eq using fun n : ℕ ↦ (seq n).property
  refine ⟨φ, hφ_supp, ?_⟩
  rw [show (Set.range fun n ↦ (φ n).toLp 2 volume) = Subtype.val '' Set.range seq by
    ext g; simp [hφ_eq]]
  exact fun f ↦ closure_minimal (fun g hg ↦ image_closure_subset_closure_image
    continuous_subtypeVal ⟨⟨g, hg⟩, TopologicalSpace.denseRange_denseSeq S ⟨g, hg⟩, rfl⟩)
    isClosed_closure (hS_dense f)

end BanachRange

section BallSeparating

private def ratBox (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (a bnd : Fin (Module.finrank ℝ E) → ℚ) : Set E :=
  {ξ : E | ∀ i, (a i : ℝ) < ⟪ξ, b i⟫_ℝ ∧ ⟪ξ, b i⟫_ℝ < (bnd i : ℝ)}

private def ratClosedBox (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (a bnd : Fin (Module.finrank ℝ E) → ℚ) : Set E :=
  {ξ : E | ∀ i, (a i : ℝ) ≤ ⟪ξ, b i⟫_ℝ ∧ ⟪ξ, b i⟫_ℝ ≤ (bnd i : ℝ)}

private def validBox (R : ℝ) (a bnd : Fin (Module.finrank ℝ E) → ℚ) : Prop :=
  ∑ i : Fin (Module.finrank ℝ E), (max |(a i : ℝ)| |(bnd i : ℝ)|) ^ 2 < R ^ 2

private def boxFun (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (a bnd : Fin (Module.finrank ℝ E) → ℚ) (m : ℕ) (ξ : E) : ℝ :=
  ∏ i : Fin (Module.finrank ℝ E),
    Real.smoothTransition (((m : ℝ) + 1) * (⟪ξ, b i⟫_ℝ - (a i : ℝ))) *
      Real.smoothTransition (((m : ℝ) + 1) * ((bnd i : ℝ) - ⟪ξ, b i⟫_ℝ))

private def radialFun (R : ℝ) (k : ℕ) (ξ : E) : ℝ :=
  Real.smoothTransition ((k : ℝ) + 2 - ((k : ℝ) + 3) / R ^ 2 * ‖ξ‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ratClosedBox_subset_ball (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {R : ℝ} (hR : 0 < R) {a bnd : Fin (Module.finrank ℝ E) → ℚ}
    (hv : validBox (E := E) R a bnd) :
    ratClosedBox b a bnd ⊆ Metric.ball (0 : E) R := fun ξ hξ ↦ by
  rw [Metric.mem_ball, dist_zero_right]
  refine (sq_lt_sq₀ (norm_nonneg ξ) hR.le).1 (b.sum_sq_inner_left ξ ▸
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hv)
  have hlow : -max |(a i : ℝ)| |(bnd i : ℝ)| ≤ ⟪ξ, b i⟫_ℝ := by
    linarith [(hξ i).1, neg_abs_le (a i : ℝ), le_max_left |(a i : ℝ)| |(bnd i : ℝ)|]
  have hhigh : ⟪ξ, b i⟫_ℝ ≤ max |(a i : ℝ)| |(bnd i : ℝ)| :=
    (hξ i).2.trans ((le_abs_self _).trans (le_max_right _ _))
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hlow, hhigh⟩) 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isOpen_ratBox (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (a bnd : Fin (Module.finrank ℝ E) → ℚ) : IsOpen (ratBox b a bnd) := by
  have heq : ratBox b a bnd = ⋂ i : Fin (Module.finrank ℝ E),
      {ξ : E | (a i : ℝ) < ⟪ξ, b i⟫_ℝ} ∩ {ξ : E | ⟪ξ, b i⟫_ℝ < (bnd i : ℝ)} := by
    ext ξ; simp [ratBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const
    (continuous_id.inner continuous_const)).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem boxFun_props (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (a bnd : Fin (Module.finrank ℝ E) → ℚ) (m : ℕ) :
    ContDiff ℝ ∞ (boxFun b a bnd m) ∧
      (∀ ξ, 0 ≤ boxFun b a bnd m ξ ∧ boxFun b a bnd m ξ ≤ 1) ∧
      tsupport (boxFun b a bnd m) ⊆ ratClosedBox b a bnd := by
  have hsmooth : ContDiff ℝ ∞ (boxFun b a bnd m) := contDiff_prod fun i _ ↦
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul
        (contDiff_const.sub (contDiff_id.inner ℝ contDiff_const))))
  have hbnd : ∀ ξ, 0 ≤ boxFun b a bnd m ξ ∧ boxFun b a bnd m ξ ≤ 1 := fun ξ ↦
    ⟨Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _),
      Finset.prod_le_one₀ (fun i _ ↦ mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _)) fun i _ ↦
          Bound.mul_le_one (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Or.inl (Real.smoothTransition.nonneg _))⟩
  have hclosed : IsClosed (ratClosedBox b a bnd) := by
    have heq : ratClosedBox b a bnd = ⋂ i : Fin (Module.finrank ℝ E),
        {ξ : E | (a i : ℝ) ≤ ⟪ξ, b i⟫_ℝ} ∩ {ξ : E | ⟪ξ, b i⟫_ℝ ≤ (bnd i : ℝ)} := by
      ext ξ; simp [ratClosedBox]
    rw [heq]
    exact isClosed_iInter fun i ↦ (isClosed_le continuous_const
      (continuous_id.inner continuous_const)).inter
        (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hsupp : Function.support (boxFun b a bnd m) ⊆ ratClosedBox b a bnd := fun ξ hξ i ↦ by
    by_contra hnot; apply hξ; rw [boxFun, Finset.prod_eq_zero_iff]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rcases not_and_or.1 hnot with h1 | h2
    · have hle : ((m : ℝ) + 1) * (⟪ξ, b i⟫_ℝ - (a i : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp [Real.smoothTransition.zero_of_nonpos hle]
    · have hle : ((m : ℝ) + 1) * ((bnd i : ℝ) - ⟪ξ, b i⟫_ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp [Real.smoothTransition.zero_of_nonpos hle]
  exact ⟨hsmooth, hbnd, closure_minimal hsupp hclosed⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem radialFun_props {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ContDiff ℝ ∞ (radialFun (E := E) R k) ∧
      (∀ ξ : E, 0 ≤ radialFun R k ξ ∧ radialFun R k ξ ≤ 1) ∧
      tsupport (radialFun (E := E) R k) ⊆ Metric.ball (0 : E) R := by
  let r : ℝ := Real.sqrt (((k : ℝ) + 2) / ((k : ℝ) + 3)) * R
  have hr_lt : r < R := by
    have h1 : ((k : ℝ) + 2) / ((k : ℝ) + 3) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa [r] using mul_lt_of_lt_one_left hR ((Real.sqrt_lt' one_pos).mpr (by simpa using h1))
  have hsupp : Function.support (radialFun (E := E) R k) ⊆ Metric.closedBall (0 : E) r := by
    intro ξ hξ; rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt
    have hsq_lt : r ^ 2 < ‖ξ‖ ^ 2 := by
      have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) hR.le
      exact sq_lt_sq' (by linarith) (lt_of_not_ge hlt)
    rw [show r ^ 2 = ((k : ℝ) + 2) / ((k : ℝ) + 3) * R ^ 2 by
      have h0 : 0 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 3) := by positivity
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt h0]] at hsq_lt
    have hm := mul_lt_mul_of_pos_right hsq_lt (by positivity : (0 : ℝ) < (k : ℝ) + 3)
    have h1 : ((k : ℝ) + 2) * R ^ 2 < ((k : ℝ) + 3) * ‖ξ‖ ^ 2 := by field_simp at hm; linarith
    have h2 : (k : ℝ) + 2 < ((k : ℝ) + 3) / R ^ 2 * ‖ξ‖ ^ 2 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hR)]; exact h1
    exact hξ (Real.smoothTransition.zero_of_nonpos (by linarith))
  exact ⟨Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))),
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    (closure_minimal hsupp Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball hr_lt)⟩

private theorem tendsto_setIntegral_ZeroOne {s : Set E} (_hs : MeasurableSet s) {h : E → ℂ}
    (hh : IntegrableOn h s volume) {f : ℕ → E → ℝ} {t : Set E}
    (hfc : ∀ n, Continuous (f n)) (hfb : ∀ n ξ, 0 ≤ f n ξ ∧ f n ξ ≤ 1)
    (hlim : ∀ᵐ ξ ∂volume.restrict s, Tendsto (fun n ↦ h ξ * (f n ξ : ℂ)) atTop
      (𝓝 (t.indicator h ξ)))
    (hzero : ∀ n, ∫ ξ in s, h ξ * (f n ξ : ℂ) = 0) : ∫ ξ in s, t.indicator h ξ = 0 := by
  have hl : Tendsto (fun n ↦ ∫ ξ in s, h ξ * (f n ξ : ℂ)) atTop (𝓝 (∫ ξ in s, t.indicator h ξ)) :=
    tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖h ξ‖)
      (fun n ↦ hh.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (hfc n)).aestronglyMeasurable)
      hh.norm (fun n ↦ .of_forall fun ξ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfb n ξ).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (hfb n ξ).2) hlim
  simp_rw [hzero] at hl
  exact (tendsto_const_nhds_iff.mp hl).symm

omit [FiniteDimensional ℝ E] in
private theorem borel_ball_eq_generateFrom_ratBox
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {R : ℝ} (hR : 0 < R) :
    let P : Set (Set ↥(Metric.ball (0 : E) R)) :=
      {s | ∃ a bnd, validBox (E := E) R a bnd ∧ s = Subtype.val ⁻¹' ratBox b a bnd}
    IsPiSystem P ∧
      (inferInstance : MeasurableSpace ↥(Metric.ball (0 : E) R)) =
        MeasurableSpace.generateFrom P := by
  intro P
  have hpi : IsPiSystem P := by
    rintro s₁ ⟨a₁, bnd₁, hv₁, rfl⟩ s₂ ⟨a₂, bnd₂, _, rfl⟩ ⟨x₀, hx₁, hx₂⟩
    let a := fun i ↦ max (a₁ i) (a₂ i)
    let bnd := fun i ↦ min (bnd₁ i) (bnd₂ i)
    refine ⟨a, bnd, lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hv₁, ?_⟩
    · have ha : (a i : ℝ) < ⟪(x₀ : E), b i⟫_ℝ := by
        simp only [a, Rat.cast_max, max_lt_iff]; exact ⟨(hx₁ i).1, (hx₂ i).1⟩
      have hb : ⟪(x₀ : E), b i⟫_ℝ < (bnd i : ℝ) := by
        simp only [bnd, Rat.cast_min, lt_min_iff]; exact ⟨(hx₁ i).2, (hx₂ i).2⟩
      have hlt := ha.trans hb
      have ha₁ : (a₁ i : ℝ) ≤ (a i : ℝ) := by exact_mod_cast le_max_left (a₁ i) (a₂ i)
      have hb₁ : (bnd i : ℝ) ≤ (bnd₁ i : ℝ) := by exact_mod_cast min_le_left (bnd₁ i) (bnd₂ i)
      refine pow_le_pow_left₀ (by positivity) (max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)) 2
      · linarith [neg_abs_le (a₁ i : ℝ), le_max_left |(a₁ i : ℝ)| |(bnd₁ i : ℝ)|]
      · linarith [le_abs_self (bnd₁ i : ℝ), le_max_right |(a₁ i : ℝ)| |(bnd₁ i : ℝ)|]
      · linarith [neg_abs_le (a₁ i : ℝ), le_max_left |(a₁ i : ℝ)| |(bnd₁ i : ℝ)|]
      · linarith [le_abs_self (bnd₁ i : ℝ), le_max_right |(a₁ i : ℝ)| |(bnd₁ i : ℝ)|]
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, ratBox, Set.mem_ofPred_eq, a, bnd,
        Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩,
        fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩
  have hcnt : P.Countable := by
    let f : (Fin (Module.finrank ℝ E) → ℚ) × (Fin (Module.finrank ℝ E) → ℚ) →
        Set ↥(Metric.ball (0 : E) R) := fun p ↦ Subtype.val ⁻¹' ratBox b p.1 p.2
    refine (Set.countable_range f).mono ?_
    rintro _ ⟨a, bnd, -, rfl⟩
    exact ⟨(a, bnd), rfl⟩
  refine ⟨hpi, le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)⟩
  · rw [BorelSpace.measurable_eq (α := ↥(Metric.ball (0 : E) R))]
    refine MeasurableSpace.generateFrom_le fun W (hW : IsOpen W) ↦ ?_
    have hW_eq : W = ⋃ S ∈ {S ∈ P | S ⊆ W}, S := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun _ hS ↦ hS.2)
      obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW
      obtain ⟨ε, hε, hε_ball⟩ :=
        Metric.isOpen_iff.mp (hV_open.inter Metric.isOpen_ball) (x : E) ⟨hx, x.property⟩
      let d : ℕ := Module.finrank ℝ E
      let δ : ℝ := ε / (2 * ((d : ℝ) + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      choose ab hab using fun i : Fin d ↦
        let ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self ⟪(x : E), b i⟫_ℝ hδ)
        let ⟨bnd, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right ⟪(x : E), b i⟫_ℝ hδ)
        (⟨(a, bnd), ha1, ha2, hb1, hb2⟩ : ∃ ab : ℚ × ℚ,
          ⟪(x : E), b i⟫_ℝ - δ < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < ⟪(x : E), b i⟫_ℝ ∧
          ⟪(x : E), b i⟫_ℝ < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < ⟪(x : E), b i⟫_ℝ + δ)
      let a := fun i ↦ (ab i).1
      let bnd := fun i ↦ (ab i).2
      have hsub_ball : ratClosedBox b a bnd ⊆ Metric.ball (x : E) ε := fun y hy ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (b.sum_sq_inner_left (y - (x : E)) ▸ ?_)
        have hle : ∑ i, ⟪y - (x : E), b i⟫_ℝ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
          calc ∑ i, ⟪y - (x : E), b i⟫_ℝ ^ 2
              ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [inner_sub_left]
                have habs : |⟪y, b i⟫_ℝ - ⟪(x : E), b i⟫_ℝ| ≤ δ := abs_le.mpr
                  ⟨by linarith [(hy i).1, (hab i).1], by linarith [(hy i).2, (hab i).2.2.2]⟩
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (d : ℝ) * δ ^ 2 := by simp [d]
        have h1 : (d : ℝ) / (4 * ((d : ℝ) + 1) ^ 2) < 1 := by
          rw [div_lt_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) d; nlinarith
        have hsq_eq : (d : ℝ) * δ ^ 2 = (d : ℝ) / (4 * ((d : ℝ) + 1) ^ 2) * ε ^ 2 := by
          dsimp only [δ]; field_simp; ring
        exact hle.trans_lt (hsq_eq ▸ (mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hε)).trans_eq
          (one_mul _))
      have hv : validBox (E := E) R a bnd := by
        let c : Fin d → ℝ := fun i ↦ if |(a i : ℝ)| ≤ |(bnd i : ℝ)| then (bnd i : ℝ) else (a i : ℝ)
        let y₀ : E := ∑ i, c i • b i
        have hy₀ : ∀ i, ⟪y₀, b i⟫_ℝ = c i := fun i ↦ by
          simp only [y₀, sum_inner, real_inner_smul_left]
          rw [Finset.sum_eq_single i]
          · simp [b.orthonormal.norm_eq_one i]
          · intro j _ hji
            rw [b.orthonormal.inner_eq_zero hji, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hy₀_in : y₀ ∈ ratClosedBox b a bnd := fun i ↦ by
          rw [hy₀ i]; have := ((hab i).2.1.trans (hab i).2.2.1).le
          dsimp only [c]; split_ifs <;> exact ⟨by linarith, by linarith⟩
        have hy₀_ball : y₀ ∈ Metric.ball (0 : E) R := (hε_ball (hsub_ball hy₀_in)).2
        rw [Metric.mem_ball, dist_zero_right] at hy₀_ball
        have hsq : ‖y₀‖ ^ 2 < R ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hy₀_ball
        rw [← b.sum_sq_inner_left] at hsq
        refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ ↦ ?_) hsq
        rw [hy₀ i]; dsimp only [c]; split_ifs with hle
        · rw [max_eq_right hle, sq_abs]
        · rw [max_eq_left (le_of_not_ge hle), sq_abs]
      exact Set.mem_iUnion₂.mpr ⟨Subtype.val ⁻¹' ratBox b a bnd,
        ⟨⟨a, bnd, hv, rfl⟩, fun z hz ↦ (hε_ball (hsub_ball fun i ↦ ⟨(hz i).1.le, (hz i).2.le⟩)).1⟩,
        fun i ↦ ⟨(hab i).2.1, (hab i).2.2.1⟩⟩
    rw [hW_eq]
    exact MeasurableSet.biUnion (hcnt.mono fun _ h ↦ h.1)
      fun _ hs ↦ MeasurableSpace.measurableSet_generateFrom hs.1
  · rintro _ ⟨a, bnd, -, rfl⟩
    exact ((isOpen_ratBox b a bnd).preimage continuous_subtypeVal).measurableSet

/-- **Countable separating family on balls**: for every `R > 0`, there is a sequence `φ` of
Schwartz functions with `tsupport (bochnerFourier (φ n : E → ℂ)) ⊆ Metric.ball (0 : E) R`
such that any `h ∈ L¹(B(0, R); ℂ)` orthogonal to every `bochnerFourier (φ n)` on `B(0, R)`
vanishes almost everywhere on `B(0, R)`. -/
theorem exists_countable_separating_hasCompactFourierSupport_ball {R : ℝ} (hR : 0 < R) :
    ∃ φ : ℕ → 𝓢(E, ℂ),
      (∀ n, tsupport (bochnerFourier (φ n : E → ℂ)) ⊆ Metric.ball (0 : E) R) ∧
      ∀ h : E → ℂ, IntegrableOn h (Metric.ball 0 R) volume →
        (∀ n, ∫ ξ in Metric.ball 0 R, h ξ * star (bochnerFourier (φ n : E → ℂ) ξ) = 0) →
          ∀ᵐ ξ ∂volume.restrict (Metric.ball 0 R), h ξ = 0 := by
  let b := stdOrthonormalBasis ℝ E
  let VBox := {p : (Fin (Module.finrank ℝ E) → ℚ) × (Fin (Module.finrank ℝ E) → ℚ) × ℕ //
    validBox (E := E) R p.1 p.2.1}
  have : Nonempty (ℕ ⊕ VBox) := ⟨Sum.inl 0⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (ℕ ⊕ VBox)
  let toSch : ∀ (f : E → ℝ), ContDiff ℝ ∞ f → tsupport f ⊆ Metric.ball (0 : E) R → 𝓢(E, ℂ) :=
    fun f hf hts ↦
      have hcs : HasCompactSupport (fun ξ ↦ (f ξ : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
          ((subset_tsupport _).trans ((closure_mono fun ξ hξ ↦ by simpa using hξ).trans
            (hts.trans Metric.ball_subset_closedBall)))
      hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  let pick : ℕ ⊕ VBox → 𝓢(E, ℂ)
    | Sum.inl k => toSch _ (radialFun_props hR k).1 (radialFun_props hR k).2.2
    | Sum.inr v => toSch _ (boxFun_props b v.val.1 v.val.2.1 v.val.2.2).1
        ((boxFun_props b v.val.1 v.val.2.1 v.val.2.2).2.2.trans
          (ratClosedBox_subset_ball b hR v.property))
  let φ : ℕ → 𝓢(E, ℂ) := fun n ↦ bochnerFourierInvCLM E ℂ (pick (e n))
  refine ⟨φ, fun n ↦ ?_, fun h hh_int hh_orth ↦ ?_⟩
  · have hF : bochnerFourier (φ n : E → ℂ) = (pick (e n) : E → ℂ) := by
      change bochnerFourier ((bochnerFourierInvCLM E ℂ (pick (e n)) : 𝓢(E, ℂ)) : E → ℂ) = _
      rw [← coe_bochnerFourierCLM, bochnerFourierCLM_bochnerFourierInvCLM]
    rw [hF]
    rcases e n with k | v
    · have hcoe : (pick (Sum.inl k) : E → ℂ) = fun ξ ↦ (radialFun R k ξ : ℂ) := rfl
      rw [hcoe]
      exact (closure_mono fun ξ hξ ↦ by simpa using hξ).trans (radialFun_props (E := E) hR k).2.2
    · have hcoe : (pick (Sum.inr v) : E → ℂ) =
          fun ξ ↦ (boxFun b v.val.1 v.val.2.1 v.val.2.2 ξ : ℂ) := rfl
      rw [hcoe]
      exact (closure_mono fun ξ hξ ↦ by simpa using hξ).trans
        ((boxFun_props b v.val.1 v.val.2.1 v.val.2.2).2.2.trans
          (ratClosedBox_subset_ball b hR v.property))
  · have horth_rad : ∀ k, ∫ ξ in Metric.ball (0 : E) R, h ξ * (radialFun R k ξ : ℂ) = 0 := by
      intro k
      obtain ⟨n, hn⟩ := he_surj (Sum.inl k)
      have hF : bochnerFourier (φ n : E → ℂ) = fun ξ ↦ (radialFun R k ξ : ℂ) := by
        change bochnerFourier ((bochnerFourierInvCLM E ℂ (pick (e n)) : 𝓢(E, ℂ)) : E → ℂ) = _
        rw [← coe_bochnerFourierCLM, bochnerFourierCLM_bochnerFourierInvCLM, hn]; rfl
      have h0 := hh_orth n; rw [hF] at h0
      simpa only [Complex.star_def, Complex.conj_ofReal] using h0
    have h_ball_zero : ∫ ξ in Metric.ball (0 : E) R, h ξ = 0 := by
      have hind := tendsto_setIntegral_ZeroOne measurableSet_ball hh_int (t := Set.univ)
        (fun k ↦ (radialFun_props hR k).1.continuous) (fun k ↦ (radialFun_props hR k).2.1) ?_
        horth_rad
      · simpa using hind
      · filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
        rw [Metric.mem_ball, dist_zero_right] at hξ
        have hδ : 0 < 1 - ‖ξ‖ ^ 2 / R ^ 2 := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hR)]
          exact sq_lt_sq' (by linarith [norm_nonneg ξ]) hξ
        have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3) * (1 - ‖ξ‖ ^ 2 / R ^ 2) - 1)
            atTop atTop := ((tendsto_natCast_atTop_atTop.atTop_add
              tendsto_const_nhds).atTop_mul_const hδ).atTop_add tendsto_const_nhds
        refine (tendsto_const_nhds (x := Set.univ.indicator h ξ)).congr' ?_
        filter_upwards [htend.eventually_ge_atTop 1] with k hk
        have hle : (1 : ℝ) ≤ (k : ℝ) + 2 - ((k : ℝ) + 3) / R ^ 2 * ‖ξ‖ ^ 2 := by
          have heq : (k : ℝ) + 2 - ((k : ℝ) + 3) / R ^ 2 * ‖ξ‖ ^ 2 =
              ((k : ℝ) + 3) * (1 - ‖ξ‖ ^ 2 / R ^ 2) - 1 := by ring
          linarith
        simp [radialFun, Real.smoothTransition.one_of_one_le hle]
    have h_box_zero : ∀ a bnd, validBox (E := E) R a bnd → ∫ ξ in ratBox b a bnd, h ξ = 0 := by
      intro a bnd hv
      have horth_m : ∀ m, ∫ ξ in Metric.ball (0 : E) R, h ξ * (boxFun b a bnd m ξ : ℂ) = 0 := by
        intro m; obtain ⟨n, hn⟩ := he_surj (Sum.inr ⟨(a, bnd, m), hv⟩)
        have hF : bochnerFourier (φ n : E → ℂ) = fun ξ ↦ (boxFun b a bnd m ξ : ℂ) := by
          change bochnerFourier ((bochnerFourierInvCLM E ℂ (pick (e n)) : 𝓢(E, ℂ)) : E → ℂ) = _
          rw [← coe_bochnerFourierCLM, bochnerFourierCLM_bochnerFourierInvCLM, hn]; rfl
        have h0 := hh_orth n; rw [hF] at h0
        simpa only [Complex.star_def, Complex.conj_ofReal] using h0
      have hind := tendsto_setIntegral_ZeroOne measurableSet_ball hh_int (t := ratBox b a bnd)
        (fun m ↦ (boxFun_props b a bnd m).1.continuous) (fun m ↦ (boxFun_props b a bnd m).2.1) ?_
        horth_m
      · rwa [setIntegral_indicator (isOpen_ratBox b a bnd).measurableSet,
          Set.inter_eq_self_of_subset_right
            (fun ξ hξ ↦ ratClosedBox_subset_ball b hR hv fun i ↦ ⟨(hξ i).1.le, (hξ i).2.le⟩)]
          at hind
      · refine .of_forall fun ξ ↦ ?_
        by_cases hξ : ξ ∈ ratBox b a bnd
        · rw [Set.indicator_of_mem hξ]
          have hM : ∀ i, ∃ M : ℕ, ∀ m ≥ M,
              1 ≤ ((m : ℝ) + 1) * (⟪ξ, b i⟫_ℝ - (a i : ℝ)) ∧
              1 ≤ ((m : ℝ) + 1) * ((bnd i : ℝ) - ⟪ξ, b i⟫_ℝ) := fun i ↦ by
            have h1 : 0 < ⟪ξ, b i⟫_ℝ - (a i : ℝ) := sub_pos.mpr (hξ i).1
            have h2 : 0 < (bnd i : ℝ) - ⟪ξ, b i⟫_ℝ := sub_pos.mpr (hξ i).2
            obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / (⟪ξ, b i⟫_ℝ - (a i : ℝ)))
            obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / ((bnd i : ℝ) - ⟪ξ, b i⟫_ℝ))
            refine ⟨max M₁ M₂, fun m hm ↦ ⟨?_, ?_⟩⟩
            · have hm1 : 1 / (⟪ξ, b i⟫_ℝ - (a i : ℝ)) < (m : ℝ) + 1 :=
                hM₁.trans_le (by exact_mod_cast (le_max_left M₁ M₂).trans (hm.trans m.le_succ))
              exact ((div_lt_iff₀ h1).mp hm1).le
            · have hm2 : 1 / ((bnd i : ℝ) - ⟪ξ, b i⟫_ℝ) < (m : ℝ) + 1 :=
                hM₂.trans_le (by exact_mod_cast (le_max_right M₁ M₂).trans (hm.trans m.le_succ))
              exact ((div_lt_iff₀ h2).mp hm2).le
          choose M hM using hM
          refine (tendsto_const_nhds (x := h ξ)).congr' ?_
          filter_upwards [eventually_ge_atTop (Finset.univ.sup M)] with m hm
          have hprod : boxFun b a bnd m ξ = 1 := Finset.prod_eq_one fun i _ ↦ by
            have hmi := hM i m ((Finset.le_sup (Finset.mem_univ i)).trans hm)
            rw [Real.smoothTransition.one_of_one_le hmi.1,
              Real.smoothTransition.one_of_one_le hmi.2, mul_one]
          simp [hprod]
        · rw [Set.indicator_of_notMem hξ]
          refine (tendsto_const_nhds (x := (0 : ℂ))).congr fun m ↦ ?_
          have hex : ∃ i, ¬ ((a i : ℝ) < ⟪ξ, b i⟫_ℝ ∧ ⟪ξ, b i⟫_ℝ < (bnd i : ℝ)) := by
            by_contra hall; exact hξ fun i ↦ not_not.mp (not_exists.mp hall i)
          obtain ⟨i, hi⟩ := hex
          have hz : boxFun b a bnd m ξ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
            rcases not_and_or.1 hi with h1 | h2
            · have hle : ((m : ℝ) + 1) * (⟪ξ, b i⟫_ℝ - (a i : ℝ)) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
              simp [Real.smoothTransition.zero_of_nonpos hle]
            · have hle : ((m : ℝ) + 1) * ((bnd i : ℝ) - ⟪ξ, b i⟫_ℝ) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
              simp [Real.smoothTransition.zero_of_nonpos hle])
          simp [hz]
    obtain ⟨hP_pi, hP_gen⟩ := borel_ball_eq_generateFrom_ratBox b hR
    have h_all_sub : ∀ s : Set ↥(Metric.ball (0 : E) R), MeasurableSet s →
        ∫ ξ in Subtype.val '' s, h ξ = 0 := by
      refine MeasurableSpace.induction_on_inter hP_gen hP_pi (by simp) ?_ ?_ ?_
      · rintro _ ⟨a, bnd, hv, rfl⟩
        rw [Subtype.image_preimage_coe, Set.inter_eq_self_of_subset_right
          (fun ξ hξ ↦ ratClosedBox_subset_ball b hR hv fun i ↦ ⟨(hξ i).1.le, (hξ i).2.le⟩)]
        exact h_box_zero a bnd hv
      · intro s hs h_int_s
        have hcompl_eq : Subtype.val '' sᶜ = Metric.ball (0 : E) R \ Subtype.val '' s := by
          ext ξ; simp only [Set.mem_image, Set.mem_compl_iff, Subtype.exists, exists_and_right,
            exists_eq_right, Set.mem_sdiff]; tauto
        have hsub : Subtype.val '' s ⊆ Metric.ball (0 : E) R := Subtype.coe_image_subset _ _
        have hc_meas : MeasurableSet (Subtype.val '' sᶜ) :=
          (MeasurableEmbedding.subtypeVal measurableSet_ball).measurableSet_image.mpr hs.compl
        have hadd := setIntegral_union (hcompl_eq ▸ disjoint_sdiff_self_right) hc_meas
          (hh_int.mono_set hsub) (hh_int.mono_set (Subtype.coe_image_subset _ _))
        rw [hcompl_eq, Set.union_sdiff_cancel hsub, h_ball_zero, h_int_s, zero_add] at hadd
        rw [← hcompl_eq] at hadd; exact hadd.symm
      · intro f hf_disj hf_meas hf_zero
        rw [Set.image_iUnion, integral_iUnion
          (fun i ↦ (MeasurableEmbedding.subtypeVal measurableSet_ball).measurableSet_image.mpr
            (hf_meas i))
          (fun i j hij ↦ (Set.disjoint_image_iff Subtype.coe_injective).mpr (hf_disj hij))
          (hh_int.mono_set (Set.iUnion_subset fun _ ↦ Subtype.coe_image_subset _ _))]
        simp [hf_zero]
    refine hh_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun T hT _ ↦ ?_
    have h0 := h_all_sub _ (hT.preimage measurable_subtypeVal)
    rw [Subtype.image_preimage_coe, Set.inter_comm] at h0
    rwa [Measure.restrict_restrict hT]

end BallSeparating

end Density

end SchwartzMap

namespace MeasureTheory

section MemL1AddL2

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]

/-- A function `g : E → H` lies in `L¹(E; H) + L²(E; H)` if `g =ᵐ g₁ + g₂` for some `g₁ ∈ L¹`
and `g₂ ∈ L²`. -/
@[expose]
def MemL1AddL2 (g : E → H) (μ : Measure E := by volume_tac) : Prop :=
  ∃ g₁ g₂ : E → H, Integrable g₁ μ ∧ MemLp g₂ 2 μ ∧ g =ᵐ[μ] g₁ + g₂

/-- Definitional unfolding of `MemL1AddL2`. -/
theorem memL1AddL2_def (g : E → H) (μ : Measure E) :
    MemL1AddL2 g μ = (∃ g₁ g₂ : E → H, Integrable g₁ μ ∧ MemLp g₂ 2 μ ∧ g =ᵐ[μ] g₁ + g₂) :=
  rfl

/-- The zero function belongs to `L¹ + L²`. -/
@[simp]
theorem memL1AddL2_zero (μ : Measure E) : MemL1AddL2 (0 : E → H) μ :=
  ⟨0, 0, integrable_zero _ _ _, MemLp.zero, by simp⟩

/-- Every integrable function belongs to `L¹ + L²`. -/
theorem Integrable.memL1AddL2 {g : E → H} {μ : Measure E} (hg : Integrable g μ) :
    MemL1AddL2 g μ := ⟨g, 0, hg, MemLp.zero, by simp⟩

/-- Every `L²` function belongs to `L¹ + L²`. -/
theorem MemLp.memL1AddL2 {g : E → H} {μ : Measure E} (hg : MemLp g 2 μ) : MemL1AddL2 g μ :=
  ⟨0, g, integrable_zero _ _ _, hg, by simp⟩

/-- `MemL1AddL2` is closed under addition. -/
theorem MemL1AddL2.add {f g : E → H} {μ : Measure E}
    (hf : MemL1AddL2 f μ) (hg : MemL1AddL2 g μ) : MemL1AddL2 (f + g) μ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := hf; obtain ⟨g₁, g₂, hg₁, hg₂, hgeq⟩ := hg
  refine ⟨f₁ + g₁, f₂ + g₂, hf₁.add hg₁, hf₂.add hg₂, ?_⟩
  filter_upwards [hfeq, hgeq] with x hfx hgx
  simp only [Pi.add_apply] at hfx hgx ⊢; rw [hfx, hgx]; abel

/-- `MemL1AddL2` is closed under negation. -/
theorem MemL1AddL2.neg {g : E → H} {μ : Measure E} (hg : MemL1AddL2 g μ) :
    MemL1AddL2 (-g) μ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hgeq⟩ := hg
  refine ⟨-g₁, -g₂, hg₁.neg, hg₂.neg, ?_⟩
  filter_upwards [hgeq] with x hgx
  simp only [Pi.neg_apply, Pi.add_apply] at hgx ⊢; rw [hgx, neg_add]

/-- `MemL1AddL2` is closed under subtraction. -/
theorem MemL1AddL2.sub {f g : E → H} {μ : Measure E}
    (hf : MemL1AddL2 f μ) (hg : MemL1AddL2 g μ) : MemL1AddL2 (f - g) μ :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- `MemL1AddL2` is closed under scalar multiplication. -/
theorem MemL1AddL2.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 H] [IsBoundedSMul 𝕜 H]
    (c : 𝕜) {g : E → H} {μ : Measure E} (hg : MemL1AddL2 g μ) : MemL1AddL2 (c • g) μ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hgeq⟩ := hg
  refine ⟨c • g₁, c • g₂, hg₁.smul c, hg₂.const_smul c, ?_⟩
  filter_upwards [hgeq] with x hgx
  simp only [Pi.smul_apply, Pi.add_apply] at hgx ⊢; rw [hgx, smul_add]

/-- `MemL1AddL2` is invariant under almost-everywhere equality. -/
theorem MemL1AddL2.of_ae_eq {f g : E → H} {μ : Measure E}
    (hf : MemL1AddL2 f μ) (h : f =ᵐ[μ] g) : MemL1AddL2 g μ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := hf; exact ⟨f₁, f₂, hf₁, hf₂, h.symm.trans hfeq⟩

/-- Every function in `L¹ + L²` is `AEStronglyMeasurable`. -/
theorem MemL1AddL2.aestronglyMeasurable {g : E → H} {μ : Measure E} (hg : MemL1AddL2 g μ) :
    AEStronglyMeasurable g μ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hgeq⟩ := hg
  exact (hg₁.aestronglyMeasurable.add hg₂.aestronglyMeasurable).congr hgeq.symm

end MemL1AddL2

section L1AddL2Inv

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse Bochner–Fourier transform extended unambiguously to `L¹(E; H) + L²(E; H)`. -/
def bochnerFourierInvL1L2 (g : E → H) : E → H := by
  classical
  exact if hg : MemL1AddL2 g volume then
    let g₁ := hg.choose
    let g₂ := hg.choose_spec.choose
    let hg₂ : MemLp g₂ 2 volume := hg.choose_spec.choose_spec.2.1
    fun x ↦ bochnerFourierInv g₁ x + ((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂)) x
  else 0

/-- **Well-definedness of `bochnerFourierInvL1L2`**: independent of the `L¹ + L²` decomposition
up to almost-everywhere equality. -/
theorem bochnerFourierInvL1L2_ae_eq_of_decomp {g g₁ g₂ : E → H} (hg₁ : Integrable g₁ volume)
    (hg₂ : MemLp g₂ 2 volume) (hdecomp : g =ᵐ[volume] g₁ + g₂) :
    bochnerFourierInvL1L2 g =ᵐ[volume]
      fun x ↦ bochnerFourierInv g₁ x + ((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂)) x := by
  classical
  have hg : MemL1AddL2 g volume := ⟨g₁, g₂, hg₁, hg₂, hdecomp⟩
  rw [bochnerFourierInvL1L2, dite_eq_left hg]
  let g₁' := hg.choose; let g₂' := hg.choose_spec.choose
  have hg₁' : Integrable g₁' volume := hg.choose_spec.choose_spec.1
  have hg₂' : MemLp g₂' 2 volume := hg.choose_spec.choose_spec.2.1
  have hk_ae : g₁' - g₁ =ᵐ[volume] g₂ - g₂' := by
    filter_upwards [hdecomp, hg.choose_spec.choose_spec.2.2] with x hx hx'
    simp only [Pi.sub_apply, Pi.add_apply] at hx hx' ⊢
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      have h1 : g₁' x + g₂' x = g₁ x + g₂ x := hx'.symm.trans hx
      rw [add_comm (g₂ x) (g₁ x), ← h1, add_comm (g₁' x) (g₂' x)])
  have hk₂ : MemLp (g₁' - g₁) 2 volume := (hg₂.sub hg₂').ae_eq hk_ae.symm
  have hLp_eq : hk₂.toLp (g₁' - g₁) = hg₂.toLp g₂ - hg₂'.toLp g₂' := by
    apply Lp.ext
    filter_upwards [hk₂.coeFn_toLp, hk_ae, Lp.coeFn_sub (hg₂.toLp g₂) (hg₂'.toLp g₂'),
      hg₂.coeFn_toLp, hg₂'.coeFn_toLp] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx2, hx3, Pi.sub_apply, Pi.sub_apply, hx4, hx5]
  have h_l1l2 := (hg₁'.sub hg₁).coeFn_bochnerPlancherelEquiv_symm_toLp hk₂
  rw [hLp_eq, map_sub] at h_l1l2
  have hsub_lp : (⇑((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂)) : E → H) -
      (⇑((Lp.bochnerPlancherelEquiv E H).symm (hg₂'.toLp g₂')) : E → H) =ᵐ[volume]
      bochnerFourierInv g₁' - bochnerFourierInv g₁ :=
    ((Lp.coeFn_sub _ _).symm.trans h_l1l2).trans
      (.of_forall fun x ↦ congrFun (hg₁'.bochnerFourierInv_sub hg₁) x)
  filter_upwards [hsub_lp] with x hx
  simp only [Pi.sub_apply] at hx
  change bochnerFourierInv g₁' x + ((Lp.bochnerPlancherelEquiv E H).symm (hg₂'.toLp g₂')) x =
    bochnerFourierInv g₁ x + ((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂)) x
  have hadd : bochnerFourierInv g₁ x +
      ((((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂)) x -
        ((Lp.bochnerPlancherelEquiv E H).symm (hg₂'.toLp g₂')) x) +
        ((Lp.bochnerPlancherelEquiv E H).symm (hg₂'.toLp g₂')) x) =
      bochnerFourierInv g₁ x + ((bochnerFourierInv g₁' x - bochnerFourierInv g₁ x) +
        ((Lp.bochnerPlancherelEquiv E H).symm (hg₂'.toLp g₂')) x) :=
    congrArg (fun z ↦ bochnerFourierInv g₁ x +
      (z + ((Lp.bochnerPlancherelEquiv E H).symm (hg₂'.toLp g₂')) x)) hx
  abel_nf at hadd ⊢; exact hadd.symm

/-- Compatibility on `L¹`: for `g ∈ L¹(E; H)`, `bochnerFourierInvL1L2 g =ᵐ bochnerFourierInv g`. -/
theorem bochnerFourierInvL1L2_ae_eq_bochnerFourierInv {g : E → H} (hg : Integrable g volume) :
    bochnerFourierInvL1L2 g =ᵐ[volume] bochnerFourierInv g := by
  have hz : MemLp (0 : E → H) 2 volume := MemLp.zero
  have h := bochnerFourierInvL1L2_ae_eq_of_decomp (g := g) hg hz (.of_forall fun _ ↦ by simp)
  have h0 : (Lp.bochnerPlancherelEquiv E H).symm (hz.toLp 0) = 0 := by
    rw [MemLp.toLp_zero, map_zero]
  filter_upwards [h, Lp.coeFn_zero H 2 (volume : Measure E)] with x hx hx0
  rw [hx, h0, hx0, Pi.zero_apply, add_zero]

/-- Compatibility on `L²`: for `g ∈ L²(E; H)`,
`bochnerFourierInvL1L2 g =ᵐ (Lp.bochnerPlancherelEquiv E H).symm (hg.toLp g)`. -/
theorem bochnerFourierInvL1L2_ae_eq_bochnerPlancherelEquiv_symm {g : E → H}
    (hg : MemLp g 2 volume) :
    bochnerFourierInvL1L2 g =ᵐ[volume] ⇑((Lp.bochnerPlancherelEquiv E H).symm (hg.toLp g)) := by
  filter_upwards [bochnerFourierInvL1L2_ae_eq_of_decomp (g := g) (integrable_zero E H volume) hg
    (.of_forall fun _ ↦ by simp)] with x hx
  simpa [bochnerFourierInv_zero] using hx

/-- Congruence under almost-everywhere equality for `bochnerFourierInvL1L2`. -/
theorem bochnerFourierInvL1L2_congr_ae {f g : E → H} (hf : MemL1AddL2 f volume)
    (hfg : f =ᵐ[volume] g) : bochnerFourierInvL1L2 f =ᵐ[volume] bochnerFourierInvL1L2 g := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hdecomp⟩ := hf
  exact (bochnerFourierInvL1L2_ae_eq_of_decomp hf₁ hf₂ hdecomp).trans
    (bochnerFourierInvL1L2_ae_eq_of_decomp hf₁ hf₂ (hfg.symm.trans hdecomp)).symm

/-- Additivity of `bochnerFourierInvL1L2` up to almost-everywhere equality. -/
theorem bochnerFourierInvL1L2_add {f g : E → H} (hf : MemL1AddL2 f volume)
    (hg : MemL1AddL2 g volume) :
    bochnerFourierInvL1L2 (f + g) =ᵐ[volume] bochnerFourierInvL1L2 f + bochnerFourierInvL1L2 g := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := hf; obtain ⟨g₁, g₂, hg₁, hg₂, hgeq⟩ := hg
  have hdecomp : f + g =ᵐ[volume] (f₁ + g₁) + (f₂ + g₂) := by
    filter_upwards [hfeq, hgeq] with x hfx hgx
    simp only [Pi.add_apply] at hfx hgx ⊢; rw [hfx, hgx]; abel
  have hsum := bochnerFourierInvL1L2_ae_eq_of_decomp (hf₁.add hg₁) (hf₂.add hg₂) hdecomp
  have hLp : (hf₂.add hg₂).toLp (f₂ + g₂) = hf₂.toLp f₂ + hg₂.toLp g₂ := by
    apply Lp.ext
    filter_upwards [(hf₂.add hg₂).coeFn_toLp, Lp.coeFn_add (hf₂.toLp f₂) (hg₂.toLp g₂),
      hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.add_apply, hx2, Pi.add_apply, hx3, hx4]
  rw [hLp, map_add] at hsum
  filter_upwards [hsum, bochnerFourierInvL1L2_ae_eq_of_decomp hf₁ hf₂ hfeq,
    bochnerFourierInvL1L2_ae_eq_of_decomp hg₁ hg₂ hgeq,
    Lp.coeFn_add ((Lp.bochnerPlancherelEquiv E H).symm (hf₂.toLp f₂))
      ((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂))] with x hx hfx hgx hlpx
  rw [hx, Pi.add_apply, hfx, hgx, hf₁.bochnerFourierInv_add hg₁, Pi.add_apply, hlpx, Pi.add_apply]
  abel

/-- Negation under `bochnerFourierInvL1L2` up to almost-everywhere equality. -/
theorem bochnerFourierInvL1L2_neg {g : E → H} (hg : MemL1AddL2 g volume) :
    bochnerFourierInvL1L2 (-g) =ᵐ[volume] -bochnerFourierInvL1L2 g := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hgeq⟩ := hg
  have hdecomp : -g =ᵐ[volume] (-g₁) + (-g₂) := by
    filter_upwards [hgeq] with x hgx
    simp only [Pi.neg_apply, Pi.add_apply] at hgx ⊢; rw [hgx, neg_add]
  have hneg := bochnerFourierInvL1L2_ae_eq_of_decomp hg₁.neg hg₂.neg hdecomp
  have hLp : hg₂.neg.toLp (-g₂) = -hg₂.toLp g₂ := by
    apply Lp.ext
    filter_upwards [hg₂.neg.coeFn_toLp, Lp.coeFn_neg (hg₂.toLp g₂),
      hg₂.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.neg_apply, hx2, Pi.neg_apply, hx3]
  rw [hLp, map_neg] at hneg
  filter_upwards [hneg, bochnerFourierInvL1L2_ae_eq_of_decomp hg₁ hg₂ hgeq,
    Lp.coeFn_neg ((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂))] with x hx hgx hlpx
  rw [hx, Pi.neg_apply, hgx, bochnerFourierInv_neg, Pi.neg_apply, hlpx, Pi.neg_apply]; abel

/-- Subtraction under `bochnerFourierInvL1L2` up to almost-everywhere equality. -/
theorem bochnerFourierInvL1L2_sub {f g : E → H} (hf : MemL1AddL2 f volume)
    (hg : MemL1AddL2 g volume) :
    bochnerFourierInvL1L2 (f - g) =ᵐ[volume] bochnerFourierInvL1L2 f - bochnerFourierInvL1L2 g := by
  rw [sub_eq_add_neg]
  filter_upwards [bochnerFourierInvL1L2_add hf hg.neg, bochnerFourierInvL1L2_neg hg] with x hx1 hx2
  rw [hx1, Pi.add_apply, hx2, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]

/-- Complex scalar multiplication under `bochnerFourierInvL1L2` up to almost-everywhere equality.
-/
theorem bochnerFourierInvL1L2_smul (c : ℂ) {g : E → H} (hg : MemL1AddL2 g volume) :
    bochnerFourierInvL1L2 (c • g) =ᵐ[volume] c • bochnerFourierInvL1L2 g := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hgeq⟩ := hg
  have hdecomp : c • g =ᵐ[volume] (c • g₁) + (c • g₂) := by
    filter_upwards [hgeq] with x hgx
    simp only [Pi.smul_apply, Pi.add_apply] at hgx ⊢; rw [hgx, smul_add]
  have hsmul := bochnerFourierInvL1L2_ae_eq_of_decomp (hg₁.smul c) (hg₂.const_smul c) hdecomp
  have hLp : (hg₂.const_smul c).toLp (c • g₂) = c • hg₂.toLp g₂ := by
    apply Lp.ext
    filter_upwards [(hg₂.const_smul c).coeFn_toLp, Lp.coeFn_smul c (hg₂.toLp g₂),
      hg₂.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, hx2, Pi.smul_apply, hx3]
  rw [hLp, map_smul] at hsmul
  filter_upwards [hsmul, bochnerFourierInvL1L2_ae_eq_of_decomp hg₁ hg₂ hgeq,
    Lp.coeFn_smul c ((Lp.bochnerPlancherelEquiv E H).symm (hg₂.toLp g₂))] with x hx hgx hlpx
  rw [hx, Pi.smul_apply, hgx, bochnerFourierInv_const_smul, Pi.smul_apply, hlpx, Pi.smul_apply,
    smul_add]

/-- `bochnerFourierInvL1L2 g` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_bochnerFourierInvL1L2 (g : E → H) :
    AEStronglyMeasurable (bochnerFourierInvL1L2 g) volume := by
  classical
  by_cases hg : MemL1AddL2 g volume
  · rw [bochnerFourierInvL1L2, dite_eq_left hg]
    exact hg.choose_spec.choose_spec.1.continuous_bochnerFourierInv.aestronglyMeasurable.add
      (Lp.aestronglyMeasurable _)
  · rw [bochnerFourierInvL1L2, dite_eq_right hg]
    exact aestronglyMeasurable_zero

end L1AddL2Inv

end MeasureTheory

section Witnesses

namespace SchwartzMap

/-- Nontriviality witness: for any finite-dimensional real inner product space `E` and nontrivial
complex Banach space `H`, there exists a nonzero Schwartz function with compactly supported
Bochner–Fourier transform. -/
theorem exists_nonzero_hasCompactFourierSupport {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ∃ φ : 𝓢(E, H), φ ≠ 0 ∧ HasCompactFourierSupport φ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨χ, hχ_supp, -, -, -, hχ0, -⟩ := exists_symm_nonneg_bochnerFourier_mollifier (E := E)
  let L : ℂ →L[ℂ] H := ContinuousLinearMap.toSpanSingleton ℂ v
  let φ : 𝓢(E, H) := χ.postcompCLM L
  have hF : bochnerFourier (φ : E → H) = fun ξ : E ↦ bochnerFourier (χ : E → ℂ) ξ • v := by
    ext ξ
    have hcont : Continuous fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • χ x :=
      (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).neg).mul continuous_const)).smul χ.continuous
    have hint : Integrable (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • χ x) :=
      (χ.integrable (μ := volume)).norm.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [norm_smul, show ‖Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)‖ = 1 by
          simpa using Complex.norm_exp_ofReal_mul_I (-⟪x, ξ⟫_ℝ), one_mul])
    have hcomp : ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ x =
        L (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • χ x) := by
      rw [← L.integral_comp_comm hint]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [φ, L]
        rw [postcompCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul,
          ContinuousLinearMap.toSpanSingleton_apply])
    rw [bochnerFourier_def, hcomp, ContinuousLinearMap.toSpanSingleton_apply, bochnerFourier_def,
      ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_eq_mul]
  refine ⟨φ, fun h0 ↦ hv ?_, hasCompactFourierSupport_def φ ▸ hF ▸ hχ_supp.smul_right⟩
  have h1 : bochnerFourier (φ : E → H) 0 = 0 := by rw [h0, FunLike.coe_zero, bochnerFourier_zero]
  have h2 : bochnerFourier (φ : E → H) 0 = v := by rw [hF]; dsimp only; rw [hχ0, one_smul]
  exact h2.symm.trans h1

/-- Non-containment witness: for any nontrivial complex Banach space `H`, the Gaussian
`x ↦ exp (-x^2 / 2) • v` belongs to `𝓢(ℝ, H)` yet does not have compactly supported
Bochner–Fourier transform. -/
theorem exists_schwartz_not_hasCompactFourierSupport_real {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ∃ φ : 𝓢(ℝ, H), ¬ HasCompactFourierSupport φ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num)
  let φ : 𝓢(ℝ, H) := g.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v)
  have hcoe : (φ : ℝ → H) = fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v := by
    ext x; change (g x) • v = Real.exp (-(x ^ 2) / 2) • v
    have hgx : g x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) := by
      rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp]; congr 1
      rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; ring
    rw [hgx, Complex.coe_smul]
  refine ⟨φ, fun hsupp ↦ ?_⟩
  have hF : bochnerFourier (φ : ℝ → H) = fun ξ : ℝ ↦ Real.exp (-(ξ ^ 2) / 2) • v :=
    funext fun ξ ↦ hcoe ▸ bochnerFourier_gaussian_real v ξ
  obtain ⟨R, hsub⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hmem : max R 0 + 1 ∈ tsupport (bochnerFourier (φ : ℝ → H)) := subset_tsupport _
    (by rw [Function.mem_support, hF]; exact smul_ne_zero (Real.exp_pos _).ne' hv)
  have hle : |max R 0 + 1| ≤ R := by simpa [Real.dist_eq] using hsub hmem
  linarith [le_abs_self (max R 0 + 1), le_max_left R 0]

end SchwartzMap

namespace MeasureTheory

/-- Sharpness witness for `MemL1AddL2`: for any nontrivial real normed space `H`, the function
`x ↦ 1_{(0, 1)}(x) x^{-1/2} • v + 1_{(1, ∞)}(x) x^{-1} • v` belongs to `MemL1AddL2 · volume`
yet is neither `Integrable` nor `MemLp · 2`. -/
theorem exists_memL1AddL2_not_integrable_not_memLp_two {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Nontrivial H] :
    ∃ g : ℝ → H, MemL1AddL2 g volume ∧ ¬ Integrable g volume ∧ ¬ MemLp g 2 volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let g₁ : ℝ → H := (Set.Ioo (0 : ℝ) 1).indicator fun x : ℝ ↦ (x ^ (-(1 / 2 : ℝ))) • v
  let g₂ : ℝ → H := (Set.Ioi (1 : ℝ)).indicator fun x : ℝ ↦ x⁻¹ • v
  let g : ℝ → H := g₁ + g₂
  have hg₁_int : Integrable g₁ volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
    exact (integrable_indicator_iff measurableSet_Ioo).mpr (h.smul_const v)
  have hg₂_memLp : MemLp g₂ 2 volume := by
    have hsub0 : Set.Ioi (1 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x (hx : 1 < x) hx0 ↦ by
      rw [Set.mem_singleton_iff] at hx0; linarith
    have hmeas : AEStronglyMeasurable g₂ volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
        (((continuousOn_inv₀.mono hsub0).aestronglyMeasurable measurableSet_Ioi).smul_const v)
    have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ) * ‖v‖ ^ 2) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one).mul_const _
    have hnorm : IntegrableOn (fun x : ℝ ↦ ‖x⁻¹ • v‖ ^ 2) (Set.Ioi (1 : ℝ)) volume := by
      refine hpow.congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), mul_pow]; dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast,
        inv_pow]
    have hint_sq : Integrable (fun x : ℝ ↦ ‖g₂ x‖ ^ 2) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hnorm).congr
        (.of_forall fun x ↦ by by_cases hx : x ∈ Set.Ioi (1 : ℝ) <;> simp [g₂, hx])
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint_sq
  refine ⟨g, ⟨g₁, g₂, hg₁_int, hg₂_memLp, .rfl⟩, fun hg_int ↦ ?_, fun hg_memLp ↦ ?_⟩
  · have hg₂_int : Integrable g₂ volume :=
      (hg_int.sub hg₁_int).congr (.of_forall fun x ↦ by simp [g])
    have hnorm : IntegrableOn (fun x : ℝ ↦ x⁻¹ * ‖v‖) (Set.Ioi (1 : ℝ)) volume :=
      hg₂_int.norm.integrableOn.congr_fun (fun x (hx : 1 < x) ↦ by
        simp [g₂, hx, norm_smul, abs_of_pos (zero_lt_one.trans hx)]) measurableSet_Ioi
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hinv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) volume := by
      have hdiv : IntegrableOn (fun x : ℝ ↦ x⁻¹ * ‖v‖ / ‖v‖) (Set.Ioi (1 : ℝ)) volume :=
        Integrable.div_const hnorm ‖v‖
      refine IntegrableOn.congr_fun hdiv (fun x _ ↦ ?_) measurableSet_Ioi
      rw [Real.rpow_neg_one]; field_simp [hv0]
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl hinv
  · have hg₁_memLp : MemLp g₁ 2 volume :=
      (hg_memLp.sub hg₂_memLp).ae_eq (.of_forall fun x ↦ by simp [g])
    have hsq : Integrable (fun x : ℝ ↦ ‖g₁ x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hg₁_memLp.aestronglyMeasurable).mp hg₁_memLp
    have hsq_on : IntegrableOn (fun x : ℝ ↦ x⁻¹ * ‖v‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
      refine hsq.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      simp only [g₁, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hx.1 _), mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hx.1.le]
      rw [show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hinv_on : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
      have hdiv : IntegrableOn (fun x : ℝ ↦ x⁻¹ * ‖v‖ ^ 2 / ‖v‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
        Integrable.div_const hsq_on (‖v‖ ^ 2)
      refine IntegrableOn.congr_fun hdiv (fun _ _ ↦ ?_) measurableSet_Ioo
      field_simp [hv2]
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
      hinv_on.congr_fun (fun x _ ↦ (Real.rpow_neg_one x).symm) measurableSet_Ioo
    have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow
    linarith

end MeasureTheory

end Witnesses

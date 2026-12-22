module

public import PaperLib.Analysis.Distribution.SchwartzSpace.FlatSubmodule
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Lizorkin Test Functions, Fourier-Flat Spaces, and the Logarithmic Multiplier

This module develops the Lizorkin space `𝒵(E)` of Schwartz functions with vanishing polynomial
moments, the Fourier-flat space `Ψ(E)` of Schwartz functions flat at `0`, their dual spaces `𝒵'(E)`
and `Ψ'(E)`, physics-normalized Schwartz and tempered Fourier transforms, uniqueness of
locally-integrable-near-zero frequency representatives, and the logarithmic multiplier `log(‖·‖²)`
on `Ψ(E)` and logarithmic Laplacian `log(-Δ)` on `𝒵(E)` and `𝒵'(E)`.

## Main declarations

* `SchwartzMap.fourierPhysCLM`, `SchwartzMap.fourierPhysInvCLM`, `SchwartzMap.fourierPhysCLE`,
  `TemperedDistribution.fourierPhysCLM`, `TemperedDistribution.fourierPhysInvCLM`:
  physics-normalized Fourier transforms on `𝓢` and `𝓢'`, inversion, Parseval duality, Laplacian
  intertwining, and `fourierPhysCLM (delta 0) = volume`.
* `SchwartzMap.psiSubmodule`, `SchwartzMap.lizorkinSubmodule`, `SchwartzMap.lizorkinFourierCLE`,
  `SchwartzMap.lizorkinFourierPhysCLE`, `SchwartzMap.psiToLizorkinPhysCLE`: `Ψ(E)`, `𝒵(E)`,
  Fourier characterizations, closedness, and topological linear equivalences.
* `TemperedDistribution.LizorkinDistribution`, `TemperedDistribution.PsiDistribution`,
  `TemperedDistribution.toLizorkin`, `TemperedDistribution.toPsi`,
  `TemperedDistribution.fourierPhysLizorkinEquiv`: dual spaces, restrictions, polynomial vanishing.
* `TemperedDistribution.IsLocallyIntegrableNearZero`,
  `TemperedDistribution.eq_of_eqOn_psiSubmodule_of_locallyIntegrableAt_zero`: uniqueness near `0`.
* `SchwartzMap.logNormSqMulFun`, `SchwartzMap.logNormSqMulCLM`,
  `SchwartzMap.logLaplacianLizorkinCLM`, `TemperedDistribution.logNormSqMulPsi`,
  `TemperedDistribution.logLaplacianLizorkin`: `log(‖·‖²)` on `Ψ(E)` and `log(-Δ)` on `𝒵`/`𝒵'`.

## References

* Cyril Belardinelli, *Generalized Fourier transform applied to fractional derivatives and
  Quantum Statistics Distributions*, arXiv:1912.11614 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff FourierTransform Laplacian LineDeriv NNReal RealInnerProductSpace
  SchwartzMap Topology

/-! ### Physics-normalized Fourier transform on Schwartz functions -/

namespace SchwartzMap

section FourierPhys

private theorem two_mul_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private theorem two_mul_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := two_mul_pi_pos.ne'

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The physics-normalized Fourier transform on `𝓢(E, F)`,
`fourierPhysCLM E F f ξ = (𝓕 f) ((2π)⁻¹ • ξ) = ∫ x, exp (-I * ⟪x, ξ⟫) • f x`. -/
def fourierPhysCLM : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
    ∘L fourierCLM ℂ 𝓢(E, F)

/-- Definitional unfolding of `SchwartzMap.fourierPhysCLM`. -/
theorem fourierPhysCLM_def (f : 𝓢(E, F)) (ξ : E) :
    fourierPhysCLM E F f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := rfl

@[simp, grind =]
theorem fourierPhysCLM_apply (f : 𝓢(E, F)) (ξ : E) :
    fourierPhysCLM E F f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := rfl

/-- Pointwise integral formula `fourierPhysCLM E F f ξ = ∫ x, exp (-I * ⟪x, ξ⟫) • f x`. -/
theorem fourierPhysCLM_apply_eq_integral (f : 𝓢(E, F)) (ξ : E) :
    fourierPhysCLM E F f ξ = ∫ x : E, Complex.exp (-Complex.I * ⟪x, ξ⟫) • f x := by
  rw [fourierPhysCLM_apply, fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; congr 2; rw [real_inner_smul_right]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Evaluation of `fourierPhysCLM` at `0` equals the total integral `∫ x, f x`. -/
theorem fourierPhysCLM_apply_zero (f : 𝓢(E, F)) :
    fourierPhysCLM E F f 0 = ∫ x : E, f x := by rw [fourierPhysCLM_apply_eq_integral]; simp

/-- The physics-normalized inverse Fourier transform on `𝓢(E, F)`,
`fourierPhysInvCLM E F g x = (2π)^{-d} • (𝓕⁻ g) ((2π)⁻¹ • x)`. -/
def fourierPhysInvCLM : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • ContinuousLinearMap.id ℂ 𝓢(E, F)) ∘L
    compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
    ∘L fourierInvCLM ℂ 𝓢(E, F)

/-- Definitional unfolding of `SchwartzMap.fourierPhysInvCLM`. -/
theorem fourierPhysInvCLM_def (g : 𝓢(E, F)) (x : E) :
    fourierPhysInvCLM E F g x =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • x) := rfl

@[simp, grind =]
theorem fourierPhysInvCLM_apply (g : 𝓢(E, F)) (x : E) :
    fourierPhysInvCLM E F g x =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • x) := rfl

/-- Pointwise integral formula
`fourierPhysInvCLM E F g x = (2π)^{-d} • ∫ ξ, exp (I * ⟪x, ξ⟫) • g ξ`. -/
theorem fourierPhysInvCLM_apply_eq_integral (g : 𝓢(E, F)) (x : E) :
    fourierPhysInvCLM E F g x =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) •
        ∫ ξ : E, Complex.exp (Complex.I * ⟪x, ξ⟫) • g ξ := by
  rw [fourierPhysInvCLM_apply, fourierInv_coe, Real.fourierInv_eq']; congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; congr 2; rw [real_inner_smul_right, real_inner_comm]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Relation between `fourierPhysCLM` and `fourierPhysInvCLM` at the reflected point. -/
theorem fourierPhysCLM_eq_smul_fourierPhysInvCLM_neg (f : 𝓢(E, F)) (x : E) :
    fourierPhysCLM E F f x =
      ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) • fourierPhysInvCLM E F f (-x) := by
  rw [fourierPhysCLM_apply, fourierPhysInvCLM_apply, smul_neg, fourierInv_apply_eq_fourier_neg,
    neg_neg, smul_smul, ← mul_pow, mul_inv_cancel₀ two_mul_pi_ne_zero, one_pow, one_smul]

section Inversion
variable [CompleteSpace F]

/-- Left inversion for the physics-normalized Fourier transform on `𝓢(E, F)`. -/
@[simp]
theorem fourierPhysInvCLM_fourierPhysCLM (f : 𝓢(E, F)) :
    fourierPhysInvCLM E F (fourierPhysCLM E F f) = f := by
  ext x; rw [fourierPhysInvCLM_apply]
  have hcoe : (fourierPhysCLM E F f : E → F) = fun ξ ↦ 𝓕 (f : E → F) ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ; rw [fourierPhysCLM_apply, fourier_coe]
  rw [fourierInv_coe, hcoe, TauCeti.fourierInv_comp_smul, inv_inv, smul_smul,
    smul_inv_smul₀ two_mul_pi_ne_zero,
    f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable, inv_pow, abs_inv,
    abs_of_pos (pow_pos two_mul_pi_pos _), inv_inv,
    inv_mul_cancel₀ (pow_ne_zero _ two_mul_pi_ne_zero), one_smul]

/-- Right inversion for the physics-normalized Fourier transform on `𝓢(E, F)`. -/
@[simp]
theorem fourierPhysCLM_fourierPhysInvCLM (g : 𝓢(E, F)) :
    fourierPhysCLM E F (fourierPhysInvCLM E F g) = g := by
  ext ξ; rw [fourierPhysCLM_apply, fourier_coe]
  have hcoe : (fourierPhysInvCLM E F g : E → F) = fun x ↦
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • 𝓕⁻ (g : E → F) ((2 * Real.pi)⁻¹ • x) := by
    ext x; rw [fourierPhysInvCLM_apply, fourierInv_coe]
  have hsmul (x : E) : 𝐞 (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) •
      (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • 𝓕⁻ (g : E → F) ((2 * Real.pi)⁻¹ • x)) =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) •
        (𝐞 (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) • 𝓕⁻ (g : E → F) ((2 * Real.pi)⁻¹ • x)) := smul_comm ..
  rw [hcoe, Real.fourier_eq]; simp_rw [hsmul, integral_smul]
  rw [← Real.fourier_eq, TauCeti.fourier_comp_smul, inv_inv, smul_smul,
    smul_inv_smul₀ two_mul_pi_ne_zero,
    g.continuous.fourier_fourierInv_eq g.integrable (𝓕 g).integrable, inv_pow, abs_inv,
    abs_of_pos (pow_pos two_mul_pi_pos _), inv_inv,
    inv_mul_cancel₀ (pow_ne_zero _ two_mul_pi_ne_zero), one_smul]

/-- Applying `fourierPhysCLM` twice reflects and rescales by `(2π)^d`. -/
theorem fourierPhysCLM_fourierPhysCLM_apply (f : 𝓢(E, F)) (x : E) :
    fourierPhysCLM E F (fourierPhysCLM E F f) x =
      ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) • f (-x) := by
  rw [fourierPhysCLM_eq_smul_fourierPhysInvCLM_neg, fourierPhysInvCLM_fourierPhysCLM]

/-- Total integral of `fourierPhysInvCLM E F g` equals `g 0`. -/
theorem integral_fourierPhysInvCLM (g : 𝓢(E, F)) :
    ∫ x : E, fourierPhysInvCLM E F g x = g 0 := by
  rw [← fourierPhysCLM_apply_zero, fourierPhysCLM_fourierPhysInvCLM]

/-- Continuous `ℂ`-linear equivalence `𝓢(E, F) ≃L[ℂ] 𝓢(E, F)` via `fourierPhysCLM`. -/
def fourierPhysCLE : 𝓢(E, F) ≃L[ℂ] 𝓢(E, F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (fourierPhysCLM E F) (fourierPhysInvCLM E F)
    (ContinuousLinearMap.ext (fourierPhysCLM_fourierPhysInvCLM E F))
    (ContinuousLinearMap.ext (fourierPhysInvCLM_fourierPhysCLM E F))

@[simp, grind =]
theorem fourierPhysCLE_apply (f : 𝓢(E, F)) : fourierPhysCLE E F f = fourierPhysCLM E F f := rfl

@[simp, grind =]
theorem fourierPhysCLE_symm_apply (g : 𝓢(E, F)) :
    (fourierPhysCLE E F).symm g = fourierPhysInvCLM E F g := rfl

end Inversion

section DualityAndLaplacian

/-- Parseval duality `∫ ξ, fourierPhysCLM E ℂ f ξ • g ξ = ∫ x, f x • fourierPhysCLM E F g x`. -/
theorem integral_fourierPhysCLM_smul_eq [CompleteSpace F] (f : 𝓢(E, ℂ)) (g : 𝓢(E, F)) :
    ∫ ξ : E, fourierPhysCLM E ℂ f ξ • g ξ = ∫ x : E, f x • fourierPhysCLM E F g x := by
  let gScaled : 𝓢(E, F) := compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) two_mul_pi_ne_zero)) g
  have h1 : ∫ ξ : E, fourierPhysCLM E ℂ f ξ • g ξ =
      ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) • ∫ η : E, (𝓕 f η : ℂ) • gScaled η := by
    have hpt : (fun ξ : E ↦ fourierPhysCLM E ℂ f ξ • g ξ) = fun ξ ↦
        (𝓕 f ((2 * Real.pi)⁻¹ • ξ) : ℂ) • gScaled ((2 * Real.pi)⁻¹ • ξ) := by
      ext ξ; rw [fourierPhysCLM_apply]; congr 1
      change g ξ = g ((2 * Real.pi) • (2 * Real.pi)⁻¹ • ξ); rw [smul_inv_smul₀ two_mul_pi_ne_zero]
    rw [hpt, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun η : E ↦ (𝓕 f η : ℂ) • gScaled η) two_mul_pi_pos.le]
  have h2 : 𝓕 gScaled = ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • fourierPhysCLM E F g := by
    ext x; rw [fourier_coe]
    have hgcoe : (gScaled : E → F) = fun ξ ↦ g ((2 * Real.pi) • ξ) := rfl
    rw [hgcoe, TauCeti.fourier_comp_smul, abs_of_pos (pow_pos two_mul_pi_pos _),
      smul_apply, fourierPhysCLM_apply, fourier_coe, inv_pow]
  rw [h1, integral_fourier_smul_eq f gScaled]
  have hmul : ∫ x : E, f x • 𝓕 gScaled x =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • ∫ x : E, f x • fourierPhysCLM E F g x := by
    rw [← integral_smul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hx := congrArg (· x) h2; simp only [smul_apply] at hx ⊢; rw [hx, smul_comm]
  rw [hmul, smul_smul, ← mul_pow, mul_inv_cancel₀ two_mul_pi_ne_zero, one_pow, one_smul]

/-- Parseval duality `∫ ξ, fourierPhysCLM E ℂ f ξ * g ξ = ∫ x, f x * fourierPhysCLM E ℂ g x`. -/
theorem integral_fourierPhysCLM_mul_eq (f g : 𝓢(E, ℂ)) :
    ∫ ξ : E, fourierPhysCLM E ℂ f ξ * g ξ = ∫ x : E, f x * fourierPhysCLM E ℂ g x :=
  integral_fourierPhysCLM_smul_eq E ℂ f g

/-- Parseval duality
`∫ x, fourierPhysInvCLM E ℂ f x * g x = ∫ ξ, f ξ * fourierPhysInvCLM E ℂ g ξ`. -/
theorem integral_fourierPhysInvCLM_mul_eq (f g : 𝓢(E, ℂ)) :
    ∫ x : E, fourierPhysInvCLM E ℂ f x * g x = ∫ ξ : E, f ξ * fourierPhysInvCLM E ℂ g ξ := by
  simpa only [fourierPhysCLM_fourierPhysInvCLM] using
    (integral_fourierPhysCLM_mul_eq E (fourierPhysInvCLM E ℂ f) (fourierPhysInvCLM E ℂ g)).symm

variable {F}

/-- Laplacian intertwining `fourierPhysCLM E F (-Δ f) = ‖·‖² • fourierPhysCLM E F f`. -/
theorem fourierPhysCLM_neg_laplacian (f : 𝓢(E, F)) :
    fourierPhysCLM E F (-Δ f) =
      smulLeftCLM F (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (fourierPhysCLM E F f) := by
  ext ξ; have htg : (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hreal : -(-(2 * Real.pi) ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [two_mul_pi_ne_zero]
  rw [map_neg, neg_apply, fourierPhysCLM_apply, SchwartzMap.fourier_laplacian_apply,
    smulLeftCLM_apply_apply htg, fourierPhysCLM_apply, ← neg_smul, ← Complex.coe_smul, hreal]

/-- Dual Laplacian intertwining `-Δ (fourierPhysCLM E F f) = fourierPhysCLM E F (‖·‖² • f)`. -/
theorem neg_laplacian_fourierPhysCLM [CompleteSpace F] (f : 𝓢(E, F)) :
    -Δ (fourierPhysCLM E F f) =
      fourierPhysCLM E F (smulLeftCLM F (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) f) := by
  have htg : (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have h := fourierPhysCLM_neg_laplacian E (fourierPhysCLM E F f)
  have heq : smulLeftCLM F (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ))
      (fourierPhysCLM E F (fourierPhysCLM E F f)) = fourierPhysCLM E F (fourierPhysCLM E F
        (smulLeftCLM F (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) f)) := by
    ext x; rw [smulLeftCLM_apply_apply htg, fourierPhysCLM_fourierPhysCLM_apply,
      fourierPhysCLM_fourierPhysCLM_apply, smulLeftCLM_apply_apply htg, norm_neg, smul_comm]
  rw [heq] at h; exact (fourierPhysCLE E F).injective h

end DualityAndLaplacian
end FourierPhys
end SchwartzMap

/-! ### Physics-normalized Fourier transform on tempered distributions -/

namespace TemperedDistribution
section FourierPhys

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The physics-normalized Fourier transform on `𝓢'(E, F)`, dual to `SchwartzMap.fourierPhysCLM`. -/
def fourierPhysCLM : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.fourierPhysCLM E ℂ)

@[simp, grind =]
theorem fourierPhysCLM_apply (u : 𝓢'(E, F)) (g : 𝓢(E, ℂ)) :
    fourierPhysCLM E F u g = u (SchwartzMap.fourierPhysCLM E ℂ g) := rfl

/-- The physics-normalized inverse Fourier transform on `𝓢'(E, F)`. -/
def fourierPhysInvCLM : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.fourierPhysInvCLM E ℂ)

@[simp, grind =]
theorem fourierPhysInvCLM_apply (u : 𝓢'(E, F)) (g : 𝓢(E, ℂ)) :
    fourierPhysInvCLM E F u g = u (SchwartzMap.fourierPhysInvCLM E ℂ g) := rfl

/-- Left inversion for `TemperedDistribution.fourierPhysCLM`. -/
@[simp]
theorem fourierPhysInvCLM_fourierPhysCLM (u : 𝓢'(E, F)) :
    fourierPhysInvCLM E F (fourierPhysCLM E F u) = u := by ext g; simp

/-- Right inversion for `TemperedDistribution.fourierPhysCLM`. -/
@[simp]
theorem fourierPhysCLM_fourierPhysInvCLM (u : 𝓢'(E, F)) :
    fourierPhysCLM E F (fourierPhysInvCLM E F u) = u := by ext g; simp

/-- Consistency of `TemperedDistribution.fourierPhysCLM` with embedding from `𝓢(E, F)`. -/
theorem fourierPhysCLM_toTemperedDistributionCLM_eq [CompleteSpace F] (f : 𝓢(E, F)) :
    fourierPhysCLM E F (f : 𝓢'(E, F)) = SchwartzMap.fourierPhysCLM E F f := by
  ext g; simpa [SchwartzMap.coe_apply] using SchwartzMap.integral_fourierPhysCLM_smul_eq E F g f

/-- The physics-normalized Fourier transform of `delta 0` is Lebesgue volume `1`. -/
@[simp]
theorem fourierPhysCLM_delta_zero :
    fourierPhysCLM E ℂ (delta (0 : E)) = volume.toTemperedDistribution := by
  ext g; rw [fourierPhysCLM_apply, delta_apply, SchwartzMap.fourierPhysCLM_apply_zero]; rfl

/-- The physics-normalized inverse Fourier transform of Lebesgue volume `1` is `delta 0`. -/
@[simp]
theorem fourierPhysInvCLM_volume :
    fourierPhysInvCLM E ℂ volume.toTemperedDistribution = delta (0 : E) := by
  ext g; rw [fourierPhysInvCLM_apply, delta_apply]
  exact SchwartzMap.integral_fourierPhysInvCLM E ℂ g

/-- Distributional Laplacian intertwining
`fourierPhysCLM E F (-Δ u) = ‖·‖² • fourierPhysCLM E F u`. -/
theorem fourierPhysCLM_neg_laplacian (u : 𝓢'(E, F)) :
    fourierPhysCLM E F (-Δ u) =
      smulLeftCLM F (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) (fourierPhysCLM E F u) := by
  ext g; rw [fourierPhysCLM_apply, neg_apply, laplacian_apply_apply, ← map_neg,
    SchwartzMap.neg_laplacian_fourierPhysCLM, smulLeftCLM_apply_apply, fourierPhysCLM_apply]

end FourierPhys
end TemperedDistribution

/-! ### Fourier-flat space `Ψ(E)` and Lizorkin space `𝒵(E)` -/

namespace SchwartzMap
section LizorkinSpaces

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fourier-flat Schwartz space `Ψ(E)` of Schwartz functions flat at `0`. -/
def psiSubmodule : Submodule ℂ 𝓢(E, ℂ) := flatSubmodule ℂ ({0} : Set E)

variable {E}

/-- Definitional unfolding of `SchwartzMap.psiSubmodule`. -/
theorem psiSubmodule_def : psiSubmodule E = flatSubmodule ℂ ({0} : Set E) := rfl

@[simp, grind =]
theorem mem_psiSubmodule_iff {ψ : 𝓢(E, ℂ)} :
    ψ ∈ psiSubmodule E ↔ ∀ n : ℕ, iteratedFDeriv ℝ n ψ 0 = 0 := by
  simp [psiSubmodule_def, mem_flatSubmodule_iff]

/-- Every element of `psiSubmodule E` vanishes at `0`. -/
theorem apply_zero_of_mem_psiSubmodule {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ psiSubmodule E) : ψ 0 = 0 :=
  apply_eq_zero_of_mem_flatSubmodule hψ rfl

/-- `psiSubmodule E` is closed in the Schwartz topology. -/
theorem isClosed_psiSubmodule : IsClosed (psiSubmodule E : Set 𝓢(E, ℂ)) :=
  isClosed_flatSubmodule ({0} : Set E)

/-- Multiplication by any function `g : E → ℂ` preserves `psiSubmodule E`. -/
theorem smulLeftCLM_mem_psiSubmodule (g : E → ℂ) {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ psiSubmodule E) :
    smulLeftCLM ℂ g ψ ∈ psiSubmodule E := smulLeftCLM_mem_flatSubmodule g hψ

end LizorkinSpaces

section LizorkinSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Polynomial products `x ↦ ∏ i, (⟪x, v i⟫ : ℂ)` have temperate growth. -/
theorem hasTemperateGrowth_prod_inner {n : ℕ} (v : Fin n → E) :
    (fun x : E ↦ ∏ i, (⟪x, v i⟫ : ℂ)).HasTemperateGrowth := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfun : (fun x : E ↦ ∏ i, (⟪x, v i⟫ : ℂ)) =
        (fun x : E ↦ (⟪x, v 0⟫ : ℂ)) * (fun x : E ↦ ∏ i, (⟪x, v (Fin.succ i)⟫ : ℂ)) :=
      funext fun _ ↦ Fin.prod_univ_succ _
    rw [hfun]; exact (Complex.hasTemperateGrowth_ofReal.comp (by fun_prop)).mul (ih (Fin.tail v))

private theorem integrable_prod_inner_mul {n : ℕ} (v : Fin n → E) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ (∏ i, (⟪x, v i⟫ : ℂ)) * φ x) :=
  ((smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, v i⟫ : ℂ)) φ).integrable (μ := volume)).congr
    (.of_forall fun x ↦ by simp [smulLeftCLM_apply_apply (hasTemperateGrowth_prod_inner v)])

variable (E) in
/-- The Lizorkin space `𝒵(E)` of complex Schwartz functions with vanishing polynomial moments. -/
def lizorkinSubmodule : Submodule ℂ 𝓢(E, ℂ) where
  carrier := {φ : 𝓢(E, ℂ) | ∀ (n : ℕ) (v : Fin n → E), ∫ x : E, (∏ i, (⟪x, v i⟫ : ℂ)) * φ x = 0}
  zero_mem' n v := by simp
  add_mem' {φ ψ} hφ hψ n v := by
    have hadd : (fun x : E ↦ (∏ i, (⟪x, v i⟫ : ℂ)) * (φ + ψ) x) =
        fun x ↦ (∏ i, (⟪x, v i⟫ : ℂ)) * φ x + (∏ i, (⟪x, v i⟫ : ℂ)) * ψ x :=
      funext fun x ↦ by simp [mul_add]
    change ∫ x : E, (∏ i, (⟪x, v i⟫ : ℂ)) * (φ + ψ) x = 0
    rw [hadd, integral_add (integrable_prod_inner_mul v φ) (integrable_prod_inner_mul v ψ),
      hφ n v, hψ n v, add_zero]
  smul_mem' c {φ} hφ n v := by
    have hsmul : (fun x : E ↦ (∏ i, (⟪x, v i⟫ : ℂ)) * (c • φ) x) =
        fun x ↦ c * ((∏ i, (⟪x, v i⟫ : ℂ)) * φ x) := funext fun x ↦ by simp [mul_left_comm]
    change ∫ x : E, (∏ i, (⟪x, v i⟫ : ℂ)) * (c • φ) x = 0
    rw [hsmul, integral_const_mul, hφ n v, mul_zero]

@[simp, grind =]
theorem mem_lizorkinSubmodule_iff {φ : 𝓢(E, ℂ)} :
    φ ∈ lizorkinSubmodule E ↔
      ∀ (n : ℕ) (v : Fin n → E), ∫ x : E, (∏ i, (⟪x, v i⟫ : ℂ)) * φ x = 0 := Iff.rfl

private theorem prod_pow_eq_prod_inner {d : ℕ} (s : ℕ) :
    ∀ α : Fin d → ℕ, (∑ j, α j) = s →
      ∃ v : Fin s → EuclideanSpace ℝ (Fin d),
        ∀ x : EuclideanSpace ℝ (Fin d), (∏ j, (x j : ℂ) ^ α j) = ∏ k, (⟪x, v k⟫ : ℂ) := by
  induction s with
  | zero =>
    intro α hα; refine ⟨Fin.elim0, fun x ↦ ?_⟩
    have h0 (j : Fin d) : α j = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hα)
    simp [h0]
  | succ s ih =>
    intro α hα
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, 0 < α j₀ := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ Nat.eq_zero_of_le_zero (hall j); omega
    let α' : Fin d → ℕ := Function.update α j₀ (α j₀ - 1)
    have hα' : ∑ j, α' j = s := by
      have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀)
      have h2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ j₀)
      have hs : (∑ j ∈ Finset.univ.erase j₀, α' j) = ∑ j ∈ Finset.univ.erase j₀, α j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ α
      have hj0eq : α' j₀ = α j₀ - 1 := Function.update_self j₀ _ α; omega
    obtain ⟨v', hv'⟩ := ih α' hα'
    refine ⟨Fin.cons (EuclideanSpace.single j₀ 1) v', fun x ↦ ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
      one_mul, ← hv' x]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j : ℂ) ^ α j) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j : ℂ) ^ α' j) (Finset.mem_univ j₀)]
    have hpow : (x j₀ : ℂ) ^ α j₀ = (x j₀ : ℂ) * (x j₀ : ℂ) ^ α' j₀ := by
      rw [show α j₀ = α' j₀ + 1 by simp [α', Nat.sub_add_cancel hj₀], pow_succ']
    have herase : (∏ j ∈ Finset.univ.erase j₀, (x j : ℂ) ^ α' j) =
        ∏ j ∈ Finset.univ.erase j₀, (x j : ℂ) ^ α j := Finset.prod_congr rfl fun j hj ↦ by
      simp [α', Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hpow, herase, mul_assoc]

/-- On `EuclideanSpace ℝ (Fin d)`, coordinate monomials have temperate growth. -/
theorem hasTemperateGrowth_monomial_euclidean {d : ℕ} (α : Fin d → ℕ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i, (x i : ℂ) ^ α i).HasTemperateGrowth := by
  obtain ⟨w, hw⟩ := prod_pow_eq_prod_inner (∑ i, α i) α rfl
  simpa only [← hw] using hasTemperateGrowth_prod_inner w

private theorem integral_monomial_mul_prod_inner_eq_zero {d : ℕ}
    {φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hφ : ∀ α : Fin d → ℕ,
      ∫ x : EuclideanSpace ℝ (Fin d), (∏ i, (x i : ℂ) ^ α i) * φ x = 0) (n : ℕ) :
    ∀ (α : Fin d → ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∏ j, (x j : ℂ) ^ α j) * (∏ i, (⟪x, v i⟫ : ℂ)) * φ x = 0 := by
  induction n with
  | zero => intro α v; simpa only [Fin.prod_univ_zero, mul_one] using hφ α
  | succ n ih =>
    intro α v
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        (⟪x, v 0⟫ : ℂ) = ∑ j, (v 0 j : ℂ) * (x j : ℂ) := by
      rw [PiLp.inner_apply]; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
    have hsplit : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∏ j, (x j : ℂ) ^ α j) * (∏ i, (⟪x, v i⟫ : ℂ)) * φ x) =
        fun x ↦ ∑ j, (v 0 j : ℂ) *
          ((∏ k, (x k : ℂ) ^ Function.update α j (α j + 1) k) *
            (∏ i, (⟪x, v (Fin.succ i)⟫ : ℂ)) * φ x) := by
      ext x; rw [Fin.prod_univ_succ, hinner x, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (∏ k, (x k : ℂ) ^ Function.update α j (α j + 1) k) =
          (x j : ℂ) * ∏ k, (x k : ℂ) ^ α k := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ (x k : ℂ) ^ Function.update α j (α j + 1) k) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ (x k : ℂ) ^ α k) (Finset.mem_univ j)]
        have h1 : (x j : ℂ) ^ Function.update α j (α j + 1) j = (x j : ℂ) * (x j : ℂ) ^ α j := by
          simp [pow_succ']
        have h2 : (∏ k ∈ Finset.univ.erase j, (x k : ℂ) ^ Function.update α j (α j + 1) k) =
            ∏ k ∈ Finset.univ.erase j, (x k : ℂ) ^ α k := Finset.prod_congr rfl fun k hk ↦ by
          simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [h1, h2, mul_assoc]
      rw [hpow]; ring
    rw [hsplit, integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [integral_const_mul]
      simpa [Fin.tail] using congrArg ((v 0 j : ℂ) * ·)
        (ih (Function.update α j (α j + 1)) (Fin.tail v))
    · intro j _
      let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (v 0 j : ℂ) *
        ((∏ k, (x k : ℂ) ^ Function.update α j (α j + 1) k) *
          (∏ i, (⟪x, v (Fin.succ i)⟫ : ℂ)))
      have htg : g.HasTemperateGrowth := (Function.HasTemperateGrowth.const _).mul
        ((hasTemperateGrowth_monomial_euclidean _).mul (hasTemperateGrowth_prod_inner (Fin.tail v)))
      exact ((smulLeftCLM ℂ g φ).integrable (μ := volume)).congr
        (.of_forall fun x ↦ by simp [g, smulLeftCLM_apply_apply htg, mul_assoc])

/-- On `EuclideanSpace ℝ (Fin d)`, membership in `lizorkinSubmodule` is equivalent to vanishing of
all coordinate-monomial moments `∫ x, (∏ i, (x i : ℂ) ^ α i) * φ x = 0`. -/
theorem mem_lizorkinSubmodule_euclidean_iff {d : ℕ} {φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} :
    φ ∈ lizorkinSubmodule (EuclideanSpace ℝ (Fin d)) ↔
      ∀ α : Fin d → ℕ,
        ∫ x : EuclideanSpace ℝ (Fin d), (∏ i, (x i : ℂ) ^ α i) * φ x = 0 := by
  refine ⟨fun hφ α ↦ ?_, fun hφ n v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := prod_pow_eq_prod_inner (∑ i, α i) α rfl; simpa only [hv] using hφ (∑ i, α i) v
  · simpa using integral_monomial_mul_prod_inner_eq_zero hφ n (fun _ ↦ 0) v

private theorem iteratedLineDerivOp_fourier_eq (φ : 𝓢(E, ℂ)) (n : ℕ) : ∀ v : Fin n → E,
    ∂^{v} (𝓕 φ) = (-(2 * Real.pi * Complex.I)) ^ n •
      𝓕 (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, v i⟫ : ℂ)) φ) := by
  induction n with
  | zero => intro v; simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ n ih =>
    intro v; rw [LineDeriv.iteratedLineDerivOp_succ_left, ih (Fin.tail v),
      LineDeriv.lineDerivOp_smul, lineDerivOp_fourier_eq]
    have hinner : (inner ℝ · (v 0)).HasTemperateGrowth := by fun_prop
    have hsm : smulLeftCLM ℂ (inner ℝ · (v 0))
        (smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, Fin.tail v i⟫ : ℂ)) φ) =
        smulLeftCLM ℂ (fun x : E ↦ ∏ i, (⟪x, v i⟫ : ℂ)) φ := by
      ext x; rw [smulLeftCLM_apply_apply hinner,
        smulLeftCLM_apply_apply (hasTemperateGrowth_prod_inner (Fin.tail v)),
        smulLeftCLM_apply_apply (hasTemperateGrowth_prod_inner v)]
      simp only [Complex.real_smul, Fin.prod_univ_succ, Fin.tail, smul_eq_mul, mul_assoc]
    rw [hsm, FourierTransform.fourier_smul, smul_smul, ← pow_succ]

/-- Iterated Fréchet derivatives of `𝓕 φ` at `0` compute the polynomial moments of `φ`. -/
theorem iteratedFDeriv_fourier_zero (φ : 𝓢(E, ℂ)) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (𝓕 φ : 𝓢(E, ℂ)) 0 v =
      (-(2 * Real.pi * Complex.I)) ^ n * ∫ x : E, (∏ i, (⟪x, v i⟫ : ℂ)) * φ x := by
  rw [← iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDerivOp_fourier_eq, smul_apply,
    fourier_coe, Real.fourier_eq]
  simp [smulLeftCLM_apply_apply (hasTemperateGrowth_prod_inner v)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem iteratedLineDerivOp_compCLMOfContinuousLinearEquiv
    (g : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) (n : ℕ) (v : Fin n → E) :
    ∂^{v} (compCLMOfContinuousLinearEquiv ℂ g f) =
      compCLMOfContinuousLinearEquiv ℂ g (∂^{fun i ↦ g (v i)} f) := by
  induction n with
  | zero => simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, ih (Fin.tail v),
      lineDerivOp_compCLMOfContinuousLinearEquiv]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mem_psiSubmodule_compCLMOfContinuousLinearEquiv_iff
    (g : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) :
    compCLMOfContinuousLinearEquiv ℂ g f ∈ psiSubmodule E ↔ f ∈ psiSubmodule E := by
  simp only [mem_psiSubmodule_iff]; refine ⟨fun hf n ↦ ?_, fun hf n ↦ ?_⟩
  · ext w; have h := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℂ ↦
      L (fun i ↦ g.symm (w i))) (hf n)
    rw [← iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDerivOp_compCLMOfContinuousLinearEquiv,
      compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_zero,
      iteratedLineDerivOp_eq_iteratedFDeriv] at h
    simpa using h
  · ext v; rw [← iteratedLineDerivOp_eq_iteratedFDeriv,
      iteratedLineDerivOp_compCLMOfContinuousLinearEquiv, compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, map_zero, iteratedLineDerivOp_eq_iteratedFDeriv, hf n,
      zero_apply, zero_apply]

/-- **Fundamental Fourier characterization of Lizorkin space**: `φ ∈ 𝒵(E) ↔ 𝓕 φ ∈ Ψ(E)`. -/
theorem mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule {φ : 𝓢(E, ℂ)} :
    φ ∈ lizorkinSubmodule E ↔ 𝓕 φ ∈ psiSubmodule E := by
  rw [mem_lizorkinSubmodule_iff, mem_psiSubmodule_iff]
  have hconst : -(2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨fun hφ n ↦ ?_, fun hφ n v ↦ ?_⟩
  · ext v; rw [iteratedFDeriv_fourier_zero, hφ n v, mul_zero, zero_apply]
  · have hv := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℂ ↦ L v) (hφ n)
    rw [iteratedFDeriv_fourier_zero, zero_apply, mul_eq_zero] at hv
    exact hv.resolve_left (pow_ne_zero n hconst)

/-- Inverse-Fourier characterization of Lizorkin space: `φ ∈ 𝒵(E) ↔ 𝓕⁻ φ ∈ Ψ(E)`. -/
theorem mem_lizorkinSubmodule_iff_fourierInv_mem_psiSubmodule {φ : 𝓢(E, ℂ)} :
    φ ∈ lizorkinSubmodule E ↔ 𝓕⁻ φ ∈ psiSubmodule E := by
  rw [mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule, fourierInv_apply_eq]
  exact (mem_psiSubmodule_compCLMOfContinuousLinearEquiv_iff
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv (𝓕 φ)).symm

/-- Physics-normalized Fourier characterization `φ ∈ 𝒵(E) ↔ fourierPhysCLM E ℂ φ ∈ Ψ(E)`. -/
theorem mem_lizorkinSubmodule_iff_fourierPhysCLM_mem_psiSubmodule {φ : 𝓢(E, ℂ)} :
    φ ∈ lizorkinSubmodule E ↔ fourierPhysCLM E ℂ φ ∈ psiSubmodule E := by
  rw [mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule]
  exact (mem_psiSubmodule_compCLMOfContinuousLinearEquiv_iff (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero two_mul_pi_ne_zero))) (𝓕 φ)).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smul_mem_psiSubmodule_iff {c : ℝ} (hc : c ≠ 0) {f : 𝓢(E, ℂ)} :
    c • f ∈ psiSubmodule E ↔ f ∈ psiSubmodule E := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [Complex.coe_smul] using (psiSubmodule E).smul_mem (c : ℂ) h⟩
  have h' := (psiSubmodule E).smul_mem (c⁻¹ : ℂ) h
  rwa [← Complex.coe_smul, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hc, Complex.ofReal_one, one_smul] at h'

/-- Physics-normalized inverse-Fourier characterization
`φ ∈ 𝒵(E) ↔ fourierPhysInvCLM E ℂ φ ∈ Ψ(E)`. -/
theorem mem_lizorkinSubmodule_iff_fourierPhysInvCLM_mem_psiSubmodule {φ : 𝓢(E, ℂ)} :
    φ ∈ lizorkinSubmodule E ↔ fourierPhysInvCLM E ℂ φ ∈ psiSubmodule E := by
  rw [mem_lizorkinSubmodule_iff_fourierInv_mem_psiSubmodule]
  change _ ↔ ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) • compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero two_mul_pi_ne_zero)))
      (𝓕⁻ φ) ∈ psiSubmodule E
  rw [smul_mem_psiSubmodule_iff (pow_ne_zero _ (inv_ne_zero two_mul_pi_ne_zero)),
    mem_psiSubmodule_compCLMOfContinuousLinearEquiv_iff]

/-- Dual Fourier characterization `ψ ∈ Ψ(E) ↔ 𝓕 ψ ∈ 𝒵(E)`. -/
theorem mem_psiSubmodule_iff_fourier_mem_lizorkinSubmodule {ψ : 𝓢(E, ℂ)} :
    ψ ∈ psiSubmodule E ↔ 𝓕 ψ ∈ lizorkinSubmodule E := by
  rw [mem_lizorkinSubmodule_iff_fourierInv_mem_psiSubmodule, FourierTransform.fourierInv_fourier_eq]

/-- Dual inverse-Fourier characterization `ψ ∈ Ψ(E) ↔ 𝓕⁻ ψ ∈ 𝒵(E)`. -/
theorem mem_psiSubmodule_iff_fourierInv_mem_lizorkinSubmodule {ψ : 𝓢(E, ℂ)} :
    ψ ∈ psiSubmodule E ↔ 𝓕⁻ ψ ∈ lizorkinSubmodule E := by
  rw [mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule, FourierTransform.fourier_fourierInv_eq]

/-- Dual physics-normalized inverse-Fourier characterization
`ψ ∈ Ψ(E) ↔ fourierPhysInvCLM E ℂ ψ ∈ 𝒵(E)`. -/
theorem mem_psiSubmodule_iff_fourierPhysInvCLM_mem_lizorkinSubmodule {ψ : 𝓢(E, ℂ)} :
    ψ ∈ psiSubmodule E ↔ fourierPhysInvCLM E ℂ ψ ∈ lizorkinSubmodule E := by
  rw [mem_lizorkinSubmodule_iff_fourierPhysCLM_mem_psiSubmodule, fourierPhysCLM_fourierPhysInvCLM]

/-- Dual physics-normalized Fourier characterization `ψ ∈ Ψ(E) ↔ fourierPhysCLM E ℂ ψ ∈ 𝒵(E)`. -/
theorem mem_psiSubmodule_iff_fourierPhysCLM_mem_lizorkinSubmodule {ψ : 𝓢(E, ℂ)} :
    ψ ∈ psiSubmodule E ↔ fourierPhysCLM E ℂ ψ ∈ lizorkinSubmodule E := by
  rw [mem_lizorkinSubmodule_iff_fourierPhysInvCLM_mem_psiSubmodule,
    fourierPhysInvCLM_fourierPhysCLM]

/-- `lizorkinSubmodule E` is closed in the Schwartz topology. -/
theorem isClosed_lizorkinSubmodule : IsClosed (lizorkinSubmodule E : Set 𝓢(E, ℂ)) := by
  have hpre : (lizorkinSubmodule E : Set 𝓢(E, ℂ)) =
      (fourierCLM ℂ 𝓢(E, ℂ)) ⁻¹' (psiSubmodule E : Set 𝓢(E, ℂ)) :=
    Set.ext fun _ ↦ mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule
  rw [hpre]; exact isClosed_psiSubmodule.preimage (fourierCLM ℂ 𝓢(E, ℂ)).continuous

variable (E) in
/-- Topological `ℂ`-linear equivalence `𝒵(E) ≃L[ℂ] Ψ(E)` induced by `𝓕` and `𝓕⁻`. -/
def lizorkinFourierCLE : lizorkinSubmodule E ≃L[ℂ] psiSubmodule E where
  toFun φ := ⟨𝓕 (φ : 𝓢(E, ℂ)), mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule.mp φ.property⟩
  invFun ψ := ⟨𝓕⁻ (ψ : 𝓢(E, ℂ)), mem_psiSubmodule_iff_fourierInv_mem_lizorkinSubmodule.mp
      ψ.property⟩
  map_add' _ _ := by ext; simp [FourierTransform.fourier_add]
  map_smul' _ _ := by ext; simp [FourierTransform.fourier_smul]
  left_inv _ := by ext; simp [FourierTransform.fourierInv_fourier_eq]
  right_inv _ := by ext; simp [FourierTransform.fourier_fourierInv_eq]
  continuous_toFun := ((fourierCLM ℂ 𝓢(E, ℂ)).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((fourierInvCLM ℂ 𝓢(E, ℂ)).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem lizorkinFourierCLE_apply_coe (φ : lizorkinSubmodule E) :
    ((lizorkinFourierCLE E φ : psiSubmodule E) : 𝓢(E, ℂ)) = 𝓕 (φ : 𝓢(E, ℂ)) := rfl

@[simp, grind =]
theorem lizorkinFourierCLE_symm_apply_coe (ψ : psiSubmodule E) :
    (((lizorkinFourierCLE E).symm ψ : lizorkinSubmodule E) : 𝓢(E, ℂ)) = 𝓕⁻ (ψ : 𝓢(E, ℂ)) := rfl

variable (E) in
/-- Topological `ℂ`-linear equivalence `𝒵(E) ≃L[ℂ] Ψ(E)` induced by `fourierPhysCLM`. -/
def lizorkinFourierPhysCLE : lizorkinSubmodule E ≃L[ℂ] psiSubmodule E where
  toFun φ := ⟨fourierPhysCLM E ℂ (φ : 𝓢(E, ℂ)),
    mem_lizorkinSubmodule_iff_fourierPhysCLM_mem_psiSubmodule.mp φ.property⟩
  invFun ψ := ⟨fourierPhysInvCLM E ℂ (ψ : 𝓢(E, ℂ)),
    mem_psiSubmodule_iff_fourierPhysInvCLM_mem_lizorkinSubmodule.mp ψ.property⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  continuous_toFun := ((fourierPhysCLM E ℂ).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((fourierPhysInvCLM E ℂ).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem lizorkinFourierPhysCLE_apply_coe (φ : lizorkinSubmodule E) :
    ((lizorkinFourierPhysCLE E φ : psiSubmodule E) : 𝓢(E, ℂ)) =
      fourierPhysCLM E ℂ (φ : 𝓢(E, ℂ)) := rfl

@[simp, grind =]
theorem lizorkinFourierPhysCLE_symm_apply_coe (ψ : psiSubmodule E) :
    (((lizorkinFourierPhysCLE E).symm ψ : lizorkinSubmodule E) : 𝓢(E, ℂ)) =
      fourierPhysInvCLM E ℂ (ψ : 𝓢(E, ℂ)) := rfl

variable (E) in
/-- Topological `ℂ`-linear equivalence `Ψ(E) ≃L[ℂ] 𝒵(E)` sending `ψ ↦ fourierPhysCLM E ℂ ψ`. -/
def psiToLizorkinPhysCLE : psiSubmodule E ≃L[ℂ] lizorkinSubmodule E where
  toFun ψ := ⟨fourierPhysCLM E ℂ (ψ : 𝓢(E, ℂ)),
    mem_psiSubmodule_iff_fourierPhysCLM_mem_lizorkinSubmodule.mp ψ.property⟩
  invFun φ := ⟨fourierPhysInvCLM E ℂ (φ : 𝓢(E, ℂ)),
    mem_lizorkinSubmodule_iff_fourierPhysInvCLM_mem_psiSubmodule.mp φ.property⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  continuous_toFun := ((fourierPhysCLM E ℂ).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((fourierPhysInvCLM E ℂ).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem psiToLizorkinPhysCLE_apply_coe (ψ : psiSubmodule E) :
    ((psiToLizorkinPhysCLE E ψ : lizorkinSubmodule E) : 𝓢(E, ℂ)) =
      fourierPhysCLM E ℂ (ψ : 𝓢(E, ℂ)) := rfl

@[simp, grind =]
theorem psiToLizorkinPhysCLE_symm_apply_coe (φ : lizorkinSubmodule E) :
    (((psiToLizorkinPhysCLE E).symm φ : psiSubmodule E) : 𝓢(E, ℂ)) =
      fourierPhysInvCLM E ℂ (φ : 𝓢(E, ℂ)) := rfl

end LizorkinSubmodule
end SchwartzMap

/-! ### Lizorkin distributions `𝒵'(E)` and `Ψ'(E)` and uniqueness near zero -/

namespace TemperedDistribution
section LizorkinDistributions

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [AddCommGroup F] [Module ℂ F]

/-- The space of `F`-valued Lizorkin distributions `𝒵'(E, F)`. -/
abbrev LizorkinDistribution := SchwartzMap.lizorkinSubmodule E →L[ℂ] F

/-- The space of `F`-valued distributions `Ψ'(E, F)` on Fourier-flat test functions. -/
abbrev PsiDistribution := SchwartzMap.psiSubmodule E →L[ℂ] F

section Restriction
variable {E F} [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

/-- Canonical restriction map `𝓢'(E, F) →ₗ[ℂ] 𝒵'(E, F)`. -/
def toLizorkin : 𝓢'(E, F) →ₗ[ℂ] LizorkinDistribution E F where
  toFun u := { toFun φ := u φ.val, map_add' φ ψ := u.map_add φ.val ψ.val,
               map_smul' c φ := u.map_smul c φ.val, cont :=
                   u.continuous.comp continuous_subtypeVal }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toLizorkin_apply (u : 𝓢'(E, F)) (φ : SchwartzMap.lizorkinSubmodule E) :
    toLizorkin u φ = u (φ : 𝓢(E, ℂ)) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Canonical restriction map `𝓢'(E, F) →ₗ[ℂ] Ψ'(E, F)`. -/
def toPsi : 𝓢'(E, F) →ₗ[ℂ] PsiDistribution E F where
  toFun u := { toFun ψ := u ψ.val, map_add' ψ₁ ψ₂ := u.map_add ψ₁.val ψ₂.val,
               map_smul' c ψ := u.map_smul c ψ.val, cont :=
                   u.continuous.comp continuous_subtypeVal }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem toPsi_apply (u : 𝓢'(E, F)) (ψ : SchwartzMap.psiSubmodule E) :
    toPsi u ψ = u (ψ : 𝓢(E, ℂ)) := rfl

/-- Physics-normalized Fourier equivalence `𝒵'(E, F) ≃ₗ[ℂ] Ψ'(E, F)` via duality. -/
def fourierPhysLizorkinEquiv : LizorkinDistribution E F ≃ₗ[ℂ] PsiDistribution E F where
  toFun u := u.comp (SchwartzMap.psiToLizorkinPhysCLE E).toContinuousLinearMap
  invFun v := v.comp (SchwartzMap.psiToLizorkinPhysCLE E).symm.toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by ext φ; simp
  right_inv v := by ext ψ; simp

@[simp, grind =]
theorem fourierPhysLizorkinEquiv_apply (u : LizorkinDistribution E F)
    (ψ : SchwartzMap.psiSubmodule E) :
    fourierPhysLizorkinEquiv u ψ = u (SchwartzMap.psiToLizorkinPhysCLE E ψ) := rfl

@[simp, grind =]
theorem fourierPhysLizorkinEquiv_symm_apply (v : PsiDistribution E F)
    (φ : SchwartzMap.lizorkinSubmodule E) :
    fourierPhysLizorkinEquiv.symm v φ = v ((SchwartzMap.psiToLizorkinPhysCLE E).symm φ) := rfl

end Restriction
end LizorkinDistributions

section RestrictionNormed
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Compatibility of `fourierPhysLizorkinEquiv` with restriction from `𝓢'(E, F)`. -/
theorem fourierPhysLizorkinEquiv_toLizorkin (u : 𝓢'(E, F)) :
    fourierPhysLizorkinEquiv (toLizorkin u) = toPsi (fourierPhysCLM E F u) := by ext ψ; rfl

end RestrictionNormed

section Polynomials
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any polynomial product `x ↦ ∏ i, ⟪x, v i⟫` restricts to zero in `𝒵'(E)`. -/
theorem toLizorkin_prod_inner_eq_zero {n : ℕ} (v : Fin n → E) :
    toLizorkin ((SchwartzMap.hasTemperateGrowth_prod_inner v).toTemperedDistribution volume) =
      0 := by ext φ; simpa [mul_comm] using φ.property n v

/-- On `EuclideanSpace ℝ (Fin d)`, any monomial `x ↦ ∏ i, (x i) ^ α i` restricts to zero in
`𝒵(ℝ^d)`. -/
theorem toLizorkin_monomial_euclidean_eq_zero {d : ℕ} (α : Fin d → ℕ) :
    toLizorkin ((SchwartzMap.hasTemperateGrowth_monomial_euclidean α).toTemperedDistribution
      volume) = 0 := by
  ext φ; simpa [mul_comm] using SchwartzMap.mem_lizorkinSubmodule_euclidean_iff.mp φ.property α

end Polynomials

section LocalIntegrabilityUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A tempered distribution `u : 𝓢'(E, ℂ)` is *locally integrable near zero* if on some ball
`Metric.ball 0 r` (`r > 0`) it equals integration against `f ∈ L¹_loc(ball 0 r)`. -/
def IsLocallyIntegrableNearZero (u : 𝓢'(E, ℂ)) : Prop :=
  ∃ r > 0, ∃ f : E → ℂ, LocallyIntegrableOn f (Metric.ball 0 r) volume ∧
    ∀ φ : 𝓢(E, ℂ), tsupport (φ : E → ℂ) ⊆ Metric.ball 0 r → u φ = ∫ x : E, φ x * f x

/-- Definitional unfolding of `TemperedDistribution.IsLocallyIntegrableNearZero`. -/
theorem isLocallyIntegrableNearZero_def (u : 𝓢'(E, ℂ)) :
    IsLocallyIntegrableNearZero u ↔
      ∃ r > 0, ∃ f : E → ℂ, LocallyIntegrableOn f (Metric.ball 0 r) volume ∧
        ∀ φ : 𝓢(E, ℂ), tsupport (φ : E → ℂ) ⊆ Metric.ball 0 r → u φ = ∫ x : E, φ x * f x :=
  Iff.rfl

private theorem integrable_schwartz_mul_of_locallyIntegrableOn
    {r : ℝ} {f : E → ℂ} (hf : LocallyIntegrableOn f (Metric.ball 0 r) volume)
    {φ : 𝓢(E, ℂ)} (hφ : tsupport (φ : E → ℂ) ⊆ Metric.ball 0 r) :
    Integrable (fun x : E ↦ φ x * f x) := by
  have hfK := (hf.mono_set hφ).integrableOn_isCompact
    (IsCompact.of_isClosed_subset (isCompact_closedBall 0 r) (isClosed_tsupport _)
      (hφ.trans Metric.ball_subset_closedBall))
  rw [← integrableOn_iff_integrable_of_support_subset (f := fun x ↦ φ x * f x)
    (s := tsupport (φ : E → ℂ))]
  · exact (hfK.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
      (φ.continuous.aestronglyMeasurable.mul hfK.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (φ.norm_le_seminorm ℝ x) (norm_nonneg _))
  · exact fun _ hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])

/-- **Uniqueness of locally-integrable-near-zero frequency representatives**: on a nontrivial
finite-dimensional real inner product space `E`, if `u₁, u₂ : 𝓢'(E, ℂ)` agree on `Ψ(E)` and are
both locally integrable near `0`, then `u₁ = u₂`. -/
theorem eq_of_eqOn_psiSubmodule_of_locallyIntegrableAt_zero [Nontrivial E]
    {u₁ u₂ : 𝓢'(E, ℂ)} (hagree : ∀ ψ ∈ SchwartzMap.psiSubmodule E, u₁ ψ = u₂ ψ)
    (h₁ : IsLocallyIntegrableNearZero u₁) (h₂ : IsLocallyIntegrableNearZero u₂) : u₁ = u₂ := by
  obtain ⟨r₁, hr₁, f₁, hf₁_loc, hf₁_int⟩ := h₁; obtain ⟨r₂, hr₂, f₂, hf₂_loc, hf₂_int⟩ := h₂
  let r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  have hr₁_sub : ball (0 : E) r ⊆ ball 0 r₁ := ball_subset_ball (min_le_left ..)
  have hr₂_sub : ball (0 : E) r ⊆ ball 0 r₂ := ball_subset_ball (min_le_right ..)
  let T : 𝓢'(E, ℂ) := u₁ - u₂; let g : E → ℂ := f₁ - f₂
  have hg_loc : LocallyIntegrableOn g (ball 0 r) volume :=
    (hf₁_loc.mono_set hr₁_sub).sub (hf₂_loc.mono_set hr₂_sub)
  have hT_eq (φ : 𝓢(E, ℂ)) (hφ : tsupport (φ : E → ℂ) ⊆ ball 0 r) :
      T φ = ∫ x : E, φ x * g x := by
    change u₁ φ - u₂ φ = ∫ x : E, φ x * (f₁ x - f₂ x)
    rw [hf₁_int φ (hφ.trans hr₁_sub), hf₂_int φ (hφ.trans hr₂_sub), ← integral_sub
      (integrable_schwartz_mul_of_locallyIntegrableOn hf₁_loc (hφ.trans hr₁_sub))
      (integrable_schwartz_mul_of_locallyIntegrableOn hf₂_loc (hφ.trans hr₂_sub))]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hT_van_compl : Distribution.IsVanishingOn T ({0} : Set E)ᶜ := fun φ hφ ↦ by
    have hmem : φ ∈ SchwartzMap.psiSubmodule E :=
      SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport (subset_compl_iff_disjoint_right.mp hφ)
    change u₁ φ - u₂ φ = 0; rw [hagree φ hmem, sub_self]
  have hdsupp_sub : Distribution.dsupport T ⊆ {0} := fun x hx ↦ by
    by_contra hx0; exact (Distribution.notMem_dsupport_iff x).mpr
      ⟨({0} : Set E)ᶜ, hT_van_compl, isClosed_singleton.isOpen_compl, hx0⟩ hx
  let U : Set E := ball 0 r \ {0}
  have hae_U : ∀ᵐ x ∂volume, x ∈ U → g x = 0 := by
    have hopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
    refine hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg_loc.mono_set sdiff_subset)
      fun h hh_diff hh_cpt hh_supp ↦ ?_
    let φ : 𝓢(E, ℂ) := (hh_cpt.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hh_diff)
    have hφ_supp : tsupport (φ : E → ℂ) ⊆ U :=
      (tsupport_comp_subset Complex.ofReal_zero h).trans hh_supp
    have hTint := hT_eq φ (hφ_supp.trans sdiff_subset)
    rw [hT_van_compl φ (hφ_supp.trans fun _ hx ↦ hx.2)] at hTint
    have hcoe (x : E) : φ x = (h x : ℂ) := rfl
    simp_rw [hcoe] at hTint; simpa [Complex.real_smul] using hTint.symm
  have hae_ball : ∀ᵐ x ∂volume, x ∈ ball 0 r → g x = 0 := by
    have h0 : ({0} : Set E)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
    filter_upwards [hae_U, h0] with x hxU hx0 hxball; exact hxU ⟨hxball, hx0⟩
  have hT_van_ball : Distribution.IsVanishingOn T (ball 0 r) := fun φ hφ ↦ by
    rw [hT_eq φ hφ]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_ball] with x hxg
    by_cases hxball : x ∈ ball 0 r
    · simp [hxg hxball]
    · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxball (hφ hmem)]
  have h0_notMem : (0 : E) ∉ Distribution.dsupport T := (Distribution.notMem_dsupport_iff 0).mpr
    ⟨ball 0 r, hT_van_ball, isOpen_ball, mem_ball_self hr⟩
  have hdsupp_empty : Distribution.dsupport T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    h0_notMem (mem_singleton_iff.mp (hdsupp_sub hx) ▸ hx)
  exact sub_eq_zero.mp (Distribution.TemperedDistribution.dsupport_eq_empty_iff.mp hdsupp_empty)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Sharpness: `delta 0` vanishes on `Ψ(E)`. -/
theorem delta_zero_eqOn_psiSubmodule :
    ∀ ψ ∈ SchwartzMap.psiSubmodule E, delta (0 : E) ψ = 0 := fun ψ hψ ↦ by
  rw [delta_apply]; exact SchwartzMap.apply_zero_of_mem_psiSubmodule hψ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Sharpness: `delta (0 : E)` is nonzero. -/
theorem delta_zero_ne_zero : delta (0 : E) ≠ 0 := fun h0 ↦ by
  have h1 : delta (0 : E) (SchwartzMap.gaussian (b := 1) (by norm_num)) = 1 := by
    simp [SchwartzMap.gaussian_apply]
  rw [h0] at h1; exact zero_ne_one h1

/-- Sharpness: on a nontrivial space `E`, `delta (0 : E)` is not locally integrable near `0`. -/
theorem not_isLocallyIntegrableNearZero_delta_zero [Nontrivial E] :
    ¬ IsLocallyIntegrableNearZero (delta (0 : E)) := fun hloc ↦
  delta_zero_ne_zero (eq_of_eqOn_psiSubmodule_of_locallyIntegrableAt_zero
    (fun ψ hψ ↦ by simp [delta_zero_eqOn_psiSubmodule ψ hψ]) hloc
    ⟨1, one_pos, 0, locallyIntegrableOn_zero, fun _ _ ↦ by simp⟩)

end LocalIntegrabilityUniqueness
end TemperedDistribution

/-! ### Logarithmic multiplier `log(‖·‖²)` on `Ψ(E)` and logarithmic Laplacian on `𝒵'(E)` -/

namespace SchwartzMap

section LogMultiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise multiplication by `log(‖ξ‖²)`, returning `0` at `ξ = 0`. -/
def logNormSqMulFun (ψ : E → ℂ) (ξ : E) : ℂ := ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ) * ψ ξ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `SchwartzMap.logNormSqMulFun`. -/
theorem logNormSqMulFun_def (ψ : E → ℂ) (ξ : E) :
    logNormSqMulFun ψ ξ = ((Real.log (‖ξ‖ ^ 2) : ℝ) : ℂ) * ψ ξ := rfl

omit [FiniteDimensional ℝ E] in
private theorem norm_iteratedFDeriv_le_seminorm_mul_pow_zero {f : 𝓢(E, ℂ)}
    (hf : ∀ m : ℕ, iteratedFDeriv ℝ m f 0 = 0) (j r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ SchwartzMap.seminorm ℂ 0 (j + r) f * ‖x‖ ^ r := by
  induction r generalizing j x with
  | zero => simpa using norm_iteratedFDeriv_le_seminorm ℂ f j x
  | succ r ih =>
    have hmvt := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (C := SchwartzMap.seminorm ℂ 0 (j + (r + 1)) f * ‖x‖ ^ r)
      (fun z _ ↦ (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z)
      (fun z hz ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hzy : ‖z‖ ≤ ‖x‖ := by simpa [dist_zero_right] using mem_closedBall.mp hz
        exact (ih (j + 1) z).trans (by rw [Nat.add_assoc, Nat.add_comm 1 r]; gcongr))
      (mem_closedBall_self (norm_nonneg x)) (mem_closedBall.mpr (by rw [dist_zero_right]))
    rw [hf j, sub_zero, sub_zero, mul_assoc, ← pow_succ] at hmvt; exact hmvt

omit [FiniteDimensional ℝ E] in
private theorem iteratedFDeriv_comp_const_smul_apply_of_contDiffAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (r : ℝ) (n : ℕ) :
    ∀ {x : E}, ContDiffAt ℝ n f (r • x) → ∀ v : Fin n → E,
      iteratedFDeriv ℝ n (fun y ↦ f (r • y)) x v = r ^ n • iteratedFDeriv ℝ n f (r • x) v := by
  induction n with
  | zero => intro x _ v; simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro x hf v
    have hcd := (hf.eventually (by simp)).mono fun z hz ↦ hz.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hev : (fun y : E ↦ iteratedFDeriv ℝ n (fun z ↦ f (r • z)) y) =ᶠ[𝓝 x]
        fun y : E ↦ r ^ n • iteratedFDeriv ℝ n f (r • y) := by
      filter_upwards [(continuous_const_smul r).continuousAt.eventually hcd] with y hy
      exact ContinuousMultilinearMap.ext fun w ↦ ih hy w
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F := r ^ n • ContinuousLinearMap.id ℝ _
    have hfd := (((L.hasFDerivAt.comp (r • x) (hf.differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr (Nat.lt_succ_self n))).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul r)).congr_of_eventuallyEq hev).fderiv
    rw [iteratedFDeriv_succ_apply_left, hfd]
    simp only [L, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      ← iteratedFDeriv_succ_apply_left, map_smul, smul_smul, ← pow_succ']

private def logNormSqReal (x : E) : ℝ := Real.log (‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_logNormSqReal {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (logNormSqReal (E := E)) x :=
  (Real.contDiffAt_log.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    (contDiff_norm_sq ℝ).contDiffAt

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_logNormSqComplex :
    ContDiffOn ℝ ∞ (fun y : E ↦ (logNormSqReal y : ℂ)) ({0} : Set E)ᶜ := fun y hy ↦
  (Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_logNormSqReal hy)).contDiffWithinAt

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem abs_logNormSqReal_le {x : E} (hx : x ≠ 0) :
    |logNormSqReal x| ≤ ‖x‖ ^ 2 + ‖x‖⁻¹ ^ 2 := by
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  by_cases h1 : 1 ≤ ‖x‖
  · rw [logNormSqReal, abs_of_nonneg (Real.log_nonneg (one_le_pow₀ h1))]
    linarith [Real.log_le_sub_one_of_pos hsq_pos, sq_nonneg ‖x‖⁻¹]
  · rw [logNormSqReal, abs_of_neg (Real.log_neg hsq_pos (by nlinarith [norm_nonneg x])),
      ← Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    rw [← inv_pow] at hle ⊢; linarith [sq_nonneg ‖x‖]

private theorem exists_bound_iteratedFDeriv_logNormSqComplex (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : E, x ≠ 0 → ‖iteratedFDeriv ℝ i (fun y : E ↦ (logNormSqReal y : ℂ)) x‖ ≤
      C * (‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2)) := by
  suffices hreal : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ i (logNormSqReal (E := E)) x‖ ≤ C * (‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2)) by
    obtain ⟨C, hC, h⟩ := hreal; refine ⟨C, hC, fun x hx ↦ ?_⟩
    have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    change ‖iteratedFDeriv ℝ i (Complex.ofRealCLM ∘ logNormSqReal) x‖ ≤ _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left (contDiffAt_logNormSqReal hx) (mod_cast le_top)]
    exact ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans (by simpa using h x hx)
  cases i with
  | zero =>
    exact ⟨1, zero_le_one, fun x hx ↦ by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul]; exact abs_logNormSqReal_le hx⟩
  | succ j =>
    have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
    have hcdOn : ContDiffOn ℝ ∞ (logNormSqReal (E := E)) ({0} : Set E)ᶜ :=
      fun u hu ↦ (contDiffAt_logNormSqReal hu).contDiffWithinAt
    have hcontOn : ContinuousOn
        (fun u : E ↦ ‖iteratedFDeriv ℝ (j + 1) (logNormSqReal (E := E)) u‖) ({0} : Set E)ᶜ :=
      ((hcdOn.continuousOn_iteratedFDerivWithin (m := j + 1) (mod_cast le_top)
        hU.uniqueDiffOn).norm).congr fun u hu ↦ by
        dsimp only; rw [iteratedFDerivWithin_of_isOpen (j + 1) hU hu]
    have hsph : Metric.sphere (0 : E) 1 ⊆ ({0} : Set E)ᶜ := fun u hu h0 ↦ by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu; exact zero_ne_one hu
    obtain ⟨M, hM⟩ :=
      ((isCompact_sphere (0 : E) 1).image_of_continuousOn (hcontOn.mono hsph)).bddAbove
    refine ⟨max 0 M, le_max_left _ _, fun x hx ↦ ?_⟩
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
    have hru : ‖x‖ • u = x := smul_inv_smul₀ hr_pos.ne' x
    have hev : (fun y : E ↦ logNormSqReal (‖x‖ • y)) =ᶠ[𝓝 u]
        fun y : E ↦ Real.log (‖x‖ ^ 2) + logNormSqReal y := by
      filter_upwards [Metric.ball_mem_nhds u (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, mem_ball, dist_zero_left, hu_norm] at hy; linarith
      simp only [logNormSqReal, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow]
      exact Real.log_mul (sq_pos_of_pos hr_pos).ne' (sq_pos_of_pos (norm_pos_iff.mpr hy_ne)).ne'
    have hifd_eq : iteratedFDeriv ℝ (j + 1) (fun y : E ↦ logNormSqReal (‖x‖ • y)) u =
        iteratedFDeriv ℝ (j + 1) (logNormSqReal (E := E)) u := by
      rw [(hev.iteratedFDeriv ℝ (j + 1)).eq_of_nhds]
      change iteratedFDeriv ℝ (j + 1) ((fun _ : E ↦ Real.log (‖x‖ ^ 2)) + logNormSqReal) u = _
      rw [iteratedFDeriv_add_apply (contDiffAt_const (c := Real.log (‖x‖ ^ 2)))
          ((contDiffAt_logNormSqReal hu_ne).of_le (mod_cast le_top)),
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp
    have hnorm_le : ‖iteratedFDeriv ℝ (j + 1) (logNormSqReal (E := E)) x‖ ≤
        max 0 M * ‖x‖⁻¹ ^ (j + 1) := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      have hcomp := iteratedFDeriv_comp_const_smul_apply_of_contDiffAt (f := logNormSqReal (E := E))
        ‖x‖ (j + 1) ((contDiffAt_logNormSqReal (hru ▸ hx)).of_le (mod_cast le_top)) v
      rw [hru, hifd_eq] at hcomp
      have hscale := congrArg (fun z ↦ ‖x‖⁻¹ ^ (j + 1) • z) hcomp
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, one_smul] at hscale
      rw [← hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hMu : ‖iteratedFDeriv ℝ (j + 1) (logNormSqReal (E := E)) u‖ ≤ max 0 M :=
        (hM ⟨u, by simpa [mem_sphere_zero_iff_norm] using hu_norm, rfl⟩).trans (le_max_right 0 M)
      calc ‖x‖⁻¹ ^ (j + 1) * ‖iteratedFDeriv ℝ (j + 1) (logNormSqReal (E := E)) u v‖
          ≤ ‖x‖⁻¹ ^ (j + 1) * (max 0 M * ∏ k, ‖v k‖) :=
            mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hMu (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
              (by positivity)
        _ = max 0 M * ‖x‖⁻¹ ^ (j + 1) * ∏ k, ‖v k‖ := by ring
    have hpow_le : ‖x‖⁻¹ ^ (j + 1) ≤ ‖x‖ ^ 2 + ‖x‖⁻¹ ^ (j + 1 + 2) := by
      by_cases hx1 : 1 ≤ ‖x‖
      · linarith [pow_le_one₀ (n := j + 1) (by positivity : 0 ≤ ‖x‖⁻¹) (inv_le_one_of_one_le₀ hx1),
          one_le_pow₀ (n := 2) hx1, pow_nonneg (inv_nonneg.mpr hr_pos.le) (j + 1 + 2)]
      · linarith [pow_le_pow_right₀ ((one_le_inv₀ hr_pos).mpr (lt_of_not_ge hx1).le)
          (Nat.le_add_right (j + 1) 2), sq_nonneg ‖x‖]
    exact hnorm_le.trans (mul_le_mul_of_nonneg_left hpow_le (le_max_left 0 M))

omit [FiniteDimensional ℝ E] in
private theorem norm_iteratedFDeriv_logNormSqMulFun_small {Clog : ℕ → ℝ}
    (hClog_nonneg : ∀ i, 0 ≤ Clog i) (hClog : ∀ i (x : E), x ≠ 0 →
      ‖iteratedFDeriv ℝ i (fun y : E ↦ (logNormSqReal y : ℂ)) x‖ ≤
        Clog i * (‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2)))
    (n : ℕ) {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ psiSubmodule E) {x : E} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n (logNormSqMulFun ψ) x‖ ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Clog i * 2) *
        SchwartzMap.seminorm ℂ 0 (n + 4) ψ * ‖x‖ ^ 2 := by
  have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
  have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n)
    (contDiffOn_logNormSqComplex (E := E)) (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hx
    (mod_cast le_top)
  change ‖iteratedFDerivWithin ℝ n (logNormSqMulFun ψ) ({0} : Set E)ᶜ x‖ ≤ _ at hle
  rw [iteratedFDerivWithin_of_isOpen n hU hx] at hle
  refine hle.trans ?_; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (n - i) hU hx]
  have hψ_i := (norm_iteratedFDeriv_le_seminorm_mul_pow_zero (mem_psiSubmodule_iff.mp hψ)
    (n - i) (i + 4) x).trans_eq (by rw [show n - i + (i + 4) = n + 4 by omega])
  have hcancel : ‖x‖⁻¹ ^ (i + 2) * ‖x‖ ^ (i + 4) = ‖x‖ ^ 2 := by
    rw [show i + 4 = (i + 2) + 2 by omega]; nth_rw 2 [pow_add]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
  have hpow_alg : (‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2)) * ‖x‖ ^ (i + 4) ≤ 2 * ‖x‖ ^ 2 := by
    nlinarith [pow_le_pow_of_le_one (norm_nonneg x) hx1 (by omega : 2 ≤ i + 6),
      show (‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2)) * ‖x‖ ^ (i + 4) =
        ‖x‖ ^ (i + 6) + ‖x‖⁻¹ ^ (i + 2) * ‖x‖ ^ (i + 4) by ring]
  have h1 : (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ (logNormSqReal y : ℂ)) x‖ *
      ‖iteratedFDeriv ℝ (n - i) ψ x‖ ≤
      (n.choose i : ℝ) * (Clog i * (‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2))) *
        (SchwartzMap.seminorm ℂ 0 (n + 4) ψ * ‖x‖ ^ (i + 4)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hClog i x hx) (Nat.cast_nonneg _)) hψ_i
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hClog_nonneg i) (by positivity)))
  exact (h1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hpow_alg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hClog_nonneg i)) (apply_nonneg _ _))).trans_eq
    (by ring))

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_zero_of_isBigO_sq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} (hf0 : f 0 = 0) (C : ℝ)
    (hbig : ∀ x : E, ‖x‖ ≤ 1 → ‖f x‖ ≤ C * ‖x‖ ^ 2) : HasFDerivAt f (0 : E →L[ℝ] G) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  have hC0 : 0 < max 0 C + 1 := by positivity
  filter_upwards [ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hc hC0))] with y hy
  have hy_lt := mem_ball_zero_iff.mp hy
  rw [hf0, sub_zero, zero_apply, sub_zero, sub_zero]
  calc ‖f y‖ ≤ C * ‖y‖ ^ 2 := hbig y (hy_lt.le.trans (min_le_left ..))
    _ ≤ (max 0 C + 1) * (‖y‖ * ‖y‖) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 C]) (by positivity)
    _ ≤ (max 0 C + 1) * (c / (max 0 C + 1) * ‖y‖) := by
        gcongr; exact hy_lt.le.trans (min_le_right ..)
    _ = c * ‖y‖ := by field_simp [hC0.ne']

omit [FiniteDimensional ℝ E] in
private theorem logNormSqMulFun_smooth_and_flat {Clog : ℕ → ℝ} (hClog_nonneg : ∀ i, 0 ≤ Clog i)
    (hClog : ∀ i (x : E), x ≠ 0 → ‖iteratedFDeriv ℝ i (fun y : E ↦ (logNormSqReal y : ℂ)) x‖ ≤
      Clog i * (‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2)))
    {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ psiSubmodule E) (n : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ n (logNormSqMulFun ψ)) ∧
      iteratedFDeriv ℝ n (logNormSqMulFun ψ) 0 = 0 := by
  classical
  have hdiff_ne (m : ℕ) {x : E} (hx : x ≠ 0) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ m (logNormSqMulFun ψ)) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_logNormSqReal hx)).mul
      (ψ.smooth ⊤).contDiffAt).differentiableAt_iteratedFDeriv (mod_cast ENat.natCast_lt_top m)
  have hhas_zero (m : ℕ) (hm0 : iteratedFDeriv ℝ m (logNormSqMulFun ψ) 0 = 0) :
      HasFDerivAt (iteratedFDeriv ℝ m (logNormSqMulFun ψ)) 0 0 :=
    differentiableAt_zero_of_isBigO_sq hm0
      ((∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Clog i * 2) *
        SchwartzMap.seminorm ℂ 0 (m + 4) ψ) fun y hy1 ↦
      if hy0 : y = 0 then by subst hy0; simp [hm0]
      else norm_iteratedFDeriv_logNormSqMulFun_small hClog_nonneg hClog m hψ hy0 hy1
  induction n with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 (logNormSqMulFun ψ) 0 = 0 := by
      ext v; simp [iteratedFDeriv_zero_apply, logNormSqMulFun, apply_zero_of_mem_psiSubmodule hψ]
    exact ⟨fun x ↦ if hx : x = 0 then hx ▸ (hhas_zero 0 h0).differentiableAt else hdiff_ne 0 hx, h0⟩
  | succ n ih =>
    have h0 : iteratedFDeriv ℝ (n + 1) (logNormSqMulFun ψ) 0 = 0 := by
      ext v; rw [iteratedFDeriv_succ_apply_left, (hhas_zero n ih.2).fderiv]; simp
    exact ⟨fun x ↦ if hx : x = 0 then hx ▸ (hhas_zero (n + 1) h0).differentiableAt
      else hdiff_ne (n + 1) hx, h0⟩

/-- Uniform Schwartz seminorm bound for `logNormSqMulFun` on `Ψ(E)`. -/
theorem logNormSqMulFun_uniform_bound (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : 𝓢(E, ℂ), ψ ∈ psiSubmodule E → ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (logNormSqMulFun ψ) x‖ ≤
        C * (Finset.Iic (k + 2, n + 4)).sup (schwartzSeminormFamily ℂ E ℂ) ψ := by
  choose Clog hClog_nonneg hClog using exists_bound_iteratedFDeriv_logNormSqComplex (E := E)
  let C_small : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Clog i * 2
  let C_large : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Clog i * 2 * 2 ^ (k + 2)
  have hCs : 0 ≤ C_small := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hClog_nonneg i)) zero_le_two
  have hCl : 0 ≤ C_large := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hClog_nonneg i)) zero_le_two)
      (by positivity)
  refine ⟨C_small + C_large, add_nonneg hCs hCl, fun ψ hψ x ↦ ?_⟩
  let S := (Finset.Iic (k + 2, n + 4)).sup (schwartzSeminormFamily ℂ E ℂ) ψ
  have hS : 0 ≤ S := apply_nonneg _ _
  by_cases hx1 : ‖x‖ ≤ 1
  · by_cases hx0 : x = 0
    · subst hx0; rw [(logNormSqMulFun_smooth_and_flat hClog_nonneg hClog hψ n).2]
      simp only [norm_zero, mul_zero]; exact mul_nonneg (add_nonneg hCs hCl) hS
    · have hloc := norm_iteratedFDeriv_logNormSqMulFun_small hClog_nonneg hClog n hψ hx0 hx1
      have hsem : SchwartzMap.seminorm ℂ 0 (n + 4) ψ ≤ S := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp : (0, n + 4) ∈ _)) ψ
      exact ((mul_le_mul (pow_le_one₀ (norm_nonneg _) hx1)
        (hloc.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx1)
          (mul_nonneg hCs (apply_nonneg _ _)))) (norm_nonneg _) zero_le_one).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left hsem hCs).trans
        (mul_le_mul_of_nonneg_right (by linarith) hS))
  · have hxgt : 1 < ‖x‖ := lt_of_not_ge hx1
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hU : IsOpen ({0} : Set E)ᶜ := isClosed_singleton.isOpen_compl
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := n)
      (contDiffOn_logNormSqComplex (E := E)) (ψ.smooth ⊤).contDiffOn hU.uniqueDiffOn hx0
      (mod_cast le_top)
    change ‖iteratedFDerivWithin ℝ n (logNormSqMulFun ψ) ({0} : Set E)ᶜ x‖ ≤ _ at hle
    rw [iteratedFDerivWithin_of_isOpen n hU hx0] at hle
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (logNormSqMulFun ψ) x‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ (logNormSqReal y : ℂ)) x‖ *
              (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) ψ x‖) := by
          refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedFDerivWithin_of_isOpen i hU hx0,
            iteratedFDerivWithin_of_isOpen (n - i) hU hx0]; ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Clog i * 2 * (2 ^ (k + 2) * S) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlarge : ‖x‖ ^ 2 + ‖x‖⁻¹ ^ (i + 2) ≤ 2 * (1 + ‖x‖) ^ 2 := by
            have : ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by gcongr; linarith
            linarith [pow_le_one₀ (n := i + 2) (by positivity : 0 ≤ ‖x‖⁻¹)
              (inv_le_one_of_one_le₀ hxgt.le),
              one_le_pow₀ (n := 2) (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖)]
          have hi := (hClog i x hx0).trans (mul_le_mul_of_nonneg_left hlarge (hClog_nonneg i))
          have h1x : (1 + ‖x‖) ^ 2 * ‖x‖ ^ k ≤ (1 + ‖x‖) ^ (k + 2) := by
            rw [add_comm k 2, pow_add]; gcongr; linarith
          have hsup := (mul_le_mul_of_nonneg_right h1x (norm_nonneg _)).trans
            (one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + 2, n + 4))
              le_rfl (by omega : n - i ≤ n + 4) ψ x)
          exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
            (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hsup
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hClog_nonneg i)) zero_le_two))
      _ = C_large * S := by
          simp only [C_large, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (C_small + C_large) * S := mul_le_mul_of_nonneg_right (by linarith) hS

/-- For every `ψ ∈ Ψ(E)`, `logNormSqMulFun ψ` is smooth, rapidly decreasing, and in `Ψ(E)`. -/
theorem logNormSqMulFun_mem_psiSubmodule {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ psiSubmodule E) :
    ∃ φ ∈ psiSubmodule E, (φ : E → ℂ) = logNormSqMulFun ψ := by
  choose Clog hClog_nonneg hClog using exists_bound_iteratedFDeriv_logNormSqComplex (E := E)
  refine ⟨⟨logNormSqMulFun ψ, contDiff_of_differentiable_iteratedFDeriv fun m _ ↦
      (logNormSqMulFun_smooth_and_flat hClog_nonneg hClog hψ m).1, fun k n ↦ by
      obtain ⟨C, _, hC⟩ := logNormSqMulFun_uniform_bound (E := E) k n
      exact ⟨C * (Finset.Iic (k + 2, n + 4)).sup (schwartzSeminormFamily ℂ E ℂ) ψ, hC ψ hψ⟩⟩,
    mem_psiSubmodule_iff.mpr fun n ↦ (logNormSqMulFun_smooth_and_flat hClog_nonneg hClog hψ n).2,
    rfl⟩

variable (E) in
/-- Multiplication by `log(‖·‖²)` as a continuous `ℂ`-linear operator `Ψ(E) →L[ℂ] Ψ(E)`. -/
def logNormSqMulCLM : psiSubmodule E →L[ℂ] psiSubmodule E := by
  have hspec (ψ : psiSubmodule E) :
      ((logNormSqMulFun_mem_psiSubmodule ψ.property).choose : E → ℂ) = logNormSqMulFun ψ.val :=
    (logNormSqMulFun_mem_psiSubmodule ψ.property).choose_spec.2
  let L : psiSubmodule E →ₗ[ℂ] 𝓢(E, ℂ) :=
    { toFun ψ := (logNormSqMulFun_mem_psiSubmodule ψ.property).choose
      map_add' ψ₁ ψ₂ := by
        ext x; change ((logNormSqMulFun_mem_psiSubmodule (ψ₁ + ψ₂).property).choose : E → ℂ) x =
          ((logNormSqMulFun_mem_psiSubmodule ψ₁.property).choose : E → ℂ) x +
            ((logNormSqMulFun_mem_psiSubmodule ψ₂.property).choose : E → ℂ) x
        rw [hspec (ψ₁ + ψ₂), hspec ψ₁, hspec ψ₂]; simp [logNormSqMulFun, mul_add]
      map_smul' c ψ := by
        ext x; change ((logNormSqMulFun_mem_psiSubmodule (c • ψ).property).choose : E → ℂ) x =
          c * ((logNormSqMulFun_mem_psiSubmodule ψ.property).choose : E → ℂ) x
        rw [hspec (c • ψ), hspec ψ]; simp [logNormSqMulFun, mul_left_comm] }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ E ℂ)
        (f := (psiSubmodule E).subtype) .subtypeVal)
      (schwartz_withSeminorms ℂ E ℂ) L fun ⟨k, n⟩ ↦ ?_
    obtain ⟨C, hC0, hC⟩ := logNormSqMulFun_uniform_bound (E := E) k n
    refine ⟨Finset.Iic (k + 2, n + 4), (⟨C, hC0⟩ : ℝ≥0), fun ψ ↦ ?_⟩
    simp only [Seminorm.comp_apply, schwartzSeminormFamily_apply, ← SeminormFamily.finset_sup_comp]
    refine seminorm_le_bound ℂ k n (L ψ) (mul_nonneg hC0 (apply_nonneg _ _)) fun x ↦ ?_
    change ‖x‖ ^ k *
      ‖iteratedFDeriv ℝ n ((logNormSqMulFun_mem_psiSubmodule ψ.property).choose : E → ℂ) x‖ ≤ _
    rw [hspec ψ]; exact hC (ψ : 𝓢(E, ℂ)) ψ.property x
  exact { toFun ψ := ⟨L ψ, (logNormSqMulFun_mem_psiSubmodule ψ.property).choose_spec.1⟩
          map_add' ψ₁ ψ₂ := Subtype.ext (L.map_add ψ₁ ψ₂)
          map_smul' c ψ := Subtype.ext (L.map_smul c ψ)
          cont := hcont.subtype_mk _ }

@[simp, grind =]
theorem logNormSqMulCLM_apply_coe (ψ : psiSubmodule E) (ξ : E) :
    ((logNormSqMulCLM E ψ : psiSubmodule E) : 𝓢(E, ℂ)) ξ =
      logNormSqMulFun (ψ : 𝓢(E, ℂ)) ξ := by
  change (logNormSqMulFun_mem_psiSubmodule ψ.property).choose ξ = logNormSqMulFun (ψ : 𝓢(E, ℂ)) ξ
  rw [(logNormSqMulFun_mem_psiSubmodule ψ.property).choose_spec.2]

section LogLaplacianTest
variable [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The logarithmic Laplacian `log(-Δ) : 𝒵(E) →L[ℂ] 𝒵(E)` via Fourier conjugation. -/
def logLaplacianLizorkinCLM : lizorkinSubmodule E →L[ℂ] lizorkinSubmodule E :=
  (lizorkinFourierPhysCLE E).symm.toContinuousLinearMap ∘L
    logNormSqMulCLM E ∘L (lizorkinFourierPhysCLE E).toContinuousLinearMap

@[simp, grind =]
theorem logLaplacianLizorkinCLM_apply_coe (φ : lizorkinSubmodule E) :
    (logLaplacianLizorkinCLM E φ : 𝓢(E, ℂ)) =
      fourierPhysInvCLM E ℂ
        ((logNormSqMulCLM E (lizorkinFourierPhysCLE E φ) : psiSubmodule E) : 𝓢(E, ℂ)) := rfl

/-- Exact intertwining `log(-Δ) (𝓕_phys ψ) = 𝓕_phys (log(‖·‖²) ψ)`. -/
theorem logLaplacianLizorkinCLM_psiToLizorkinPhysCLE (ψ : psiSubmodule E) :
    logLaplacianLizorkinCLM E (psiToLizorkinPhysCLE E ψ) =
      psiToLizorkinPhysCLE E (logNormSqMulCLM E ψ) := by
  apply Subtype.ext; rw [logLaplacianLizorkinCLM_apply_coe, psiToLizorkinPhysCLE_apply_coe]
  apply (fourierPhysCLE E ℂ).injective
  simp only [fourierPhysCLE_apply, fourierPhysCLM_fourierPhysInvCLM]; ext ξ
  rw [logNormSqMulCLM_apply_coe, lizorkinFourierPhysCLE_apply_coe, psiToLizorkinPhysCLE_apply_coe,
    logNormSqMulFun_def, fourierPhysCLM_fourierPhysCLM_apply,
    fourierPhysCLM_fourierPhysCLM_apply, logNormSqMulCLM_apply_coe, logNormSqMulFun_def,
    norm_neg, Complex.real_smul, Complex.real_smul]
  ring

end LogLaplacianTest
end LogMultiplier
end SchwartzMap

namespace TemperedDistribution
section LogLaplacianDist

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Multiplication by `log(‖·‖²)` on `Ψ'(E, ℂ)` defined by duality against `logNormSqMulCLM`. -/
def logNormSqMulPsi : PsiDistribution E ℂ →ₗ[ℂ] PsiDistribution E ℂ where
  toFun v := v.comp (SchwartzMap.logNormSqMulCLM E)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem logNormSqMulPsi_apply (v : PsiDistribution E ℂ) (ψ : SchwartzMap.psiSubmodule E) :
    logNormSqMulPsi E v ψ = v (SchwartzMap.logNormSqMulCLM E ψ) := rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- The logarithmic Laplacian `log(-Δ)` on Lizorkin distributions `𝒵'(E, ℂ)`. -/
def logLaplacianLizorkin : LizorkinDistribution E ℂ →ₗ[ℂ] LizorkinDistribution E ℂ where
  toFun u := u.comp (SchwartzMap.logLaplacianLizorkinCLM E)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem logLaplacianLizorkin_apply (u : LizorkinDistribution E ℂ)
    (φ : SchwartzMap.lizorkinSubmodule E) :
    logLaplacianLizorkin E u φ = u (SchwartzMap.logLaplacianLizorkinCLM E φ) := rfl

variable {E}

/-- **Fourier intertwining for `log(-Δ)` on Lizorkin distributions**:
`fourierPhysLizorkinEquiv (log(-Δ) u) = log(‖·‖²) (fourierPhysLizorkinEquiv u)`. -/
theorem fourierPhysLizorkinEquiv_logLaplacianLizorkin (u : LizorkinDistribution E ℂ) :
    fourierPhysLizorkinEquiv (logLaplacianLizorkin E u) =
      logNormSqMulPsi E (fourierPhysLizorkinEquiv u) := by
  ext ψ; simp [SchwartzMap.logLaplacianLizorkinCLM_psiToLizorkinPhysCLE]

/-- Spectral equivalence
`log(-Δ) u = v ↔ log(‖·‖²) (fourierPhysLizorkinEquiv u) = fourierPhysLizorkinEquiv v`. -/
theorem logLaplacianLizorkin_eq_iff (u v : LizorkinDistribution E ℂ) :
    logLaplacianLizorkin E u = v ↔
      logNormSqMulPsi E (fourierPhysLizorkinEquiv u) = fourierPhysLizorkinEquiv v := by
  rw [← fourierPhysLizorkinEquiv_logLaplacianLizorkin]
  exact fourierPhysLizorkinEquiv.injective.eq_iff.symm

/-- Logarithmic harmonicity in `𝒵'(E, ℂ)` for `u : 𝓢'(E, ℂ)`. -/
theorem logLaplacianLizorkin_toLizorkin_eq_zero_iff (u : 𝓢'(E, ℂ)) :
    logLaplacianLizorkin E (toLizorkin u) = 0 ↔
      ∀ ψ : SchwartzMap.psiSubmodule E,
        fourierPhysCLM E ℂ u ((SchwartzMap.logNormSqMulCLM E ψ : SchwartzMap.psiSubmodule E) :
          𝓢(E, ℂ)) = 0 := by
  rw [logLaplacianLizorkin_eq_iff, map_zero, fourierPhysLizorkinEquiv_toLizorkin]
  simp [ContinuousLinearMap.ext_iff]

/-- **Fundamental solution characterization of `log(-Δ) u = δ₀` in `𝒵'(E, ℂ)`**:
`log(-Δ) (toLizorkin u) = toLizorkin (delta 0) ↔
  ∀ ψ : Ψ(E), fourierPhysCLM E ℂ u (logNormSqMulCLM E ψ) = ∫ ψ`. -/
theorem logLaplacianLizorkin_toLizorkin_eq_delta_zero_iff (u : 𝓢'(E, ℂ)) :
    logLaplacianLizorkin E (toLizorkin u) = toLizorkin (delta (0 : E)) ↔
      ∀ ψ : SchwartzMap.psiSubmodule E,
        fourierPhysCLM E ℂ u ((SchwartzMap.logNormSqMulCLM E ψ : SchwartzMap.psiSubmodule E) :
          𝓢(E, ℂ)) = ∫ ξ : E, (ψ : 𝓢(E, ℂ)) ξ := by
  rw [logLaplacianLizorkin_eq_iff, fourierPhysLizorkinEquiv_toLizorkin,
    fourierPhysLizorkinEquiv_toLizorkin, fourierPhysCLM_delta_zero]
  simp [ContinuousLinearMap.ext_iff]

end LogLaplacianDist
end TemperedDistribution

/-! ### Non-vacuity and sharpness witnesses -/

namespace SchwartzMap
section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive witness: on a nontrivial space `E`, there exists a nonzero smooth compactly supported
function in `Ψ(E)` supported in `{1 < ‖ξ‖ < 2}`. -/
theorem exists_mem_psiSubmodule_tsupport_annulus_ne_zero [Nontrivial E] :
    ∃ ψ : 𝓢(E, ℂ), ψ ∈ psiSubmodule E ∧
      tsupport (ψ : E → ℂ) ⊆ {ξ : E | 1 < ‖ξ‖ ∧ ‖ξ‖ < 2} ∧ ψ ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let c : E := (3 / 2 : ℝ) • e
  have hc : ‖c‖ = 3 / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one]
  let b : ContDiffBump c := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ψ : 𝓢(E, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hsupp : tsupport (ψ : E → ℂ) ⊆ {ξ : E | 1 < ‖ξ‖ ∧ ‖ξ‖ < 2} := fun ξ hξ ↦ by
    have hmem : ξ ∈ closedBall c (1 / 4) := b.tsupport_eq ▸ closure_minimal
      ((Function.support_comp_subset Complex.ofReal_zero b).trans subset_closure)
      (isClosed_tsupport _) hξ
    have hdist : ‖ξ - c‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hmem
    have hlow : ‖c‖ - ‖ξ - c‖ ≤ ‖ξ‖ := by
      have htri := norm_le_norm_add_norm_sub' c ξ; rw [norm_sub_rev] at htri; linarith
    have hhigh : ‖ξ‖ ≤ ‖c‖ + ‖ξ - c‖ := by
      rw [add_comm]; simpa [sub_add_cancel] using norm_add_le (ξ - c) c
    exact ⟨by linarith, by linarith⟩
  refine ⟨ψ, mem_flatSubmodule_of_disjoint_tsupport (Set.disjoint_singleton_right.mpr fun h0 ↦ by
    have hlt := (hsupp h0).1; rw [norm_zero] at hlt; linarith), hsupp, fun h0 ↦ ?_⟩
  have h1 : ψ c = 1 := by
    change ((b c : ℝ) : ℂ) = 1; simp [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
  rw [h0] at h1; exact zero_ne_one h1

/-- Positive witness: on a nontrivial space `E`, `𝒵(E)` is nontrivial. -/
theorem exists_mem_lizorkinSubmodule_ne_zero [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ φ : 𝓢(E, ℂ), φ ∈ lizorkinSubmodule E ∧ φ ≠ 0 := by
  obtain ⟨ψ, hψ, -, hψ0⟩ := exists_mem_psiSubmodule_tsupport_annulus_ne_zero (E := E)
  refine ⟨fourierPhysCLM E ℂ ψ, mem_psiSubmodule_iff_fourierPhysCLM_mem_lizorkinSubmodule.mp hψ, ?_⟩
  intro h0; apply hψ0; simpa using congrArg (fourierPhysInvCLM E ℂ) h0

omit [FiniteDimensional ℝ E] in
/-- Negative witness: the standard Gaussian `exp(-‖x‖²)` does not belong to `Ψ(E)`. -/
theorem gaussian_notMem_psiSubmodule :
    gaussian (V := E) (b := 1) (by norm_num) ∉ psiSubmodule E := fun hmem ↦ by
  have h0 := apply_zero_of_mem_psiSubmodule hmem; simp at h0

/-- Negative witness: the standard Gaussian `exp(-‖x‖²)` does not belong to `𝒵(E)`. -/
theorem gaussian_notMem_lizorkinSubmodule [MeasurableSpace E] [BorelSpace E] :
    gaussian (V := E) (b := 1) (by norm_num) ∉ lizorkinSubmodule E := fun hmem ↦ by
  have h0 := apply_zero_of_mem_psiSubmodule
    (mem_lizorkinSubmodule_iff_fourier_mem_psiSubmodule.mp hmem)
  have hinv := fourierInv_gaussian (V := E) (b := 1) (by norm_num) 0
  rw [fourierInv_apply_eq_fourier_neg, neg_zero] at hinv
  have hval : 𝓕 (gaussian (V := E) (b := 1) (by norm_num)) 0 =
      (Real.pi : ℂ) ^ (Module.finrank ℝ E / 2 : ℂ) := by simpa using hinv
  exact (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (hval ▸ h0)

omit [FiniteDimensional ℝ E] in
/-- Sharpness witness: outside `Ψ(E)`, multiplication by `log(‖·‖²)` blows up at `0`. -/
theorem tendsto_norm_logNormSqMulFun_gaussian {e : E} (he : ‖e‖ = 1) :
    Tendsto
      (fun t : ℝ ↦ ‖logNormSqMulFun (gaussian (V := E) (b := 1) (by norm_num)) (t • e)‖)
      (𝓝[>] 0) atTop := by
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖logNormSqMulFun (gaussian (V := E) (b := 1) (by norm_num)) (t • e)‖ =
        (-Real.log (t ^ 2)) * Real.exp (-t ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hnorm : ‖t • e‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, he, mul_one]
    simp only [logNormSqMulFun, gaussian_apply, hnorm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (Real.log_neg (sq_pos_of_pos ht0) (by nlinarith))]
    rw [show (-1 : ℂ) * (t : ℂ) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
      Complex.ofReal_re]
  rw [tendsto_congr' heq]
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((continuous_pow 2).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
      eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ sq_pos_of_pos ht⟩
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact (tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hsq)).atTop_mul_pos
    zero_lt_one hexp

end Witnesses
end SchwartzMap

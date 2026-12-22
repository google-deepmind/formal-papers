module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unnormalized Angular-Frequency Fourier Analysis and Multiplicative Haar Invariance

Universe-polymorphic unnormalized angular-frequency Fourier transforms on finite-dimensional real
inner product spaces `E` valued in complex Banach and Hilbert spaces `H`
(`MeasureTheory.unnormalizedFourier`, `SchwartzMap.unnormalizedFourierCLE`,
`MeasureTheory.unnormalizedFourierLp`, and `MeasureTheory.unnormalizedFourierInvLp`), built on
`PaperLib`'s unitary `MeasureTheory.bochnerFourier` and `Lp.bochnerPlancherelEquiv`,
together with Euclidean bridge lemmas on `MeasureTheory.angularFourierEuclidean` (`HyperplaneSlice`)
and multiplicative Haar measure invariance on `(ℝ \ {0})ⁿ`.

## Main declarations

* `MeasureTheory.unnormalizedFourier`, `MeasureTheory.unnormalizedFourier_def`,
  `MeasureTheory.unnormalizedFourier_eq_fourier`,
  `MeasureTheory.unnormalizedFourier_eq_smul_bochnerFourier`,
  `MeasureTheory.unnormalizedFourier_add`, `MeasureTheory.unnormalizedFourier_smul`,
  `MeasureTheory.unnormalizedFourier_congr_ae`, `MeasureTheory.unnormalizedFourier_comp_sub`:
  unnormalized angular-frequency Fourier transform on `E → H` and its algebraic and translation
  symmetries.
* `SchwartzMap.unnormalizedFourierCLE`, `SchwartzMap.coeFn_unnormalizedFourierCLE`,
  `SchwartzMap.unnormalizedFourierCLE_apply`, `SchwartzMap.unnormalizedFourierCLE_symm_apply`,
  `SchwartzMap.tsupport_unnormalizedFourierCLE_eq`, `MeasureTheory.unnormalizedFourier_inversion`:
  Schwartz-space isomorphism, pointwise inversion, and support dilation.
* `MeasureTheory.unnormalizedFourierLp`, `MeasureTheory.unnormalizedFourierInvLp`,
  `MeasureTheory.coeFn_unnormalizedFourierLp`,
  `MeasureTheory.unnormalizedFourierLp_unnormalizedFourierInvLp`,
  `MeasureTheory.unnormalizedFourierInvLp_unnormalizedFourierLp`,
  `MeasureTheory.coeFn_unnormalizedFourierLp_toLp`,
  `MeasureTheory.unnormalizedFourierLp_schwartz_eq`,
  `MeasureTheory.integral_norm_sq_unnormalizedFourierLp`,
  `MeasureTheory.integral_inner_unnormalizedFourierLp`,
  `MeasureTheory.integral_norm_sq_unnormalizedFourierInvLp`,
  `MeasureTheory.integral_norm_sq_unnormalizedFourier`,
  `MeasureTheory.integral_inner_unnormalizedFourier`,
  `MeasureTheory.unnormalizedFourier_testFunction_mul_eq_integral`:
  `L²(E; H)` extensions, Plancherel identities, and frequency-side convolution against test cutoffs.
* `MeasureTheory.angularFourierEuclidean_eq_unnormalizedFourier`,
  `MeasureTheory.angularFourierEuclidean_add`, `MeasureTheory.angularFourierEuclidean_smul`,
  `MeasureTheory.angularFourierEuclidean_congr_ae`,
  `MeasureTheory.angularFourierEuclidean_comp_sub`,
  `MeasureTheory.angularFourierEuclidean_comp_coordMul`,
  `MeasureTheory.angularFourierEuclidean_schwartz_eq`,
  `MeasureTheory.angularFourierEuclidean_testFunction_mul_eq_integral`,
  `MeasureTheory.integral_norm_sq_angularFourierEuclidean`,
  `MeasureTheory.integral_inner_angularFourierEuclidean`:
  Euclidean bridge lemmas on `MeasureTheory.angularFourierEuclidean`.
* `MeasureTheory.lintegral_coordDiv_eq`, `MeasureTheory.integral_coordDiv_eq`:
  multiplicative Haar invariance under coordinate inversion on `(ℝ \ {0})ⁿ`.

## References

* Akira Lee, Shinya Moritoh, *Pandey-Upadhyay's wavelet transform and microlocal Sobolev
  singularities of functions*, arXiv:2502.14832 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped Distributions ENNReal FourierTransform InnerProductSpace Pointwise Real
  RealInnerProductSpace SchwartzMap

namespace MeasureTheory

section Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Unnormalized angular-frequency Fourier transform on `E → H`:
`unnormalizedFourier f τ = ∫ x, exp (-i ⟪x, τ⟫) • f x`. -/
@[expose] def unnormalizedFourier (f : E → H) (τ : E) : H :=
  ∫ x : E, Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • f x

/-- Definitional equation for `MeasureTheory.unnormalizedFourier`. -/
theorem unnormalizedFourier_def (f : E → H) (τ : E) :
    unnormalizedFourier f τ =
      ∫ x : E, Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • f x := rfl

/-- Comparison between `MeasureTheory.unnormalizedFourier` and Mathlib's `𝓕`:
`unnormalizedFourier f τ = 𝓕 f ((2 * π)⁻¹ • τ)`. -/
theorem unnormalizedFourier_eq_fourier (f : E → H) (τ : E) :
    unnormalizedFourier f τ = 𝓕 f ((2 * Real.pi)⁻¹ • τ) := by
  rw [unnormalizedFourier_def, Real.fourier_eq']
  congr 1 with x
  rw [inner_smul_right]
  congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp

/-- Comparison between `MeasureTheory.unnormalizedFourier` and `MeasureTheory.bochnerFourier`:
`unnormalizedFourier f τ = ((2 * π) ^ (finrank ℝ E / 2) : ℝ) • bochnerFourier f τ`. -/
theorem unnormalizedFourier_eq_smul_bochnerFourier (f : E → H) (τ : E) :
    unnormalizedFourier f τ =
      ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • bochnerFourier f τ := by
  rw [bochnerFourier_def, smul_smul, ← Real.rpow_add Real.two_pi_pos]
  have hexp : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_smul, unnormalizedFourier_def]
  simp_rw [neg_mul]

/-- Additivity of `MeasureTheory.unnormalizedFourier` on integrable functions. -/
theorem unnormalizedFourier_add {f g : E → H} (hf : Integrable f) (hg : Integrable g) (τ : E) :
    unnormalizedFourier (f + g) τ = unnormalizedFourier f τ + unnormalizedFourier g τ := by
  simp only [unnormalizedFourier_eq_fourier]
  exact congrFun
    (VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf hg) _

/-- Complex linearity of `MeasureTheory.unnormalizedFourier` under scalar multiplication. -/
theorem unnormalizedFourier_smul (c : ℂ) (f : E → H) (τ : E) :
    unnormalizedFourier (c • f) τ = c • unnormalizedFourier f τ := by
  rw [unnormalizedFourier_def, unnormalizedFourier_def, ← integral_smul]
  congr 1 with x
  dsimp only [Pi.smul_apply]
  rw [smul_comm]

/-- Almost-everywhere invariance of `MeasureTheory.unnormalizedFourier`. -/
theorem unnormalizedFourier_congr_ae {f g : E → H} (h : f =ᵐ[volume] g) (τ : E) :
    unnormalizedFourier f τ = unnormalizedFourier g τ := by
  simp only [unnormalizedFourier_eq_fourier]
  exact Real.fourier_congr_ae h _

/-- Translation in physical space modulates `MeasureTheory.unnormalizedFourier` by
`exp (-i ⟪x₀, τ⟫)`. -/
theorem unnormalizedFourier_comp_sub (f : E → H) (x₀ τ : E) :
    unnormalizedFourier (fun x ↦ f (x - x₀)) τ =
      Complex.exp (-((⟪x₀, τ⟫_ℝ : ℂ) * Complex.I)) • unnormalizedFourier f τ := by
  rw [unnormalizedFourier_def, unnormalizedFourier_def, ← integral_smul]
  have hsub : (∫ x : E, Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • f (x - x₀)) =
      ∫ x : E, Complex.exp (-((⟪x + x₀, τ⟫_ℝ : ℂ) * Complex.I)) • f x := by
    simpa [sub_add_cancel] using
      integral_sub_right_eq_self (μ := volume)
        (fun x : E ↦ Complex.exp (-((⟪x + x₀, τ⟫_ℝ : ℂ) * Complex.I)) • f x) x₀
  rw [hsub]
  congr 1 with x
  rw [inner_add_left, Complex.ofReal_add]
  have hexp : Complex.exp (-(((⟪x, τ⟫_ℝ : ℂ) + (⟪x₀, τ⟫_ℝ : ℂ)) * Complex.I)) =
      Complex.exp (-((⟪x₀, τ⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp, mul_smul]

end Pointwise

end MeasureTheory

namespace SchwartzMap

private def compCLEOfContinuousLinearEquiv {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    (g : D ≃L[ℝ] E) : 𝓢(E, F) ≃L[𝕜] 𝓢(D, F) :=
  { (compCLMOfContinuousLinearEquiv 𝕜 g).toLinearMap with
    invFun := compCLMOfContinuousLinearEquiv 𝕜 g.symm
    left_inv := fun f ↦ by ext x; simp
    right_inv := fun f ↦ by ext x; simp
    continuous_toFun := (compCLMOfContinuousLinearEquiv 𝕜 g).continuous
    continuous_invFun := (compCLMOfContinuousLinearEquiv 𝕜 g.symm).continuous }

private def invTwoPiCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃L[ℝ] E :=
  let L : E →L[ℝ] E := (2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ E
  { L.toLinearMap with
    invFun := fun x ↦ (2 * Real.pi) • x
    left_inv := fun x ↦ smul_inv_smul₀ Real.two_pi_pos.ne' x
    right_inv := fun x ↦ inv_smul_smul₀ Real.two_pi_pos.ne' x
    continuous_toFun := L.continuous
    continuous_invFun := continuous_const_smul _ }

/-- The unnormalized angular-frequency Fourier transform as a continuous linear equivalence on
Schwartz space `𝓢(E, H)`. -/
def unnormalizedFourierCLE (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] :
    𝓢(E, H) ≃L[ℂ] 𝓢(E, H) :=
  (FourierTransform.fourierCLE ℂ 𝓢(E, H)).trans (compCLEOfContinuousLinearEquiv ℂ (invTwoPiCLE E))

/-- Coercion to functions of `SchwartzMap.unnormalizedFourierCLE` is
`MeasureTheory.unnormalizedFourier`. -/
@[simp]
theorem coeFn_unnormalizedFourierCLE {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (f : 𝓢(E, H)) :
    (unnormalizedFourierCLE E H f : E → H) = MeasureTheory.unnormalizedFourier f := by
  ext τ
  rw [MeasureTheory.unnormalizedFourier_eq_fourier, ← SchwartzMap.fourier_coe]
  rfl

/-- Pointwise evaluation of `SchwartzMap.unnormalizedFourierCLE`. -/
theorem unnormalizedFourierCLE_apply {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (f : 𝓢(E, H)) (τ : E) :
    (unnormalizedFourierCLE E H f) τ = MeasureTheory.unnormalizedFourier f τ := by
  rw [← coeFn_unnormalizedFourierCLE]

/-- Inverse formula for `SchwartzMap.unnormalizedFourierCLE`:
`(unnormalizedFourierCLE E H).symm g x =
  (2 * π) ^ (-finrank ℝ E) • ∫ τ, exp (i ⟪x, τ⟫) • g τ`. -/
theorem unnormalizedFourierCLE_symm_apply {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (g : 𝓢(E, H)) (x : E) :
    ((unnormalizedFourierCLE E H).symm g) x =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℤ)) •
        ∫ τ : E, Complex.exp ((⟪x, τ⟫_ℝ : ℂ) * Complex.I) • g τ := by
  have h1 : ((unnormalizedFourierCLE E H).symm g) x =
      (𝓕⁻ ((compCLEOfContinuousLinearEquiv ℂ (invTwoPiCLE E)).symm g : 𝓢(E, H))) x := by
    rfl
  rw [h1, fourierInv_coe, Real.fourierInv_eq']
  have h2 : (fun v : E ↦
      Complex.exp (↑(2 * Real.pi * ⟪v, x⟫_ℝ) * Complex.I) •
        ((compCLEOfContinuousLinearEquiv ℂ (invTwoPiCLE E)).symm g) v) =
      fun v ↦ Complex.exp ((⟪x, (2 * Real.pi) • v⟫_ℝ : ℂ) * Complex.I) •
        g ((2 * Real.pi) • v) := by
    ext v
    have hinner : 2 * Real.pi * ⟪v, x⟫_ℝ = ⟪x, (2 * Real.pi) • v⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm v x]
    rw [hinner]
    rfl
  rw [h2, Measure.integral_comp_smul volume
    (fun τ : E ↦ Complex.exp ((⟪x, τ⟫_ℝ : ℂ) * Complex.I) • g τ) (2 * Real.pi),
    abs_inv, abs_of_pos (pow_pos Real.two_pi_pos (Module.finrank ℝ E)),
    ← zpow_natCast, ← zpow_neg]

/-- Topological support dilation under `SchwartzMap.unnormalizedFourierCLE`. -/
theorem tsupport_unnormalizedFourierCLE_eq {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (f : 𝓢(E, H)) :
    tsupport (unnormalizedFourierCLE E H f : E → H) =
      (2 * Real.pi) • tsupport ((𝓕 f : 𝓢(E, H)) : E → H) := by
  have hsupp : Function.support (unnormalizedFourierCLE E H f : E → H) =
      (2 * Real.pi) • Function.support ((𝓕 f : 𝓢(E, H)) : E → H) := by
    ext τ
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ Real.two_pi_pos.ne', Function.mem_support,
      Function.mem_support, coeFn_unnormalizedFourierCLE,
      MeasureTheory.unnormalizedFourier_eq_fourier, ← SchwartzMap.fourier_coe]
  rw [tsupport, hsupp, closure_smul₀ (2 * Real.pi)]
  rfl

end SchwartzMap

namespace MeasureTheory

section Inversion

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- **Unnormalized angular-frequency Fourier inversion** on Schwartz space:
`(2 * π) ^ (-finrank ℝ E) • ∫ τ, exp (i ⟪x, τ⟫) • unnormalizedFourier f τ = f x`. -/
theorem unnormalizedFourier_inversion (f : 𝓢(E, H)) (x : E) :
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℤ)) •
      ∫ τ : E, Complex.exp ((⟪x, τ⟫_ℝ : ℂ) * Complex.I) • unnormalizedFourier f τ = f x := by
  have h := SchwartzMap.unnormalizedFourierCLE_symm_apply
    (SchwartzMap.unnormalizedFourierCLE E H f) x
  simpa using h.symm

end Inversion

section LpOperators

/-- The unnormalized angular-frequency Fourier transform as a continuous linear operator on
`L²(E; H)`. -/
def unnormalizedFourierLp (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume :=
  (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    (Lp.bochnerPlancherelEquiv E H).toLinearIsometry.toContinuousLinearMap

/-- The inverse unnormalized angular-frequency Fourier transform as a continuous linear operator on
`L²(E; H)`. -/
def unnormalizedFourierInvLp (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    (Lp.bochnerPlancherelEquiv E H).symm.toLinearIsometry.toContinuousLinearMap

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Almost-everywhere representative of `MeasureTheory.unnormalizedFourierLp` via
`MeasureTheory.Lp.bochnerPlancherelEquiv`. -/
theorem coeFn_unnormalizedFourierLp (f : Lp (α := E) H 2 volume) :
    (⇑(unnormalizedFourierLp E H f) : E → H) =ᵐ[volume]
      fun τ ↦ ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (Lp.bochnerPlancherelEquiv E H f) τ := by
  have hdef : unnormalizedFourierLp E H f =
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
        (Lp.bochnerPlancherelEquiv E H f) := rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)
    (Lp.bochnerPlancherelEquiv E H f)] with τ hτ
  rw [hτ, Pi.smul_apply]
  exact algebraMap_smul ℂ ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) _

/-- Right inverse identity for `MeasureTheory.unnormalizedFourierLp` and
`MeasureTheory.unnormalizedFourierInvLp`. -/
@[simp]
theorem unnormalizedFourierLp_unnormalizedFourierInvLp (g : Lp (α := E) H 2 volume) :
    unnormalizedFourierLp E H (unnormalizedFourierInvLp E H g) = g := by
  have h1 : unnormalizedFourierLp E H (unnormalizedFourierInvLp E H g) =
      ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)) •
        (Lp.bochnerPlancherelEquiv E H ((Lp.bochnerPlancherelEquiv E H).symm g)) := by
    change (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
      (Lp.bochnerPlancherelEquiv E H
        ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
          (Lp.bochnerPlancherelEquiv E H).symm g)) = _
    rw [map_smul, smul_smul]
  rw [h1, (Lp.bochnerPlancherelEquiv E H).apply_symm_apply]
  have hmul : (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    have hexp : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos, hexp, Real.rpow_zero,
      Complex.ofReal_one]
  rw [hmul, one_smul]

/-- Left inverse identity for `MeasureTheory.unnormalizedFourierLp` and
`MeasureTheory.unnormalizedFourierInvLp`. -/
@[simp]
theorem unnormalizedFourierInvLp_unnormalizedFourierLp (f : Lp (α := E) H 2 volume) :
    unnormalizedFourierInvLp E H (unnormalizedFourierLp E H f) = f := by
  have h1 : unnormalizedFourierInvLp E H (unnormalizedFourierLp E H f) =
      ((((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)) •
        ((Lp.bochnerPlancherelEquiv E H).symm (Lp.bochnerPlancherelEquiv E H f)) := by
    change (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
      ((Lp.bochnerPlancherelEquiv E H).symm
        ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
          Lp.bochnerPlancherelEquiv E H f)) = _
    rw [map_smul, smul_smul]
  rw [h1, (Lp.bochnerPlancherelEquiv E H).symm_apply_apply]
  have hmul : (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    have hexp : -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos, hexp, Real.rpow_zero,
      Complex.ofReal_one]
  rw [hmul, one_smul]

/-- On `L¹(E; H) ∩ L²(E; H)`, `MeasureTheory.unnormalizedFourierLp` agrees almost everywhere with
`MeasureTheory.unnormalizedFourier`. -/
theorem coeFn_unnormalizedFourierLp_toLp {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (⇑(unnormalizedFourierLp E H (hf₂.toLp f)) : E → H) =ᵐ[volume] unnormalizedFourier f := by
  filter_upwards [coeFn_unnormalizedFourierLp (hf₂.toLp f),
    hf.coeFn_bochnerPlancherelEquiv_toLp hf₂] with τ h1 h2
  rw [h1, h2, ← unnormalizedFourier_eq_smul_bochnerFourier]

/-- On Schwartz functions, `MeasureTheory.unnormalizedFourierLp` agrees with
`SchwartzMap.unnormalizedFourierCLE`. -/
theorem unnormalizedFourierLp_schwartz_eq (f : 𝓢(E, H)) :
    unnormalizedFourierLp E H (f.toLp 2) = (SchwartzMap.unnormalizedFourierCLE E H f).toLp 2 := by
  have hf₂ : MemLp (f : E → H) 2 := f.memLp 2 two_ne_zero volume
  have htoLp : f.toLp 2 = hf₂.toLp (f : E → H) :=
    Lp.ext ((f.coeFn_toLp two_ne_zero volume).trans hf₂.coeFn_toLp.symm)
  apply Lp.ext
  filter_upwards [htoLp ▸ coeFn_unnormalizedFourierLp_toLp f.integrable hf₂,
    (SchwartzMap.unnormalizedFourierCLE E H f).coeFn_toLp two_ne_zero volume] with τ h1 h2
  rw [h1, h2, SchwartzMap.coeFn_unnormalizedFourierCLE]

/-- **Plancherel `L²` norm identity** for `MeasureTheory.unnormalizedFourierLp`:
`∫ τ, ‖unnormalizedFourierLp E H f τ‖ ^ 2 = (2 * π) ^ finrank ℝ E * ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_unnormalizedFourierLp (f : Lp (α := E) H 2 volume) :
    ∫ τ : E, ‖unnormalizedFourierLp E H f τ‖ ^ 2 =
      (2 * Real.pi) ^ Module.finrank ℝ E * ∫ x : E, ‖f x‖ ^ 2 := by
  have h1 : (∫ τ : E, ‖unnormalizedFourierLp E H f τ‖ ^ 2) =
      (2 * Real.pi) ^ Module.finrank ℝ E * ∫ τ : E, ‖(Lp.bochnerPlancherelEquiv E H f) τ‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unnormalizedFourierLp f] with τ hτ
    rw [hτ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) 2,
      ← Real.rpow_mul Real.two_pi_pos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have hnorm_sq_eq : ∀ g : Lp (α := E) H 2 volume, ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := fun g ↦ by
    have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (g x)
  have h2 : ∫ τ : E, ‖(Lp.bochnerPlancherelEquiv E H f) τ‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    rw [← hnorm_sq_eq, ← hnorm_sq_eq, Lp.norm_bochnerPlancherelEquiv]
  rw [h1, h2]

/-- **Plancherel inner-product identity** for `MeasureTheory.unnormalizedFourierLp`:
`∫ τ, ⟪unnormalizedFourierLp E H g τ, unnormalizedFourierLp E H f τ⟫_ℂ =
  (2 * π) ^ finrank ℝ E * ∫ x, ⟪g x, f x⟫_ℂ`. -/
theorem integral_inner_unnormalizedFourierLp (g f : Lp (α := E) H 2 volume) :
    ∫ τ : E, ⟪unnormalizedFourierLp E H g τ, unnormalizedFourierLp E H f τ⟫_ℂ =
      (2 * Real.pi) ^ Module.finrank ℝ E * ∫ x : E, ⟪g x, f x⟫_ℂ := by
  have hnorm_inner := Lp.inner_bochnerPlancherelEquiv g f
  rw [L2.inner_def, L2.inner_def] at hnorm_inner
  have hsmul_real : ∀ (r : ℝ) (v : H), r • v = (r : ℂ) • v := fun r v ↦
    (algebraMap_smul ℂ r v).symm
  have hl : (∫ τ : E, ⟪unnormalizedFourierLp E H g τ, unnormalizedFourierLp E H f τ⟫_ℂ) =
      (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) *
        ∫ τ : E, ⟪(Lp.bochnerPlancherelEquiv E H g) τ, (Lp.bochnerPlancherelEquiv E H f) τ⟫_ℂ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unnormalizedFourierLp g, coeFn_unnormalizedFourierLp f] with τ hg hf
    rw [hg, hf, hsmul_real, hsmul_real, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc]
    congr 1
    have hexp : (Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 =
        (Module.finrank ℝ E : ℝ) := by ring
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos, hexp, Real.rpow_natCast]
  rw [hl, hnorm_inner]
  push_cast
  rfl

/-- **Plancherel `L²` norm identity** for `MeasureTheory.unnormalizedFourierInvLp`:
`∫ x, ‖unnormalizedFourierInvLp E H g x‖ ^ 2 =
  (2 * π)⁻¹ ^ finrank ℝ E * ∫ τ, ‖g τ‖ ^ 2`. -/
theorem integral_norm_sq_unnormalizedFourierInvLp (g : Lp (α := E) H 2 volume) :
    ∫ x : E, ‖unnormalizedFourierInvLp E H g x‖ ^ 2 =
      (2 * Real.pi)⁻¹ ^ Module.finrank ℝ E * ∫ τ : E, ‖g τ‖ ^ 2 := by
  have h := integral_norm_sq_unnormalizedFourierLp (unnormalizedFourierInvLp E H g)
  rw [unnormalizedFourierLp_unnormalizedFourierInvLp] at h
  have hpi : (2 * Real.pi) ^ Module.finrank ℝ E ≠ 0 :=
    pow_ne_zero _ Real.two_pi_pos.ne'
  rw [inv_pow, inv_mul_eq_div, eq_div_iff hpi, mul_comm]
  exact h.symm

/-- **Plancherel `L²` norm identity** for `MeasureTheory.unnormalizedFourier` on `L¹ ∩ L²`. -/
theorem integral_norm_sq_unnormalizedFourier {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ τ : E, ‖unnormalizedFourier f τ‖ ^ 2 =
      (2 * Real.pi) ^ Module.finrank ℝ E * ∫ x : E, ‖f x‖ ^ 2 := by
  have hlhs : (∫ τ : E, ‖unnormalizedFourier f τ‖ ^ 2) =
      ∫ τ : E, ‖unnormalizedFourierLp E H (hf₂.toLp f) τ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unnormalizedFourierLp_toLp hf hf₂] with τ hτ
    rw [hτ]
  have hrhs : (∫ x : E, ‖f x‖ ^ 2) = ∫ x : E, ‖(hf₂.toLp f) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [hx]
  rw [hlhs, hrhs, integral_norm_sq_unnormalizedFourierLp]

/-- **Plancherel inner-product identity** for `MeasureTheory.unnormalizedFourier` on `L¹ ∩ L²`. -/
theorem integral_inner_unnormalizedFourier {g f : E → H}
    (hg : Integrable g) (hg₂ : MemLp g 2) (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ τ : E, ⟪unnormalizedFourier g τ, unnormalizedFourier f τ⟫_ℂ =
      (2 * Real.pi) ^ Module.finrank ℝ E * ∫ x : E, ⟪g x, f x⟫_ℂ := by
  have hlhs : (∫ τ : E, ⟪unnormalizedFourier g τ, unnormalizedFourier f τ⟫_ℂ) =
      ∫ τ : E, ⟪unnormalizedFourierLp E H (hg₂.toLp g) τ,
        unnormalizedFourierLp E H (hf₂.toLp f) τ⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unnormalizedFourierLp_toLp hg hg₂,
      coeFn_unnormalizedFourierLp_toLp hf hf₂] with τ hτg hτf
    rw [hτg, hτf]
  have hrhs : (∫ x : E, ⟪g x, f x⟫_ℂ) = ∫ x : E, ⟪(hg₂.toLp g) x, (hf₂.toLp f) x⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hg₂.coeFn_toLp, hf₂.coeFn_toLp] with x hxg hxf
    rw [hxg, hxf]
  rw [hlhs, hrhs, integral_inner_unnormalizedFourierLp]

/-- Frequency-side convolution formula for multiplying an `L²(E; H)` function by a real test
function:
`unnormalizedFourier (fun x ↦ (φ x : ℂ) • f x) τ =
  ((2 * π)⁻¹ ^ finrank ℝ E : ℝ) •
    ∫ η, unnormalizedFourier (fun x ↦ (φ x : ℂ)) (τ - η) • unnormalizedFourierLp E H f η`. -/
theorem unnormalizedFourier_testFunction_mul_eq_integral
    (φ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp (α := E) H 2 volume) (τ : E) :
    unnormalizedFourier (fun x : E ↦ (φ x : ℂ) • f x) τ =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) •
        ∫ η : E, unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) •
          unnormalizedFourierLp E H f η := by
  let hℂ : E → ℂ := fun x ↦ Complex.exp ((⟪x, τ⟫_ℝ : ℂ) * Complex.I) * (φ x : ℂ)
  have hcontℂ : Continuous hℂ := by fun_prop
  have hsuppℂ : HasCompactSupport hℂ :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  have h_eq_conj : ∀ η : E, (starRingEnd ℂ) (unnormalizedFourier hℂ η) =
      unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) := by
    intro η
    rw [unnormalizedFourier_def, unnormalizedFourier_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [hℂ]
    rw [smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, inner_sub_right,
      Complex.ofReal_sub]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    ring
  have h_left_int : Integrable (fun x : E ↦
      Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • ((φ x : ℂ) • f x)) := by
    have haesm : AEStronglyMeasurable
        (fun x : E ↦ Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • ((φ x : ℂ) • f x)) := by
      have hc_mul : Continuous fun x : E ↦
          Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) * (φ x : ℂ) := by fun_prop
      refine (hc_mul.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)).congr
        (.of_forall fun x ↦ ?_)
      change (Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) * (φ x : ℂ)) • f x =
        Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • ((φ x : ℂ) • f x)
      rw [smul_smul]
    have hφ_int2 : Integrable (fun x : E ↦ ‖(φ x : ℂ)‖ ^ 2) :=
      ((Complex.continuous_ofReal.comp φ.contDiff.continuous).memLp_of_hasCompactSupport
        (φ.hasCompactSupport.comp_left Complex.ofReal_zero) (p := 2)).integrable_norm_pow
        two_ne_zero
    have hf_int2 : Integrable (fun x : E ↦ ‖f x‖ ^ 2) :=
      (Lp.memLp f).integrable_norm_pow two_ne_zero
    refine ((hφ_int2.add hf_int2).div_const 2).mono' haesm (.of_forall fun x ↦ ?_)
    rw [norm_smul, norm_smul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      one_mul]
    have h2 := two_mul_le_add_sq ‖(φ x : ℂ)‖ ‖f x‖
    dsimp only [Pi.add_apply]
    linarith
  have h_right_int : Integrable (fun η : E ↦
      unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) • unnormalizedFourierLp E H f η) := by
    let φS : 𝓢(E, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
    let Φ : 𝓢(E, ℂ) := SchwartzMap.unnormalizedFourierCLE E ℂ φS
    have hΦ_eq : ∀ ζ : E, unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) ζ = Φ ζ := fun ζ ↦ by
      rw [SchwartzMap.unnormalizedFourierCLE_apply]
      rfl
    have haesm : AEStronglyMeasurable (fun η : E ↦
        unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) • unnormalizedFourierLp E H f η) := by
      have hc : Continuous (fun η : E ↦ unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η)) := by
        simp_rw [hΦ_eq]
        exact Φ.continuous.comp (continuous_const.sub continuous_id)
      exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (unnormalizedFourierLp E H f))
    have hΦ_int2 : Integrable (fun η : E ↦ ‖Φ (τ - η)‖ ^ 2) :=
      ((Measure.measurePreserving_sub_left volume τ).integrable_comp_emb
        (Homeomorph.subLeft τ).measurableEmbedding (g := fun η : E ↦ ‖Φ η‖ ^ 2)).2
        ((Φ.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero)
    have hF_int2 : Integrable (fun η : E ↦ ‖unnormalizedFourierLp E H f η‖ ^ 2) :=
      (Lp.memLp (unnormalizedFourierLp E H f)).integrable_norm_pow two_ne_zero
    refine ((hΦ_int2.add hF_int2).div_const 2).mono' haesm (.of_forall fun η ↦ ?_)
    rw [norm_smul, hΦ_eq]
    have h2 := two_mul_le_add_sq ‖Φ (τ - η)‖ ‖unnormalizedFourierLp E H f η‖
    dsimp only [Pi.add_apply]
    linarith
  apply ext_inner_left ℂ
  intro w
  let h_w : E → H := fun x ↦ hℂ x • w
  have hcont_w : Continuous h_w := hcontℂ.smul continuous_const
  have hsupp_w : HasCompactSupport h_w :=
    hsuppℂ.comp_left (g := fun c : ℂ ↦ c • w) (zero_smul ℂ w)
  have hint_w : Integrable h_w := hcont_w.integrable_of_hasCompactSupport hsupp_w
  have hmem_w : MemLp h_w 2 := hcont_w.memLp_of_hasCompactSupport hsupp_w
  have hpl := integral_inner_unnormalizedFourierLp (hmem_w.toLp h_w) f
  have h_uF_hw : ∀ η : E, unnormalizedFourier h_w η = unnormalizedFourier hℂ η • w := fun η ↦ by
    rw [unnormalizedFourier_def, unnormalizedFourier_def]
    have hfun : (fun x : E ↦ Complex.exp (-((⟪x, η⟫_ℝ : ℂ) * Complex.I)) • h_w x) =
        fun x ↦ (Complex.exp (-((⟪x, η⟫_ℝ : ℂ) * Complex.I)) * hℂ x) • w := by
      ext x
      dsimp only [h_w]
      rw [smul_smul]
    rw [hfun, integral_smul_const]
    rfl
  have hlhs_inner : (∫ η : E, ⟪unnormalizedFourierLp E H (hmem_w.toLp h_w) η,
      unnormalizedFourierLp E H f η⟫_ℂ) =
      ⟪w, ∫ η : E, unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) •
        unnormalizedFourierLp E H f η⟫_ℂ := by
    have hcongr : (∫ η : E, ⟪unnormalizedFourierLp E H (hmem_w.toLp h_w) η,
        unnormalizedFourierLp E H f η⟫_ℂ) =
        ∫ η : E, ⟪w, unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) •
          unnormalizedFourierLp E H f η⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unnormalizedFourierLp_toLp hint_w hmem_w] with η hη
      rw [hη, h_uF_hw η, inner_smul_left, h_eq_conj η, inner_smul_right]
    have hcomm : (∫ η : E, ⟪w, unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) •
          unnormalizedFourierLp E H f η⟫_ℂ) =
        ⟪w, ∫ η : E, unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) •
          unnormalizedFourierLp E H f η⟫_ℂ :=
      (innerSL ℂ w).integral_comp_comm h_right_int
    rw [hcongr, hcomm]
  have hrhs_inner : (∫ x : E, ⟪(hmem_w.toLp h_w : E → H) x, f x⟫_ℂ) =
      ⟪w, unnormalizedFourier (fun x : E ↦ (φ x : ℂ) • f x) τ⟫_ℂ := by
    have hcongr : (∫ x : E, ⟪(hmem_w.toLp h_w : E → H) x, f x⟫_ℂ) =
        ∫ x : E, ⟪w, Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • ((φ x : ℂ) • f x)⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_w.coeFn_toLp] with x hx
      rw [hx]
      dsimp only [h_w, hℂ]
      rw [inner_smul_left, inner_smul_right, inner_smul_right, map_mul,
        ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, mul_comm (φ x : ℂ), mul_assoc]
      ring
    have hcomm : (∫ x : E, ⟪w, Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) •
          ((φ x : ℂ) • f x)⟫_ℂ) =
        ⟪w, ∫ x : E,
          Complex.exp (-((⟪x, τ⟫_ℝ : ℂ) * Complex.I)) • ((φ x : ℂ) • f x)⟫_ℂ :=
      (innerSL ℂ w).integral_comp_comm h_left_int
    rw [hcongr, hcomm, unnormalizedFourier_def]
  rw [hlhs_inner, hrhs_inner] at hpl
  have hsmul_real : ∀ (r : ℝ) (v : H), r • v = (r : ℂ) • v := fun r v ↦
    (algebraMap_smul ℂ r v).symm
  rw [hsmul_real, inner_smul_right]
  have hpi : ((2 * (Real.pi : ℂ)) ^ Module.finrank ℝ E) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  calc ⟪w, unnormalizedFourier (fun x : E ↦ (φ x : ℂ) • f x) τ⟫_ℂ
      = (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) *
          ((2 * (Real.pi : ℂ)) ^ Module.finrank ℝ E *
            ⟪w, unnormalizedFourier (fun x : E ↦ (φ x : ℂ) • f x) τ⟫_ℂ) := by
          push_cast
          rw [← mul_assoc, inv_pow, inv_mul_cancel₀ hpi, one_mul]
    _ = (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) *
          ⟪w, ∫ η : E, unnormalizedFourier (fun x : E ↦ (φ x : ℂ)) (τ - η) •
            unnormalizedFourierLp E H f η⟫_ℂ := by
          rw [← hpl]

end LpOperators

section EuclideanBridge

variable {n : ℕ}

/-- Bridge between `MeasureTheory.angularFourierEuclidean` (`HyperplaneSlice`) and
`MeasureTheory.unnormalizedFourier` on `EuclideanSpace ℝ (Fin n)`. -/
theorem angularFourierEuclidean_eq_unnormalizedFourier (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (τ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean f τ = unnormalizedFourier f τ := by
  rw [angularFourierEuclidean_apply, unnormalizedFourier_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  ring

/-- Additivity of `MeasureTheory.angularFourierEuclidean` on integrable functions. -/
theorem angularFourierEuclidean_add {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (hg : Integrable g) (τ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean (f + g) τ =
      angularFourierEuclidean f τ + angularFourierEuclidean g τ := by
  simp only [angularFourierEuclidean_eq_unnormalizedFourier]
  exact unnormalizedFourier_add hf hg τ

/-- Complex linearity of `MeasureTheory.angularFourierEuclidean` under scalar multiplication. -/
theorem angularFourierEuclidean_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (τ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean (c • f) τ = c * angularFourierEuclidean f τ := by
  simp only [angularFourierEuclidean_eq_unnormalizedFourier]
  exact unnormalizedFourier_smul c f τ

/-- Almost-everywhere invariance of `MeasureTheory.angularFourierEuclidean`. -/
theorem angularFourierEuclidean_congr_ae {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : f =ᵐ[volume] g) (τ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean f τ = angularFourierEuclidean g τ := by
  simp only [angularFourierEuclidean_eq_unnormalizedFourier]
  exact unnormalizedFourier_congr_ae h τ

/-- Translation modulation symmetry of `MeasureTheory.angularFourierEuclidean`. -/
theorem angularFourierEuclidean_comp_sub (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x₀ τ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean (fun x ↦ f (x - x₀)) τ =
      Complex.exp (-((⟪x₀, τ⟫_ℝ : ℂ) * Complex.I)) * angularFourierEuclidean f τ := by
  simp only [angularFourierEuclidean_eq_unnormalizedFourier]
  exact unnormalizedFourier_comp_sub f x₀ τ

private def coordScaleCLM {n : ℕ} (d : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ d i • PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i)

@[simp]
private theorem coordScaleCLM_apply {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordScaleCLM d x i = d i * x i := rfl

private theorem det_coordScaleCLM {n : ℕ} (d : Fin n → ℝ) :
    (coordScaleCLM d).det = ∏ i, d i := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      (coordScaleCLM d : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, coordScaleCLM_apply,
      EuclideanSpace.basisFun_apply]
    split_ifs with hij
    · subst hij; simp
    · simp [Ne.symm hij]
  rw [hmat, Matrix.det_diagonal]

private def coordMulCLE {n : ℕ} (ξ : Fin n → ℝ) (hξ : ∀ i, ξ i ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toFun := coordScaleCLM ξ
      invFun := coordScaleCLM (fun i ↦ (ξ i)⁻¹)
      map_add' := (coordScaleCLM ξ).map_add
      map_smul' := (coordScaleCLM ξ).map_smul
      left_inv := fun x ↦ by ext i; simp [inv_mul_cancel_left₀ (hξ i)]
      right_inv := fun x ↦ by ext i; simp [mul_inv_cancel_left₀ (hξ i)] }
  continuous_toFun := (coordScaleCLM ξ).continuous
  continuous_invFun := (coordScaleCLM (fun i ↦ (ξ i)⁻¹)).continuous

/-- Coordinatewise dilation symmetry of `MeasureTheory.angularFourierEuclidean`. -/
theorem angularFourierEuclidean_comp_coordMul (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : Fin n → ℝ) (hξ : ∀ i, ξ i ≠ 0) (τ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean
        (fun x ↦ ((|∏ i, ξ i| : ℝ) : ℂ) * f (WithLp.toLp 2 (fun i ↦ ξ i * x i))) τ =
      angularFourierEuclidean f (WithLp.toLp 2 (fun i ↦ (ξ i)⁻¹ * τ i)) := by
  let A := coordMulCLE ξ hξ
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∏ i, ξ i := by
    change (coordScaleCLM ξ).det = ∏ i, ξ i
    exact det_coordScaleCLM ξ
  have hadj : ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) ((2 * Real.pi)⁻¹ • τ) =
      (2 * Real.pi)⁻¹ • WithLp.toLp 2 (fun i ↦ (ξ i)⁻¹ * τ i) := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((2 * Real.pi)⁻¹ * τ i) * ((ξ i)⁻¹ * x i) =
      ((2 * Real.pi)⁻¹ * ((ξ i)⁻¹ * τ i)) * x i
    ring
  have hne : (|∏ i, ξ i| : ℝ) ≠ 0 := abs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hξ i)
  have hsmul : (fun x ↦ ((|∏ i, ξ i| : ℝ) : ℂ) * f (WithLp.toLp 2 (fun i ↦ ξ i * x i))) =
      ((|∏ i, ξ i| : ℝ) : ℂ) • (f ∘ A) := rfl
  rw [hsmul, angularFourierEuclidean_smul, angularFourierEuclidean_eq_fourier, A.fourier_comp,
    hdet, hadj, ← angularFourierEuclidean_eq_fourier]
  simp only [Complex.real_smul, ← mul_assoc]
  norm_cast
  simp [hne]

/-- On Schwartz functions `f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`,
`SchwartzMap.unnormalizedFourierCLE` agrees with `MeasureTheory.angularFourierEuclidean`. -/
theorem angularFourierEuclidean_schwartz_eq (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin n)) ℂ f :
      EuclideanSpace ℝ (Fin n) → ℂ) = angularFourierEuclidean f := by
  ext τ
  rw [SchwartzMap.coeFn_unnormalizedFourierCLE, angularFourierEuclidean_eq_unnormalizedFourier]

/-- Frequency-side convolution formula for `MeasureTheory.angularFourierEuclidean` against a real
test cutoff on `EuclideanSpace ℝ (Fin n)`. -/
theorem angularFourierEuclidean_testFunction_mul_eq_integral
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (τ : EuclideanSpace ℝ (Fin n)) :
    angularFourierEuclidean (fun x ↦ (φ x : ℂ) * f x) τ =
      (2 * Real.pi)⁻¹ ^ n *
        ∫ η, angularFourierEuclidean (fun x ↦ (φ x : ℂ)) (τ - η) *
          unnormalizedFourierLp (EuclideanSpace ℝ (Fin n)) ℂ f η := by
  rw [angularFourierEuclidean_eq_unnormalizedFourier]
  have h := unnormalizedFourier_testFunction_mul_eq_integral φ f τ
  simp only [finrank_euclideanSpace_fin, Complex.real_smul, smul_eq_mul,
    angularFourierEuclidean_eq_unnormalizedFourier] at h ⊢
  rw [h]
  push_cast
  rfl

/-- **Plancherel `L²` norm identity** for `MeasureTheory.angularFourierEuclidean` on `L¹ ∩ L²`. -/
theorem integral_norm_sq_angularFourierEuclidean {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ τ, ‖angularFourierEuclidean f τ‖ ^ 2 = (2 * Real.pi) ^ n * ∫ x, ‖f x‖ ^ 2 := by
  simp_rw [angularFourierEuclidean_eq_unnormalizedFourier]
  simpa only [finrank_euclideanSpace_fin] using integral_norm_sq_unnormalizedFourier hf hf₂

/-- **Plancherel inner-product identity** for `MeasureTheory.angularFourierEuclidean` on
`L¹ ∩ L²`. -/
theorem integral_inner_angularFourierEuclidean {g f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : Integrable g) (hg₂ : MemLp g 2) (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ τ, star (angularFourierEuclidean g τ) * angularFourierEuclidean f τ =
      (2 * Real.pi) ^ n * ∫ x, star (g x) * f x := by
  simp_rw [angularFourierEuclidean_eq_unnormalizedFourier]
  have h := integral_inner_unnormalizedFourier hg hg₂ hf hf₂
  simpa only [finrank_euclideanSpace_fin, RCLike.inner_apply', RCLike.star_def] using h

end EuclideanBridge

section MultiplicativeHaar

/-! ### Multiplicative Haar Invariance on `(ℝ \ {0})ⁿ` -/

private def coordDivMap {n : ℕ} (τ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun ξ ↦ WithLp.toLp 2 (fun i ↦ (ξ i)⁻¹ * τ i)

private theorem coordDivMap_invol {n : ℕ} (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i, τ i ≠ 0)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) :
    coordDivMap τ (coordDivMap τ ξ) = ξ := by
  ext i
  simp only [coordDivMap, PiLp.toLp_apply]
  field_simp [hξ i, hτ i]

private theorem hasFDerivAt_coordDivMap {n : ℕ} (τ : EuclideanSpace ℝ (Fin n))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ∀ i, ξ i ≠ 0) :
    HasFDerivAt (coordDivMap τ)
      (coordScaleCLM (fun i ↦ -(ξ i ^ 2)⁻¹ * τ i)) ξ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hcomp : coordDivMap τ =
      e.symm.toContinuousLinearMap ∘ (fun x : EuclideanSpace ℝ (Fin n) ↦
        fun i ↦ (x i)⁻¹ * τ i) := rfl
  rw [hcomp]
  refine e.symm.toContinuousLinearMap.hasFDerivAt.comp ξ (hasFDerivAt_pi.2 fun i ↦ ?_)
  have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹ * τ i) (-(ξ i ^ 2)⁻¹ * τ i) (ξ i) :=
    (hasDerivAt_inv (hξ i)).mul_const (τ i)
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ξ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  exact h1.comp_hasFDerivAt ξ hproj

private theorem coordDivSet_measurableSet (n : ℕ) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ∀ i, ξ i ≠ 0} := by
  have hs : {ξ : EuclideanSpace ℝ (Fin n) | ∀ i, ξ i ≠ 0} =
      ⋂ i : Fin n, {ξ : EuclideanSpace ℝ (Fin n) | ξ i ≠ 0} := by ext; simp
  rw [hs]
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_const).measurableSet

private theorem coordDivMap_injOn {n : ℕ} (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i, τ i ≠ 0) :
    InjOn (coordDivMap τ) {ξ : EuclideanSpace ℝ (Fin n) | ∀ i, ξ i ≠ 0} :=
  fun x hx y hy hxy ↦ by
    have := congrArg (coordDivMap τ) hxy
    rwa [coordDivMap_invol τ hτ hx, coordDivMap_invol τ hτ hy] at this

private theorem coordDivMap_image {n : ℕ} (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i, τ i ≠ 0) :
    coordDivMap τ '' {ξ : EuclideanSpace ℝ (Fin n) | ∀ i, ξ i ≠ 0} =
      {ξ : EuclideanSpace ℝ (Fin n) | ∀ i, ξ i ≠ 0} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨coordDivMap τ x, fun i ↦ ?_, coordDivMap_invol τ hτ hx⟩⟩
  · rintro ⟨ξ, hξ, rfl⟩ i
    exact mul_ne_zero (inv_ne_zero (hξ i)) (hτ i)
  · exact mul_ne_zero (inv_ne_zero (hx i)) (hτ i)

private theorem abs_prod_coordDiv {n : ℕ} {ξ τ : EuclideanSpace ℝ (Fin n)}
    (hξ : ∀ i, ξ i ≠ 0) (hτ : ∀ i, τ i ≠ 0) :
    |∏ i, coordDivMap τ ξ i|⁻¹ * |∏ i, -(ξ i ^ 2)⁻¹ * τ i| = |∏ i, ξ i|⁻¹ := by
  simp only [coordDivMap, PiLp.toLp_apply, Finset.abs_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hxi : |ξ i| ≠ 0 := abs_ne_zero.2 (hξ i)
  have hti : |τ i| ≠ 0 := abs_ne_zero.2 (hτ i)
  rw [abs_mul, abs_inv, abs_mul, abs_neg, abs_inv, abs_pow]
  field_simp

/-- **Multiplicative Haar measure invariance** on `(ℝ \ {0})ⁿ` for `lintegral`:
inverting coordinates `ξ ↦ (ξ₁⁻¹ τ₁, ..., ξₙ⁻¹ τₙ)` preserves the measure `|∏ i, ξ i|⁻¹ dξ`. -/
theorem lintegral_coordDiv_eq {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ENNReal)
    (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i, τ i ≠ 0) :
    (∫⁻ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i, ξ i ≠ 0},
      F (WithLp.toLp 2 (fun i ↦ (ξ i)⁻¹ * τ i)) * ENNReal.ofReal |∏ i, ξ i|⁻¹) =
    (∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ≠ 0},
      F x * ENNReal.ofReal |∏ i, x i|⁻¹) := by
  have hs := coordDivSet_measurableSet n
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun ξ hξ ↦ (hasFDerivAt_coordDivMap τ hξ).hasFDerivWithinAt) (coordDivMap_injOn τ hτ)
    (fun x ↦ F x * ENNReal.ofReal |∏ i, x i|⁻¹)
  rw [coordDivMap_image τ hτ] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun hs fun ξ hξ ↦ ?_
  dsimp only
  rw [det_coordScaleCLM, mul_left_comm, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_comm |∏ i, _|, abs_prod_coordDiv hξ hτ]
  rfl

/-- **Multiplicative Haar measure invariance** on `(ℝ \ {0})ⁿ` for Bochner integrals. -/
theorem integral_coordDiv_eq {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (τ : EuclideanSpace ℝ (Fin n)) (hτ : ∀ i, τ i ≠ 0) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ∀ i, ξ i ≠ 0},
      F (WithLp.toLp 2 (fun i ↦ (ξ i)⁻¹ * τ i)) * |∏ i, ξ i|⁻¹) =
    (∫ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ≠ 0}, F x * |∏ i, x i|⁻¹) := by
  have hs := coordDivSet_measurableSet n
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun ξ hξ ↦ (hasFDerivAt_coordDivMap τ hξ).hasFDerivWithinAt) (coordDivMap_injOn τ hτ)
    (fun x ↦ F x * |∏ i, x i|⁻¹)
  rw [coordDivMap_image τ hτ] at hcov
  rw [hcov]
  refine setIntegral_congr_fun hs fun ξ hξ ↦ ?_
  dsimp only
  rw [det_coordScaleCLM, smul_eq_mul, mul_left_comm, mul_comm |∏ i, _|, abs_prod_coordDiv hξ hτ]
  rfl

end MultiplicativeHaar

end MeasureTheory

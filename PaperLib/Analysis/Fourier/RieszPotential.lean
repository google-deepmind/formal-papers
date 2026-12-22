module

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Laplacian.Symbol

/-!
# Physics Fourier Transform, Riesz Potential Multipliers, and 1D Hilbert Derivative

This module develops the physics-normalized Fourier transform `MeasureTheory.fourierPhys`, the
negative-order Riesz potential multiplier `MeasureTheory.rieszNegOrder`, its even-order
identification with iterated Laplacians on Schwartz and compactly supported smooth functions, and
the one-dimensional Fourier-multiplier representation of `Complex.hilbertTransformPV` yielding the
fundamental derivative identity `∂_s (H u)(s) = (-Δ)^{1/2} u(s)`.

## Main declarations

* **Physics Fourier transform and Riesz potential multiplier** (`namespace MeasureTheory`):
  `MeasureTheory.fourierPhys`, `MeasureTheory.fourierPhys_def`,
  `MeasureTheory.fourierPhys_eq_fourier`, `MeasureTheory.fourier_eq_fourierPhys`,
  `MeasureTheory.fourierPhys_zero`, `MeasureTheory.fourierPhys_add`,
  `MeasureTheory.fourierPhys_const_mul`, `MeasureTheory.fourierPhys_translate`,
  `MeasureTheory.norm_fourierPhys_le`, `MeasureTheory.continuous_fourierPhys`,
  `MeasureTheory.fourierPhys_comp_neg`, `MeasureTheory.fourierPhys_comp_sub`,
  `MeasureTheory.fourierPhys_gaussian_real`,
  `MeasureTheory.rieszNegOrder`, `MeasureTheory.rieszNegOrder_def`,
  `MeasureTheory.rieszNegOrder_zero`, `MeasureTheory.rieszNegOrder_zero_order`,
  `MeasureTheory.rieszNegOrder_eq_fourierPhys_integral`.
* **Even integer orders and iterated Laplacians**:
  `MeasureTheory.fourier_iterate_laplacian`,
  `MeasureTheory.rieszNegOrder_two_mul_eq_iterate_laplacian`,
  `MeasureTheory.rieszNegOrder_two_eq_neg_laplacian`,
  `MeasureTheory.iterate_laplacian_toSchwartzMap_apply`,
  `MeasureTheory.rieszNegOrder_two_mul_eq_iterate_laplacian_of_hasCompactSupport`,
  `MeasureTheory.fourierPhys_rieszNegOrder_two_mul`.
* **1D Hilbert transform multiplier and derivative**:
  `MeasureTheory.exists_bound_integral_sin_div`, `MeasureTheory.hilbertTransformPV_eq_fourierInv`,
  `MeasureTheory.hasDerivAt_hilbertTransformPV`,
  `MeasureTheory.deriv_hilbertTransformPV_eq_rieszNegOrder_one`,
  `MeasureTheory.rieszNegOrder_one_real_im_eq_zero`.
* **Unconditional base witness**:
  `MeasureTheory.exists_rieszNegOrder_one_ne_zero`.

## References

* Markus Haltmeier, *Exact reconstruction formulas for a Radon transform over cones*,
  arXiv:1310.0239 (2013) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform Laplacian Real RealInnerProductSpace SchwartzMap

namespace MeasureTheory

/-! ### Section 1: Physics Fourier Transform and Riesz Potential Multiplier -/

section FourierPhys

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Physics-normalized Fourier transform on a finite-dimensional real inner product space:
`(𝓕_phys g)(k) = ∫ x, exp(-i ⟪x, k⟫) g(x) dx`. -/
@[expose]
def fourierPhys (g : E → ℂ) (k : E) : ℂ :=
  ∫ x : E, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) • g x

/-- Definitional unfolding of `MeasureTheory.fourierPhys`. -/
theorem fourierPhys_def (g : E → ℂ) (k : E) :
    fourierPhys g k = ∫ x : E, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) • g x := rfl

/-- Bridge from physics normalization `fourierPhys` to Mathlib's `𝓕`:
`fourierPhys g k = 𝓕 g ((2π)⁻¹ • k)`. -/
theorem fourierPhys_eq_fourier (g : E → ℂ) (k : E) :
    fourierPhys g k = 𝓕 g ((2 * π)⁻¹ • k) := by
  rw [fourierPhys_def, ← TauCeti.integral_exp_smul_eq_fourier]
  congr 1; ext x
  rw [show -Complex.I * (⟪x, k⟫ : ℂ) = -(⟪x, k⟫ * Complex.I) by ring]

/-- Bridge from Mathlib's `𝓕` to physics normalization `fourierPhys`:
`𝓕 g ξ = fourierPhys g ((2π) • ξ)`. -/
theorem fourier_eq_fourierPhys (g : E → ℂ) (ξ : E) :
    𝓕 g ξ = fourierPhys g ((2 * π) • ξ) := by
  rw [fourierPhys_eq_fourier, inv_smul_smul₀ (by positivity)]

/-- The physics Fourier transform of the zero function vanishes identically. -/
@[simp, grind =]
theorem fourierPhys_zero (k : E) : fourierPhys (0 : E → ℂ) k = 0 := by
  simp [fourierPhys_def]

/-- Additivity of `MeasureTheory.fourierPhys` for integrable functions. -/
theorem fourierPhys_add {g₁ g₂ : E → ℂ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (k : E) :
    fourierPhys (g₁ + g₂) k = fourierPhys g₁ k + fourierPhys g₂ k := by
  simp only [fourierPhys_eq_fourier]
  exact congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg₁ hg₂) ((2 * π)⁻¹ • k)

/-- Complex scalar homogeneity of `MeasureTheory.fourierPhys` (unconditional). -/
theorem fourierPhys_const_mul (c : ℂ) (g : E → ℂ) (k : E) :
    fourierPhys (fun x ↦ c * g x) k = c * fourierPhys g k := by
  simpa [fourierPhys_def, smul_eq_mul, mul_left_comm] using
    integral_const_mul c (fun x : E ↦ Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * g x)

/-- Translation equivariance of `MeasureTheory.fourierPhys` (unconditional). -/
theorem fourierPhys_translate (g : E → ℂ) (a k : E) :
    fourierPhys (fun x ↦ g (x + a)) k =
      Complex.exp (Complex.I * (⟪a, k⟫ : ℂ)) * fourierPhys g k := by
  rw [fourierPhys_eq_fourier, fourierPhys_eq_fourier]
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure E) (innerₗ E) g a) ((2 * π)⁻¹ • k)
  dsimp only [Function.comp_def] at h
  change 𝓕 (fun x ↦ g (x + a)) ((2 * π)⁻¹ • k) = _ at h
  rw [h, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  change Complex.exp (↑(2 * π * ⟪a, (2 * π)⁻¹ • k⟫) * Complex.I) * 𝓕 g ((2 * π)⁻¹ • k) = _
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  congr 2; ring

/-- Uniform `L∞` bound `‖fourierPhys g k‖ ≤ ∫ x, ‖g x‖`. -/
theorem norm_fourierPhys_le (g : E → ℂ) (k : E) :
    ‖fourierPhys g k‖ ≤ ∫ x : E, ‖g x‖ := by
  rw [fourierPhys_eq_fourier]
  exact Real.norm_fourier_le_integral_norm g _

/-- Continuity of `fourierPhys g` for `g ∈ L¹(E)`. -/
theorem continuous_fourierPhys {g : E → ℂ} (hg : Integrable g) :
    Continuous (fourierPhys g) := by
  have hcont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg
  have heq : fourierPhys g = fun k ↦ 𝓕 g ((2 * π)⁻¹ • k) :=
    funext (fourierPhys_eq_fourier g)
  rw [heq]
  exact hcont.comp (continuous_const_smul _)

/-- Reflection identity `fourierPhys (fun x ↦ g (-x)) k = fourierPhys g (-k)`. -/
theorem fourierPhys_comp_neg (g : E → ℂ) (k : E) :
    fourierPhys (fun x ↦ g (-x)) k = fourierPhys g (-k) := by
  have hcov := Measure.integral_comp_smul (μ := (volume : Measure E))
    (fun x : E ↦ Complex.exp (-Complex.I * (⟪x, -k⟫ : ℂ)) • g x) (-1 : ℝ)
  simp only [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at hcov
  rw [fourierPhys_def, fourierPhys_def, ← hcov]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [inner_neg_left, inner_neg_right]

/-- Translation modulation identity
`fourierPhys (fun x ↦ g (x - a)) k = exp (-i ⟪a, k⟫) * fourierPhys g k`. -/
theorem fourierPhys_comp_sub (g : E → ℂ) (a k : E) :
    fourierPhys (fun x ↦ g (x - a)) k =
      Complex.exp (-Complex.I * (⟪a, k⟫ : ℂ)) * fourierPhys g k := by
  have h := fourierPhys_translate g (-a) k
  simp only [← sub_eq_add_neg] at h
  refine h.trans ?_
  congr 2
  rw [inner_neg_left]
  push_cast
  ring

/-- Negative-order Riesz potential multiplier `(-Δ)^{α/2}` of order `α : ℝ` on `E`, defined on
the frequency side as `𝓕⁻ (ξ ↦ ‖(2π) • ξ‖ ^ α • 𝓕 g ξ)`. -/
@[expose]
def rieszNegOrder (α : ℝ) (g : E → ℂ) (x : E) : ℂ :=
  𝓕⁻ (fun ξ : E ↦ ((‖(2 * π) • ξ‖ ^ α : ℝ) : ℂ) • 𝓕 g ξ) x

/-- Definitional unfolding of `MeasureTheory.rieszNegOrder`. -/
theorem rieszNegOrder_def (α : ℝ) (g : E → ℂ) (x : E) :
    rieszNegOrder α g x =
      𝓕⁻ (fun ξ : E ↦ ((‖(2 * π) • ξ‖ ^ α : ℝ) : ℂ) • 𝓕 g ξ) x := rfl

/-- The negative-order Riesz potential multiplier of the zero function vanishes identically. -/
@[simp, grind =]
theorem rieszNegOrder_zero (α : ℝ) (x : E) : rieszNegOrder α (0 : E → ℂ) x = 0 := by
  simp [rieszNegOrder_def, Real.fourier_eq, Real.fourierInv_eq]

/-- At order `α = 0`, `rieszNegOrder 0` is the identity on continuous `L¹` functions with
integrable Fourier transform. -/
theorem rieszNegOrder_zero_order {g : E → ℂ} (hg_cont : Continuous g) (hg_int : Integrable g)
    (hFg_int : Integrable (𝓕 g)) (x : E) :
    rieszNegOrder 0 g x = g x := by
  simp only [rieszNegOrder_def, Real.rpow_zero, Complex.ofReal_one, one_smul]
  exact congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) x

/-- Change-of-variables expression for `rieszNegOrder α g x` in angular frequency `k = (2π) • ξ`,
expressing `rieszNegOrder α g x` via `MeasureTheory.fourierPhys`. -/
theorem rieszNegOrder_eq_fourierPhys_integral (α : ℝ) (g : E → ℂ) (x : E) :
    rieszNegOrder α g x =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) •
        ∫ k : E, Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) •
          (((‖k‖ ^ α : ℝ) : ℂ) • fourierPhys g k) := by
  rw [rieszNegOrder_def, Real.fourierInv_eq']
  have hfn : (fun ξ : E ↦ Complex.exp (↑(2 * π * ⟪ξ, x⟫) * Complex.I) •
        (((‖(2 * π) • ξ‖ ^ α : ℝ) : ℂ) • 𝓕 g ξ)) =
      fun ξ : E ↦
        (fun k : E ↦ Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) •
          (((‖k‖ ^ α : ℝ) : ℂ) • fourierPhys g k)) ((2 * π) • ξ) := by
    ext ξ
    dsimp only
    rw [fourier_eq_fourierPhys, real_inner_smul_right, real_inner_comm x ξ]
    congr 2; push_cast; ring
  rw [hfn, Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun k : E ↦ Complex.exp (Complex.I * (⟪x, k⟫ : ℂ)) •
        (((‖k‖ ^ α : ℝ) : ℂ) • fourierPhys g k)) (2 * π) (hR := by positivity),
    ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]

end FourierPhys

/-- Physics-normalized 1D Fourier transform of the standard Gaussian `x ↦ exp (-x^2 / 2)`. -/
theorem fourierPhys_gaussian_real (k : ℝ) :
    fourierPhys (fun x : ℝ ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)) k =
      ((Real.sqrt (2 * π) : ℝ) : ℂ) * (Real.exp (-(k ^ 2) / 2) : ℂ) := by
  rw [fourierPhys_def]
  have hfg := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (-(k : ℂ))
  have hlhs :
      (∫ x : ℝ, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) •
          (Real.exp (-(x ^ 2) / 2) : ℂ)) =
        ∫ x : ℝ, Complex.exp (Complex.I * (-(k : ℂ)) * (x : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.ofReal_exp]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hlhs, hfg]
  congr 1
  · have hdiv : (π : ℂ) / (1 / 2 : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-! ### Section 2: Even Integer Orders and Iterated Laplacians -/

section EvenOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform of the `m`-fold iterated Laplacian on Schwartz space:
`𝓕 (Δ^[m] u) ξ = (-(2π)² ‖ξ‖²) ^ m • 𝓕 u ξ`. -/
theorem fourier_iterate_laplacian (u : 𝓢(E, ℂ)) (m : ℕ) (ξ : E) :
    𝓕 ((Δ^[m]) u : 𝓢(E, ℂ)) ξ = (-(2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ m • 𝓕 (u : 𝓢(E, ℂ)) ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.fourier_laplacian_apply, ih, smul_smul]
    congr 1; ring

private lemma fourier_schwartz_coe_apply (v : 𝓢(E, ℂ)) (y : E) :
    𝓕 (v : E → ℂ) y = 𝓕 v y :=
  congrFun (SchwartzMap.fourier_coe v).symm y

/-- On Schwartz functions, even-order Riesz multipliers equal iterated negative Laplacians:
`rieszNegOrder (2m) u x = (-1) ^ m * (Δ^[m] u) x`. -/
theorem rieszNegOrder_two_mul_eq_iterate_laplacian (u : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    rieszNegOrder ((2 * m : ℕ) : ℝ) u x = (-1 : ℂ) ^ m * ((Δ^[m]) u) x := by
  have hsym : (fun ξ : E ↦ ((‖(2 * π) • ξ‖ ^ ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) •
        𝓕 (u : E → ℂ) ξ) =
      fun ξ : E ↦ (-1 : ℂ) ^ m • 𝓕 (((Δ^[m]) u : 𝓢(E, ℂ)) : E → ℂ) ξ := by
    ext ξ
    rw [fourier_schwartz_coe_apply ((Δ^[m]) u), fourier_iterate_laplacian,
      ← fourier_schwartz_coe_apply u, Complex.real_smul, smul_eq_mul, smul_eq_mul,
      Real.rpow_natCast, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, pow_mul,
      pow_mul]
    rw [show -(2 * π) ^ 2 * ‖ξ‖ ^ 2 = (-1 : ℝ) * ((2 * π) ^ 2 * ‖ξ‖ ^ 2) by ring]
    push_cast
    rw [← mul_pow ((2 * π : ℂ) ^ 2) ((‖ξ‖ : ℂ) ^ 2) m, mul_pow (-1 : ℂ),
      mul_assoc ((-1 : ℂ) ^ m) (((2 * π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) ^ m) (𝓕 (u : E → ℂ) ξ),
      ← mul_assoc ((-1 : ℂ) ^ m) ((-1 : ℂ) ^ m), ← mul_pow (-1 : ℂ) (-1 : ℂ) m, mul_neg_one,
      neg_neg, one_pow, one_mul]
  rw [rieszNegOrder_def, hsym, Real.fourierInv_eq']
  have hpull : (∫ ξ : E, Complex.exp (↑(2 * π * ⟪ξ, x⟫) * Complex.I) •
        ((-1 : ℂ) ^ m • 𝓕 (((Δ^[m]) u : 𝓢(E, ℂ)) : E → ℂ) ξ)) =
      (-1 : ℂ) ^ m * 𝓕⁻ (𝓕 (((Δ^[m]) u : 𝓢(E, ℂ)) : E → ℂ)) x := by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    congr 1; ext ξ; simp [smul_eq_mul]; ring
  rw [hpull, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

/-- On Schwartz functions, the order-`2` Riesz multiplier equals `-Δ`. -/
theorem rieszNegOrder_two_eq_neg_laplacian (u : 𝓢(E, ℂ)) (x : E) :
    rieszNegOrder 2 u x = -((Δ u) x) := by
  have h := rieszNegOrder_two_mul_eq_iterate_laplacian u 1 x
  simpa using h

omit [MeasurableSpace E] [BorelSpace E] in
private lemma iterate_laplacian_eq_of_eq {v : 𝓢(E, ℂ)} {g : E → ℂ}
    (h : ∀ y, (v : E → ℂ) y = g y) (m : ℕ) (x : E) :
    ((Δ^[m]) v) x = ((Δ^[m]) g) x := by
  induction m generalizing x with
  | zero => exact h x
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', SchwartzMap.laplacian_apply]
    have hfn : (((Δ^[m]) v : 𝓢(E, ℂ)) : E → ℂ) = (Δ^[m]) g := funext ih
    rw [hfn]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Compatibility of the iterated Laplacian between `HasCompactSupport.toSchwartzMap` and the
underlying smooth compactly supported function. -/
theorem iterate_laplacian_toSchwartzMap_apply {g : E → ℂ} (hsupp : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) (m : ℕ) (x : E) :
    ((Δ^[m]) (hsupp.toSchwartzMap hg)) x = ((Δ^[m]) g) x :=
  iterate_laplacian_eq_of_eq (hsupp.toSchwartzMap_toFun hg) m x

/-- For smooth compactly supported functions `g : E → ℂ`, even-order Riesz multipliers equal
iterated negative Laplacians: `rieszNegOrder (2m) g x = (-1) ^ m * (Δ^[m] g) x`. -/
theorem rieszNegOrder_two_mul_eq_iterate_laplacian_of_hasCompactSupport {g : E → ℂ}
    (hsupp : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) (m : ℕ) (x : E) :
    rieszNegOrder ((2 * m : ℕ) : ℝ) g x = (-1 : ℂ) ^ m * ((Δ^[m]) g) x := by
  let U : 𝓢(E, ℂ) := hsupp.toSchwartzMap hg
  have hcoe : (U : E → ℂ) = g := funext (hsupp.toSchwartzMap_toFun hg)
  calc
    rieszNegOrder ((2 * m : ℕ) : ℝ) g x = rieszNegOrder ((2 * m : ℕ) : ℝ) U x := by rw [hcoe]
    _ = (-1 : ℂ) ^ m * ((Δ^[m]) U) x := rieszNegOrder_two_mul_eq_iterate_laplacian U m x
    _ = (-1 : ℂ) ^ m * ((Δ^[m]) g) x := by rw [iterate_laplacian_toSchwartzMap_apply hsupp hg m x]

/-- Action of `MeasureTheory.fourierPhys` on even-order Riesz multipliers of Schwartz functions:
`fourierPhys (rieszNegOrder (2m) u) k = ‖k‖ ^ (2m) * fourierPhys u k`. -/
theorem fourierPhys_rieszNegOrder_two_mul (u : 𝓢(E, ℂ)) (m : ℕ) (k : E) :
    fourierPhys (rieszNegOrder ((2 * m : ℕ) : ℝ) u) k =
      ((‖k‖ ^ (2 * m) : ℝ) : ℂ) * fourierPhys u k := by
  have hfn : (rieszNegOrder ((2 * m : ℕ) : ℝ) u) =
      fun x ↦ (-1 : ℂ) ^ m * ((Δ^[m]) u) x :=
    funext (rieszNegOrder_two_mul_eq_iterate_laplacian u m)
  rw [hfn, fourierPhys_const_mul, fourierPhys_eq_fourier,
    fourier_schwartz_coe_apply ((Δ^[m]) u), fourier_iterate_laplacian,
    ← fourier_schwartz_coe_apply u, ← fourierPhys_eq_fourier, Complex.real_smul, ← mul_assoc]
  congr 1
  have hnorm : ‖(2 * π)⁻¹ • k‖ ^ 2 = (2 * π)⁻¹ ^ 2 * ‖k‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hnorm]
  have hneg : -(2 * π) ^ 2 * ((2 * π)⁻¹ ^ 2 * ‖k‖ ^ 2) = -(‖k‖ ^ 2) := by
    have hpi : 2 * π ≠ 0 := by positivity
    field_simp
  rw [hneg, neg_eq_neg_one_mul (‖k‖ ^ 2), mul_pow, ← pow_mul, mul_comm 2 m]
  push_cast
  rw [← mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]

end EvenOrder

/-! ### Section 3: 1D Hilbert Transform Fourier Representation and `∂_s (H u) = I⁻¹ u` -/

section HilbertMultiplier

private lemma abs_real_sign_le_one (ξ : ℝ) : |Real.sign ξ| ≤ 1 := by
  rcases Real.sign_apply_eq ξ with h | h | h <;> rw [h] <;> norm_num

private lemma real_sign_mul_self_eq_abs (ξ : ℝ) : Real.sign ξ * ξ = |ξ| := by
  rcases lt_trichotomy ξ 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun ξ : ℝ ↦ if ξ < 0 then (-1 : ℝ) else if 0 < ξ then 1 else 0 := by
    ext ξ
    rcases lt_trichotomy ξ 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h]
    · simp
    · simp [Real.sign_of_pos h, h, not_lt_of_gt h]
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_sin_mul_div_le (a t : ℝ) : |Real.sin (a * t) / t| ≤ |a| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr ht)]
    calc |Real.sin (a * t)| ≤ |a * t| := Real.abs_sin_le_abs
      _ = |a| * |t| := abs_mul a t

private lemma intervalIntegrable_sin_mul_div (a x y : ℝ) :
    IntervalIntegrable (fun t ↦ Real.sin (a * t) / t) volume x y :=
  (intervalIntegrable_const (c := |a|)).mono_fun
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
      measurable_id).aestronglyMeasurable
    (.of_forall fun t ↦ by
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      exact abs_sin_mul_div_le a t)

/-- Uniform bound on the Dirichlet sine integrals `∫₀^R sin(a t) / t dt` across all frequencies
`a : ℝ` and all upper limits `R ≥ 0`. -/
theorem exists_bound_integral_sin_div :
    ∃ C > (0 : ℝ), ∀ a R : ℝ, 0 ≤ R → |∫ t in (0 : ℝ)..R, Real.sin (a * t) / t| ≤ C := by
  have hcont : Continuous fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sin t / t := by
    simpa using intervalIntegral.continuous_primitive
      (fun x y ↦ by simpa using intervalIntegrable_sin_mul_div 1 x y) 0
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp TauCeti.Contour.tendsto_integral_sin_div_atTop 1
    one_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R₀ 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (max M (π / 2 + 1)) 1, by positivity, fun a R hR ↦ ?_⟩
  have hunit : ∀ r : ℝ, 0 ≤ r →
      |∫ t in (0 : ℝ)..r, Real.sin t / t| ≤ max (max M (π / 2 + 1)) 1 := fun r hr ↦ by
    by_cases hr0 : r ≤ max R₀ 0
    · exact (hM r ⟨hr, hr0⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hr0
      have hdist := hR₀ r ((le_max_left R₀ 0).trans hr0.le)
      rw [Real.dist_eq, abs_lt] at hdist
      have hbd : |∫ t in (0 : ℝ)..r, Real.sin t / t| ≤ π / 2 + 1 :=
        abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
      exact hbd.trans ((le_max_right _ _).trans (le_max_left _ _))
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hneg : (∫ t in (0 : ℝ)..R, Real.sin (a * t) / t) =
        -(∫ t in (0 : ℝ)..R, Real.sin ((-a) * t) / t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [neg_mul, Real.sin_neg, neg_div, neg_neg]
    rw [hneg, abs_neg]
    have hpos : 0 < -a := neg_pos.mpr ha
    have hsub := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u / u) hpos.ne'
      (a := (0 : ℝ)) (b := R)
    rw [mul_zero, smul_eq_mul] at hsub
    have heq : (∫ t in (0 : ℝ)..R, Real.sin ((-a) * t) / t) =
        ∫ u in (0 : ℝ)..((-a) * R), Real.sin u / u := by
      rw [show (fun t : ℝ ↦ Real.sin ((-a) * t) / t) =
          fun t : ℝ ↦ (-a) * (Real.sin ((-a) * t) / ((-a) * t)) by
        ext t
        rcases eq_or_ne t 0 with rfl | ht
        · simp
        · calc Real.sin ((-a) * t) / t
              = ((-a) * Real.sin ((-a) * t)) / ((-a) * t) := (mul_div_mul_left _ _ hpos.ne').symm
            _ = (-a) * (Real.sin ((-a) * t) / ((-a) * t)) := mul_div_assoc _ _ _,
        intervalIntegral.integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
        one_mul]
    rw [heq]
    exact hunit _ (mul_nonneg hpos.le hR)
  · simp only [zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero, abs_zero]
    positivity
  · have hsub := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u / u) ha.ne'
      (a := (0 : ℝ)) (b := R)
    rw [mul_zero, smul_eq_mul] at hsub
    have heq : (∫ t in (0 : ℝ)..R, Real.sin (a * t) / t) =
        ∫ u in (0 : ℝ)..(a * R), Real.sin u / u := by
      rw [show (fun t : ℝ ↦ Real.sin (a * t) / t) =
          fun t : ℝ ↦ a * (Real.sin (a * t) / (a * t)) by
        ext t
        rcases eq_or_ne t 0 with rfl | ht
        · simp
        · field_simp,
        intervalIntegral.integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [heq]
    exact hunit _ (mul_nonneg ha.le hR)

private lemma exists_radius_and_lipschitz_of_hasCompactSupport {u : ℝ → ℂ}
    (hsupp : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    ∃ R > (0 : ℝ), (∀ x : ℝ, R ≤ |x| → u x = 0) ∧
      ∃ L ≥ (0 : ℝ), ∀ x y : ℝ, ‖u x - u y‖ ≤ L * |x - y| := by
  obtain ⟨R, hRpos, hR⟩ := hsupp.exists_pos_le_norm
  obtain ⟨L, hL⟩ := (hu.continuous_deriv le_rfl).bounded_above_of_compact_support hsupp.deriv
  refine ⟨R, hRpos, fun x hx ↦ hR x (by simpa [Real.norm_eq_abs] using hx),
    max L 0, le_max_right _ _, fun x y ↦ ?_⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hu.differentiable one_ne_zero) z) (fun z _ ↦ (hL z).trans (le_max_left _ _))
    convex_univ (mem_univ y) (mem_univ x)

private lemma integrableOn_folded_Ioi {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi (0 : ℝ)) := by
  obtain ⟨R, _, hR, L, _, hLip⟩ := exists_radius_and_lipschitz_of_hasCompactSupport hsupp hu
  have hcont : ContinuousOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi 0) :=
    (((hu.continuous.comp (continuous_const.sub continuous_id)).sub
      (hu.continuous.comp (continuous_const.add continuous_id))).continuousOn).div
      Complex.continuous_ofReal.continuousOn fun _ ht ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hdom : Integrable ((Ioc (0 : ℝ) (|s| + R)).indicator fun _ ↦ 2 * L) :=
    (integrableOn_const (C := 2 * L) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  refine hdom.integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  by_cases htM : t ≤ |s| + R
  · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (|s| + R) from ⟨ht, htM⟩),
      norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h1 := hLip (s - t) (s + t)
    rw [show s - t - (s + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)] at h1
    exact (div_le_iff₀ ht).mpr (by linarith)
  · push Not at htM
    have h1 : R ≤ |s - t| := by
      have := abs_sub_abs_le_abs_sub t s; rw [abs_sub_comm, abs_of_pos ht] at this; linarith
    have h2 : R ≤ |s + t| := by
      have := abs_sub_abs_le_abs_sub t (-s)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos ht] at this; linarith
    rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (|s| + R) from fun h ↦ htM.not_ge h.2),
      hR _ h1, hR _ h2, sub_self, zero_div, norm_zero]

private lemma folded_eq_fourier_integral {u : ℝ → ℂ} (hcont : Continuous u) (hu : Integrable u)
    (hFu : Integrable (𝓕 u)) (s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (u (s - t) - u (s + t)) / (t : ℂ) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) *
        (-2 * Complex.I * ((Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ)) * 𝓕 u ξ := by
  have hinv := hcont.fourierInv_fourier_eq hu hFu
  have h1 : u (s - t) = ∫ ξ : ℝ, Complex.exp (↑(2 * π * (ξ * (s - t))) * Complex.I) * 𝓕 u ξ := by
    have := congrFun hinv (s - t)
    rw [Real.fourierInv_eq'] at this
    simpa [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm] using this.symm
  have h2 : u (s + t) = ∫ ξ : ℝ, Complex.exp (↑(2 * π * (ξ * (s + t))) * Complex.I) * 𝓕 u ξ := by
    have := congrFun hinv (s + t)
    rw [Real.fourierInv_eq'] at this
    simpa [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm] using this.symm
  have hint_shift (y : ℝ) :
      Integrable fun ξ : ℝ ↦ Complex.exp (↑(2 * π * (ξ * y)) * Complex.I) * 𝓕 u ξ := by
    refine hFu.norm.mono' (AEStronglyMeasurable.mul
      (by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (↑(2 * π * (ξ * y)) * Complex.I)).aestronglyMeasurable
      hFu.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [h1, h2, ← integral_sub (hint_shift _) (hint_shift _), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hexp1 : Complex.exp (↑(2 * π * (ξ * (s - t))) * Complex.I) =
      Complex.exp (↑(2 * π * ξ * s) * Complex.I) *
        Complex.exp (↑(-(2 * π * ξ * t)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (↑(2 * π * (ξ * (s + t))) * Complex.I) =
      Complex.exp (↑(2 * π * ξ * s) * Complex.I) *
        Complex.exp (↑(2 * π * ξ * t) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp1, hexp2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [Complex.ofReal_div]
  field_simp
  ring

private lemma continuous_intervalIntegral_sin_mul_div (a b : ℝ) :
    Continuous fun ξ : ℝ ↦ ∫ t in a..b, Real.sin (2 * π * ξ * t) / t := by
  rw [continuous_iff_continuousAt]; intro ξ₀
  refine intervalIntegral.continuousAt_of_dominated_interval (F := fun ξ t ↦
      Real.sin (2 * π * ξ * t) / t)
    (bound := fun _ ↦ 2 * π * (|ξ₀| + 1)) ?_ ?_ (intervalIntegrable_const) ?_
  · exact Eventually.of_forall fun ξ ↦
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
        measurable_id).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds ξ₀ one_pos] with ξ hξ
    filter_upwards with t _
    rw [Real.norm_eq_abs]
    refine (abs_sin_mul_div_le (2 * π * ξ) t).trans ?_
    rw [abs_mul, abs_of_pos (by positivity)]
    have hle : |ξ| ≤ |ξ₀| + 1 := by
      have := abs_sub_abs_le_abs_sub ξ ξ₀
      rw [Metric.mem_ball, Real.dist_eq] at hξ
      linarith
    nlinarith [Real.pi_pos]
  · filter_upwards with t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [continuousAt_const]
    · fun_prop (disch := exact ht)

private lemma integral_Ioc_folded_eq (u : ℝ → ℂ) (hcont : Continuous u) (hu : Integrable u)
    (hFu : Integrable (𝓕 u)) (s : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    (∫ t in Ioc δ R, (u (s - t) - u (s + t)) / (t : ℂ)) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
        ((∫ t in δ..R, Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ) := by
  have hlhs : (∫ t in Ioc δ R, (u (s - t) - u (s + t)) / (t : ℂ)) =
      ∫ t in Ioc δ R, ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) *
        (-2 * Complex.I * ((Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ)) * 𝓕 u ξ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact folded_eq_fourier_integral hcont hu hFu s (hδ.trans ht.1).ne'
  let K : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (↑(2 * π * p.2 * s) * Complex.I) *
    (-2 * Complex.I * ((Real.sin (2 * π * p.2 * p.1) / p.1 : ℝ) : ℂ)) * 𝓕 u p.2
  have hK_meas : Measurable K := by
    have hsin : Measurable fun p : ℝ × ℝ ↦ Real.sin (2 * π * p.2 * p.1) / p.1 :=
      (Continuous.measurable (by fun_prop)).div measurable_fst
    have hFu_meas : Measurable (𝓕 u) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hu).measurable
    exact (((Continuous.measurable (by fun_prop)).mul
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hsin))).mul
        (hFu_meas.comp measurable_snd))
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (2 / δ) * ‖𝓕 u p.2‖)
      ((volume.restrict (Ioc δ R)).prod volume) :=
    (integrableOn_const (C := 2 / δ) (hs := measure_Ioc_lt_top.ne)).mul_prod hFu.norm
  have hK_int : Integrable K ((volume.restrict (Ioc δ R)).prod volume) := by
    refine hdom.mono hK_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc δ R)).prod volume), p.1 ∈ Ioc δ R := by
      rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
      exact hp.1
    filter_upwards [hae] with ⟨t, ξ⟩ ht
    have ht_pos : 0 < t := hδ.trans ht.1
    simp only [K, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ht_pos,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / δ), Real.norm_of_nonneg (norm_nonneg _)]
    have hsin_bd : |Real.sin (2 * π * ξ * t)| / t ≤ 1 / δ :=
      div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hδ ht.1.le
    calc 2 * (|Real.sin (2 * π * ξ * t)| / t) * ‖𝓕 u ξ‖
        ≤ 2 * (1 / δ) * ‖𝓕 u ξ‖ := by gcongr
      _ = 2 / δ * ‖𝓕 u ξ‖ := by ring
  rw [hlhs, integral_integral_swap hK_int]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hpull : (∫ t in Ioc δ R, Complex.exp (↑(2 * π * ξ * s) * Complex.I) *
        (-2 * Complex.I * ((Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ)) * 𝓕 u ξ) =
      Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
        ∫ t in Ioc δ R, ((Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  rw [hpull]
  congr 1
  have hint_real : IntegrableOn (fun t : ℝ ↦ Real.sin (2 * π * ξ * t) / t) (Ioc δ R) :=
    (intervalIntegrable_sin_mul_div (2 * π * ξ) δ R).1
  change (∫ t in Ioc δ R, Complex.ofRealCLM (Real.sin (2 * π * ξ * t) / t)) =
    Complex.ofRealCLM (∫ t in δ..R, Real.sin (2 * π * ξ * t) / t)
  rw [intervalIntegral.integral_of_le hδR, Complex.ofRealCLM.integral_comp_comm hint_real]

private lemma integral_Ioc_zero_folded_eq (u : ℝ → ℂ) (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (s : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioc (0 : ℝ) R, (u (s - t) - u (s + t)) / (t : ℂ)) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
        ((∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ) := by
  let U : 𝓢(ℝ, ℂ) := hsupp.toSchwartzMap hu
  have hcoe : (U : ℝ → ℂ) = u := funext (hsupp.toSchwartzMap_toFun hu)
  have hcont : Continuous u := hcoe ▸ U.continuous
  have hu_int : Integrable u := hcoe ▸ U.integrable
  have hFu_int : Integrable (𝓕 u) := by
    rw [← hcoe, ← SchwartzMap.fourier_coe]; exact (𝓕 U).integrable
  let g : ℝ → ℂ := fun t ↦ (u (s - t) - u (s + t)) / (t : ℂ)
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) R) :=
    (integrableOn_folded_Ioi hsupp (hu.of_le (by simp)) s).mono_set Ioc_subset_Ioi_self
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ ∫ t in Ioc δ R, g t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc (0 : ℝ) R, g t)) := by
    have hlim_ind : Tendsto (fun δ : ℝ ↦ ∫ t in Ioc (0 : ℝ) R, (Ioc δ R).indicator g t)
        (𝓝[>] 0) (𝓝 (∫ t in Ioc (0 : ℝ) R, g t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hg_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc 0 R)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ
      exact (indicator_of_mem (s := Ioc δ R) ⟨hδ.2, ht.2⟩ g).symm
    refine hlim_ind.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left hδ.1.le)]
  obtain ⟨C, _, hC⟩ := exists_bound_integral_sin_div
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ ∫ ξ : ℝ,
        Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
          ((∫ t in δ..R, Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
        ((∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ (4 * C) * ‖𝓕 u ξ‖) ?_ ?_
      (hFu_int.norm.const_mul (4 * C)) ?_
    · refine Eventually.of_forall fun δ ↦ ?_
      have hFu_cont : Continuous (𝓕 u) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hu_int
      exact (((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ).mul
          (Complex.continuous_ofReal.comp
            (continuous_intervalIntegral_sin_mul_div δ R))).aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
      filter_upwards with ξ
      have hsplit : (∫ t in δ..R, Real.sin (2 * π * ξ * t) / t) =
          (∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t) -
            ∫ t in (0 : ℝ)..δ, Real.sin (2 * π * ξ * t) / t := by
        symm
        exact intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_sin_mul_div _ _ _) (intervalIntegrable_sin_mul_div _ _ _)
      have hbd : |∫ t in δ..R, Real.sin (2 * π * ξ * t) / t| ≤ 2 * C := by
        rw [hsplit]
        refine (abs_sub _ _).trans ?_
        linarith [hC (2 * π * ξ) R hR.le, hC (2 * π * ξ) δ hδ.1.le]
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc 2 * ‖𝓕 u ξ‖ * |∫ t in δ..R, Real.sin (2 * π * ξ * t) / t|
          ≤ 2 * ‖𝓕 u ξ‖ * (2 * C) := by gcongr
        _ = 4 * C * ‖𝓕 u ξ‖ := by ring
    · filter_upwards with ξ
      have hc : Continuous fun δ : ℝ ↦ ∫ t in (0 : ℝ)..δ, Real.sin (2 * π * ξ * t) / t :=
        intervalIntegral.continuous_primitive (fun x y ↦ intervalIntegrable_sin_mul_div _ x y) 0
      have hsub : Tendsto (fun δ : ℝ ↦
            (∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t) -
              ∫ t in (0 : ℝ)..δ, Real.sin (2 * π * ξ * t) / t)
          (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t)) := by
        have h0 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using tendsto_const_nhds.sub h0
      have hsub' : Tendsto (fun δ : ℝ ↦ ∫ t in δ..R, Real.sin (2 * π * ξ * t) / t) (𝓝[>] 0)
          (𝓝 (∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t)) :=
        hsub.congr fun δ ↦ intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_sin_mul_div _ _ _) (intervalIntegrable_sin_mul_div _ _ _)
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp hsub')
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  exact (integral_Ioc_folded_eq u hcont hu_int hFu_int s hδ.1 hδ.2.le).symm

/-- Fourier-multiplier representation of the 1D principal-value Hilbert transform on `C^∞_c(ℝ, ℂ)`:
`(H u)(s) = 𝓕⁻ (ξ ↦ -i Real.sign(ξ) 𝓕 u(ξ)) s`. -/
theorem hilbertTransformPV_eq_fourierInv {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (s : ℝ) :
    Complex.hilbertTransformPV u s =
      𝓕⁻ (fun ξ : ℝ ↦ (-Complex.I * (Real.sign ξ : ℂ)) • 𝓕 u ξ) s := by
  let U : 𝓢(ℝ, ℂ) := hsupp.toSchwartzMap hu
  have hcoe : (U : ℝ → ℂ) = u := funext (hsupp.toSchwartzMap_toFun hu)
  have hu_int : Integrable u := hcoe ▸ U.integrable
  have hFu_int : Integrable (𝓕 u) := by
    rw [← hcoe, ← SchwartzMap.fourier_coe]; exact (𝓕 U).integrable
  have hfold := Complex.hilbertTransformPV_eq_folded_integral hsupp (hu.of_le (by simp)) s
  let g : ℝ → ℂ := fun t ↦ (u (s - t) - u (s + t)) / (t : ℂ)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_folded_Ioi hsupp (hu.of_le (by simp)) s
  have hlim_lhs : Tendsto (fun R : ℝ ↦ ∫ t in Ioc (0 : ℝ) R, g t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
    have hlim_ind : Tendsto (fun R : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator g t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hg_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop t] with R (hR : t ≤ R)
      exact (indicator_of_mem (s := Ioc (0 : ℝ) R) ⟨ht, hR⟩ g).symm
    refine hlim_ind.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioi_self)]
  obtain ⟨C, _, hC⟩ := exists_bound_integral_sin_div
  have hlim_rhs : Tendsto (fun R : ℝ ↦ ∫ ξ : ℝ,
        Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
          ((∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t : ℝ) : ℂ))
      atTop
      (𝓝 (∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
        ((Real.sign ξ * (π / 2) : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ (2 * C) * ‖𝓕 u ξ‖) ?_ ?_
      (hFu_int.norm.const_mul (2 * C)) ?_
    · refine Eventually.of_forall fun R ↦ ?_
      have hFu_cont : Continuous (𝓕 u) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hu_int
      exact (((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ).mul
          (Complex.continuous_ofReal.comp
            (continuous_intervalIntegral_sin_mul_div 0 R))).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      filter_upwards with ξ
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, one_mul]
      calc 2 * ‖𝓕 u ξ‖ * |∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t|
          ≤ 2 * ‖𝓕 u ξ‖ * C := by gcongr; exact hC _ _ hR
        _ = 2 * C * ‖𝓕 u ξ‖ := by ring
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ
      have hξ0 : ξ ≠ 0 := by simpa using hξ
      have hsin_lim : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sin (2 * π * ξ * t) / t)
          atTop (𝓝 (Real.sign ξ * (π / 2))) := by
        rcases lt_or_gt_of_ne hξ0 with hneg | hpos
        · have hneg' : 0 < -ξ := neg_pos.mpr hneg
          have ha : 0 < 2 * π * (-ξ) := by positivity
          have hdir := (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha).neg
          rw [Real.sign_of_neg hneg, neg_one_mul]
          refine hdir.congr fun R ↦ ?_
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [show 2 * π * (-ξ) * t = -(2 * π * ξ * t) by ring, Real.sin_neg, neg_div, neg_neg]
        · have ha : 0 < 2 * π * ξ := by positivity
          rw [Real.sign_of_pos hpos, one_mul]
          simpa [mul_assoc] using TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp hsin_lim)
  have heq_Ioi : (∫ t in Ioi (0 : ℝ), g t) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
        ((Real.sign ξ * (π / 2) : ℝ) : ℂ) := by
    refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (integral_Ioc_zero_folded_eq u hsupp hu s hR).symm
  rw [hfold, heq_Ioi, Real.fourierInv_eq']
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsimp : (∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) * (-2 * Complex.I) * 𝓕 u ξ *
        ((Real.sign ξ * (π / 2) : ℝ) : ℂ)) =
      (π : ℂ) * ∫ ξ : ℝ, Complex.exp (↑(2 * π * ⟪ξ, s⟫) * Complex.I) •
        ((-Complex.I * (Real.sign ξ : ℂ)) • 𝓕 u ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [show (2 * π * (s * ξ) : ℝ) = 2 * π * ξ * s by ring]
    push_cast
    ring
  rw [hsimp, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- The 1D principal-value Hilbert transform of `u ∈ C^∞_c(ℝ, ℂ)` is differentiable at every `s`
with derivative `rieszNegOrder 1 u s`. -/
theorem hasDerivAt_hilbertTransformPV {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (s : ℝ) :
    HasDerivAt (Complex.hilbertTransformPV u) (rieszNegOrder 1 u s) s := by
  let U : 𝓢(ℝ, ℂ) := hsupp.toSchwartzMap hu
  have hcoe : (U : ℝ → ℂ) = u := funext (hsupp.toSchwartzMap_toFun hu)
  have hu_int : Integrable u := hcoe ▸ U.integrable
  have hFu_int : Integrable (𝓕 u) := by
    rw [← hcoe, ← SchwartzMap.fourier_coe]; exact (𝓕 U).integrable
  have hFu_cont : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu_int
  have hbound_int : Integrable fun ξ : ℝ ↦ (2 * π) * ‖ξ‖ * ‖𝓕 u ξ‖ := by
    have h1 : Integrable fun ξ : ℝ ↦ ‖ξ‖ ^ 1 * ‖(𝓕 U) ξ‖ :=
      (𝓕 U).integrable_pow_mul volume 1
    simpa [pow_one, SchwartzMap.fourier_coe, hcoe, mul_assoc] using h1.const_mul (2 * π)
  let F : ℝ → ℝ → ℂ := fun s' ξ ↦
    Complex.exp (↑(2 * π * (ξ * s')) * Complex.I) * ((-Complex.I * (Real.sign ξ : ℂ)) * 𝓕 u ξ)
  let F' : ℝ → ℝ → ℂ := fun s' ξ ↦
    (2 * π * (ξ : ℂ) * Complex.I) * Complex.exp (↑(2 * π * (ξ * s')) * Complex.I) *
      ((-Complex.I * (Real.sign ξ : ℂ)) * 𝓕 u ξ)
  have hmeasF : ∀ s' : ℝ, AEStronglyMeasurable (F s') volume := fun s' ↦ by
    refine ((Continuous.measurable (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (↑(2 * π * (ξ * s')) * Complex.I))).mul
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          measurable_real_sign)).mul hFu_cont.measurable)).aestronglyMeasurable
  have hF_int : Integrable (F s) volume := by
    refine hFu_int.norm.mono (hmeasF s) (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [F]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
    calc |Real.sign ξ| * ‖𝓕 u ξ‖ ≤ 1 * ‖𝓕 u ξ‖ := by gcongr; exact abs_real_sign_le_one ξ
      _ = ‖𝓕 u ξ‖ := one_mul _
  have hF'_meas : AEStronglyMeasurable (F' s) volume := by
    have hcont_pre : Continuous fun ξ : ℝ ↦
        (2 * π * (ξ : ℂ) * Complex.I) * Complex.exp (↑(2 * π * (ξ * s)) * Complex.I) := by
      fun_prop
    refine (hcont_pre.measurable.mul ((measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp measurable_real_sign)).mul
        hFu_cont.measurable)).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂volume, ∀ s' ∈ univ, ‖F' s' ξ‖ ≤ (2 * π) * ‖ξ‖ * ‖𝓕 u ξ‖ := by
    refine ae_of_all _ fun ξ s' _ ↦ ?_
    dsimp only [F']
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, norm_neg,
      one_mul]
    calc 2 * π * |ξ| * (|Real.sign ξ| * ‖𝓕 u ξ‖)
        ≤ 2 * π * |ξ| * (1 * ‖𝓕 u ξ‖) := by gcongr; exact abs_real_sign_le_one ξ
      _ = 2 * π * ‖ξ‖ * ‖𝓕 u ξ‖ := by rw [Real.norm_eq_abs]; ring
  have h_diff : ∀ᵐ ξ ∂volume, ∀ s' ∈ univ, HasDerivAt (F · ξ) (F' s' ξ) s' := by
    refine ae_of_all _ fun ξ s' _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ ((2 * π * ξ : ℝ) : ℂ) * Complex.I * (t : ℂ))
        (((2 * π * ξ : ℝ) : ℂ) * Complex.I) s' := by
      simpa using ((hasDerivAt_id s').ofReal_comp.const_mul
        (((2 * π * ξ : ℝ) : ℂ) * Complex.I))
    have hfn_exp : (fun t : ℝ ↦ Complex.exp (↑(2 * π * (ξ * t)) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (((2 * π * ξ : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
      ext t; congr 1; push_cast; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (↑(2 * π * (ξ * t)) * Complex.I))
        (Complex.exp (↑(2 * π * (ξ * s')) * Complex.I) *
          (((2 * π * ξ : ℝ) : ℂ) * Complex.I)) s' := by
      rw [hfn_exp]
      exact hlin.cexp.congr_deriv (by rw [congrFun hfn_exp s'])
    exact (hexp.mul_const ((-Complex.I * (Real.sign ξ : ℂ)) * 𝓕 u ξ)).congr_deriv
      (by dsimp only [F']; push_cast; ring)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall hmeasF) hF_int hF'_meas h_bound hbound_int h_diff).2
  have hfn_eq : Complex.hilbertTransformPV u = fun s' ↦ ∫ ξ : ℝ, F s' ξ := by
    ext s'
    rw [hilbertTransformPV_eq_fourierInv hsupp hu s', Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp [F, RCLike.inner_apply, smul_eq_mul, mul_comm]
  have hval_eq : (∫ ξ : ℝ, F' s ξ) = rieszNegOrder 1 u s := by
    rw [rieszNegOrder_def, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [F', RCLike.inner_apply, conj_trivial, smul_eq_mul, Real.rpow_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    have hcoeff : (2 * π * (ξ : ℂ) * Complex.I) * (-Complex.I * (Real.sign ξ : ℂ)) =
        ((2 * π * |ξ| : ℝ) : ℂ) := by
      rw [← real_sign_mul_self_eq_abs ξ]
      push_cast
      linear_combination -(2 * π * (ξ : ℂ) * (Real.sign ξ : ℂ)) * Complex.I_sq
    calc (2 * π * (ξ : ℂ) * Complex.I) * Complex.exp (↑(2 * π * (ξ * s)) * Complex.I) *
          ((-Complex.I * (Real.sign ξ : ℂ)) * 𝓕 u ξ)
        = Complex.exp (↑(2 * π * (ξ * s)) * Complex.I) *
            (((2 * π * (ξ : ℂ) * Complex.I) * (-Complex.I * (Real.sign ξ : ℂ))) * 𝓕 u ξ) := by
          ring
      _ = Complex.exp (↑(2 * π * (s * ξ)) * Complex.I) * (((2 * π * |ξ| : ℝ) : ℂ) * 𝓕 u ξ) := by
          rw [hcoeff, mul_comm s ξ]
  rw [hfn_eq, ← hval_eq]
  exact key

/-- Derivative formula for the 1D principal-value Hilbert transform:
`deriv (Complex.hilbertTransformPV u) s = rieszNegOrder 1 u s`. -/
theorem deriv_hilbertTransformPV_eq_rieszNegOrder_one {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (s : ℝ) :
    deriv (Complex.hilbertTransformPV u) s = rieszNegOrder 1 u s :=
  (hasDerivAt_hilbertTransformPV hsupp hu s).deriv

/-- For real-valued `u ∈ C^∞_c(ℝ, ℝ)`, `rieszNegOrder 1` is real-valued. -/
theorem rieszNegOrder_one_real_im_eq_zero {u : ℝ → ℝ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ ∞ u) (s : ℝ) :
    (rieszNegOrder 1 (fun x ↦ (u x : ℂ)) s).im = 0 := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_hilbertTransformPV (hsupp.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp hu) s)
  have hzero : (Complex.imCLM ∘ Complex.hilbertTransformPV (Complex.ofReal ∘ u)) = fun _ ↦ 0 :=
    funext (Complex.hilbertTransformPV_real_im_eq_zero hsupp (hu.of_le (by simp)))
  rw [hzero] at hd
  exact hd.unique (hasDerivAt_const s (0 : ℝ))

end HilbertMultiplier

/-! ### Section 4: Unconditional Base and Sharpness Witnesses -/

section Witnesses

/-- Concrete Schwartz witness showing `rieszNegOrder 2 u 0 = -(Δ u 0) ≠ 0`. -/
private theorem rieszNegOrder_two_witness :
    ∃ u : 𝓢(ℝ, ℂ), rieszNegOrder 2 u 0 = -((Δ u) 0) ∧ rieszNegOrder 2 u 0 ≠ 0 := by
  let f : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * Real.smoothTransition (2 - x ^ 2)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) fun x hx ↦ by
      have : 0 < 2 - x ^ 2 := by
        by_contra hle; push Not at hle
        exact Function.mem_support.mp hx (by simp [f, Real.smoothTransition.zero_of_nonpos hle])
      exact ⟨by nlinarith, by nlinarith⟩
  have hf_smooth : ContDiff ℝ ∞ f :=
    (contDiff_const.sub (contDiff_id.pow 2)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
  let u : 𝓢(ℝ, ℂ) := (hf_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf_smooth)
  have heq : (u : ℝ → ℂ) =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x
      ⟨hx1, hx2⟩
    have htr : Real.smoothTransition (2 - x ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by nlinarith)
    change (((1 - x ^ 2) * Real.smoothTransition (2 - x ^ 2) : ℝ) : ℂ) = 1 - (x : ℂ) ^ 2
    rw [htr, mul_one]; push_cast; ring
  have hpoly : iteratedDeriv 2 (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) ^ 2) 0 = -2 := by
    have h1 : deriv (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) ^ 2) = fun x : ℝ ↦ -2 * (x : ℂ) := by
      ext x
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ) ^ 1 * 1) x :=
        (hasDerivAt_id x).ofReal_comp.pow 2
      have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ) ^ 2) (-2 * (x : ℂ)) x :=
        ((hasDerivAt_const x (1 : ℂ)).sub hd1).congr_deriv (by ring)
      exact hd.deriv
    have h2 : deriv (fun x : ℝ ↦ -2 * (x : ℂ)) 0 = -2 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-2 : ℂ)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
  have hlap : (Δ u) 0 = -2 := by
    rw [SchwartzMap.laplacian_apply, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
      heq.iteratedDeriv_eq 2, hpoly]
  refine ⟨u, rieszNegOrder_two_eq_neg_laplacian u 0, ?_⟩
  rw [rieszNegOrder_two_eq_neg_laplacian, hlap]
  norm_num

/-- Non-vacuity witness for order `α = 1`: there exists `u ∈ C^∞_c(ℝ, ℂ)` and `s ∈ ℝ` with
`rieszNegOrder 1 u s ≠ 0`, deduced from `Complex.hilbertTransformPV` via the mean value theorem. -/
theorem exists_rieszNegOrder_one_ne_zero :
    ∃ u : ℝ → ℂ, HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧ ∃ s : ℝ, rieszNegOrder 1 u s ≠ 0 := by
  let f : ℝ → ℝ := fun x ↦ Real.smoothTransition (2 - x ^ 2)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) fun x hx ↦ by
      have : 0 < 2 - x ^ 2 := by
        by_contra hle; push Not at hle
        exact Function.mem_support.mp hx (Real.smoothTransition.zero_of_nonpos hle)
      exact ⟨by nlinarith, by nlinarith⟩
  have hf_smooth : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  let u : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hu_supp : HasCompactSupport u := hf_supp.comp_left Complex.ofReal_zero
  have hu_smooth : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hf_smooth
  have hu_even : Function.Even u := fun _ ↦ by simp [u, f]
  have h0_eq : Complex.hilbertTransformPV u 0 = 0 := by
    have h := Complex.hilbertTransformPV_even_neg hu_supp (hu_smooth.of_le (by simp)) hu_even 0
    rw [neg_zero] at h
    have h2 : (2 : ℂ) * Complex.hilbertTransformPV u 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hre_pos : 0 < (Complex.hilbertTransformPV u 1).re := by
    refine Complex.hilbertTransformPV_re_pos_of_even_antitone hf_supp
      (hf_smooth.of_le (by simp)) (fun _ ↦ by simp [f])
      (fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦
        Real.smoothTransition.monotone (by nlinarith)) ?_ one_pos
    have h1 : f 0 = 1 := by
      simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    linarith
  have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (Complex.hilbertTransformPV u x).re)
    (fun x : ℝ ↦ (rieszNegOrder 1 u x).re) (a := (0 : ℝ)) (b := 1) zero_lt_one
    (fun x _ ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_hilbertTransformPV hu_supp hu_smooth x)).continuousAt.continuousWithinAt)
    (fun x _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_hilbertTransformPV hu_supp hu_smooth x))
  obtain ⟨s, _, hs⟩ := hmvt
  rw [h0_eq, Complex.zero_re, sub_zero, sub_zero, div_one] at hs
  refine ⟨u, hu_supp, hu_smooth, s, fun hzero ↦ ?_⟩
  rw [hzero, Complex.zero_re] at hs
  exact hre_pos.ne' hs.symm

/-- Non-locality contrast witness: there exists `u ∈ C^∞_c(ℝ, ℂ)` vanishing identically on
`[-1, 1]` (so the local operator `rieszNegOrder 2 u 0 = 0`) for which `rieszNegOrder 1 u 0 ≠ 0`
(specifically `(rieszNegOrder 1 u 0).re < 0`). -/
private theorem rieszNegOrder_one_nonlocal_witness :
    ∃ u : ℝ → ℂ, HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, u x = 0) ∧ rieszNegOrder 2 u 0 = 0 ∧
      (rieszNegOrder 1 u 0).re < 0 ∧ rieszNegOrder 1 u 0 ≠ 0 := by
  let f : ℝ → ℝ := fun x ↦ Real.smoothTransition (1 - x ^ 2)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun x hx ↦ by
      have : 0 < 1 - x ^ 2 := by
        by_contra hle; push Not at hle
        exact Function.mem_support.mp hx (Real.smoothTransition.zero_of_nonpos hle)
      exact ⟨by nlinarith, by nlinarith⟩
  have hf_smooth : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  let u : ℝ → ℂ := fun x ↦ (f (x - 2) : ℂ)
  have hu_supp : HasCompactSupport u :=
    (hf_supp.comp_homeomorph (Homeomorph.subRight (2 : ℝ))).comp_left Complex.ofReal_zero
  have hu_smooth : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp (hf_smooth.comp (contDiff_id.sub contDiff_const))
  have hu_vanish : ∀ x : ℝ, x ≤ 1 → u x = 0 := fun x hx ↦ by
    have hle : 1 - (x - 2) ^ 2 ≤ 0 := by nlinarith
    simp [u, f, Real.smoothTransition.zero_of_nonpos hle]
  have hu_nhds : u =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds one_pos] with x hx
    exact hu_vanish x (mem_Iio.mp hx).le
  have h2_zero : rieszNegOrder 2 u 0 = 0 := by
    rw [show (2 : ℝ) = ((2 * 1 : ℕ) : ℝ) by norm_num,
      rieszNegOrder_two_mul_eq_iterate_laplacian_of_hasCompactSupport hu_supp hu_smooth 1 0,
      Function.iterate_one, (InnerProductSpace.laplacian_congr_nhds hu_nhds).eq_of_nhds]
    simp
  let F : ℝ → ℝ → ℂ := fun s s' ↦ u s' / ((s - s' : ℝ) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun s s' ↦ -(u s' / ((s - s' : ℝ) : ℂ) ^ 2)
  have hH_eq : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      Complex.hilbertTransformPV u s = (π : ℂ)⁻¹ * ∫ s' : ℝ, F s s' := fun s ⟨hs1, _⟩ ↦ by
    rw [Complex.hilbertTransformPV_def]
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (π : ℂ)⁻¹ * ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, u s' / ((s - s' : ℝ) : ℂ) =
          (π : ℂ)⁻¹ * ∫ s' : ℝ, F s s' := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with δ ⟨_, hδ2⟩
      congr 1
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s' hs' ↦ ?_
      have hlt : |s - s'| < δ := lt_of_not_ge (by simpa using hs')
      have hs'1 : s' ≤ 1 := by
        have := (abs_lt.mp hlt).1
        linarith
      simp [hu_vanish s' hs'1]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq
  have hU_int : Integrable u := (hu_supp.toSchwartzMap hu_smooth).integrable
  have hF_meas : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2), AEStronglyMeasurable (F s) volume := by
    intro s hs
    have hcont : Continuous (F s) := by
      refine continuous_iff_continuousAt.mpr fun s' ↦ ?_
      rcases lt_or_ge s' (3 / 4) with hs' | hs'
      · have hev : (fun _ : ℝ ↦ (0 : ℂ)) =ᶠ[𝓝 s'] F s := by
          filter_upwards [Iio_mem_nhds (by linarith : s' < 1)] with y hy
          simp [F, hu_vanish y (mem_Iio.mp hy).le]
        exact continuousAt_const.congr hev
      · have hne : (s - s' : ℝ) ≠ 0 := by linarith [hs.2]
        exact (hu_smooth.continuous.continuousAt).div
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub continuousAt_id))
          (Complex.ofReal_ne_zero.mpr hne)
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    refine hU_int.norm.mono (hF_meas 0 ⟨by norm_num, by norm_num⟩) (ae_of_all _ fun s' ↦ ?_)
    rcases le_or_gt s' 1 with hs' | hs'
    · simp [F, hu_vanish s' hs']
    · have hden : ‖((0 - s' : ℝ) : ℂ)‖ = s' := by
        rw [zero_sub, Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      have hne : ‖F 0 s'‖ = ‖u s'‖ / s' := by dsimp only [F]; rw [norm_div, hden]
      rw [hne, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_le_self (norm_nonneg _) (by linarith)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hcont : Continuous (F' 0) := by
      refine continuous_iff_continuousAt.mpr fun s' ↦ ?_
      rcases lt_or_ge s' (3 / 4) with hs' | hs'
      · have hev : (fun _ : ℝ ↦ (0 : ℂ)) =ᶠ[𝓝 s'] F' 0 := by
          filter_upwards [Iio_mem_nhds (by linarith : s' < 1)] with y hy
          simp [F', hu_vanish y (mem_Iio.mp hy).le]
        exact continuousAt_const.congr hev
      · have hne : (0 - s' : ℝ) ≠ 0 := by linarith
        exact ((hu_smooth.continuous.continuousAt).div
          ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.sub continuousAt_id)).pow 2)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hne))).neg
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ s' ∂volume, ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ‖F' s s'‖ ≤ 4 * ‖u s'‖ := by
    refine ae_of_all _ fun s' s ⟨_, hs2⟩ ↦ ?_
    rcases le_or_gt s' 1 with hs' | hs'
    · simp [F', hu_vanish s' hs']
    · have hgt : 1 / 2 < |s - s'| := by rw [abs_of_neg (by linarith)]; linarith
      simp only [F', u, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc |f (s' - 2)| / |s - s'| ^ 2 ≤ |f (s' - 2)| / (1 / 2) ^ 2 := by gcongr
        _ = 4 * |f (s' - 2)| := by ring
  have h_diff : ∀ᵐ s' ∂volume, ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (F · s') (F' s s') s := by
    refine ae_of_all _ fun s' s ⟨_, hs2⟩ ↦ ?_
    rcases le_or_gt s' 1 with hs' | hs'
    · have h0 : (fun t : ℝ ↦ F t s') = fun _ ↦ 0 := by ext t; simp [F, hu_vanish s' hs']
      rw [h0]
      simpa [F', hu_vanish s' hs'] using hasDerivAt_const s (0 : ℂ)
    · have hne : ((s - s' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hsub : HasDerivAt (fun t : ℝ ↦ ((t - s' : ℝ) : ℂ)) 1 s := by
        simpa using ((hasDerivAt_id s).sub_const s').ofReal_comp
      exact ((hsub.inv hne).const_mul (u s')).congr_deriv (by simp [F']; ring)
  have hF_meas_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact hF_meas s hs
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
    hF_meas_nhds hF_int hF'_meas h_bound (hU_int.norm.const_mul 4) h_diff)
  have hderiv_H : HasDerivAt (Complex.hilbertTransformPV u)
      ((π : ℂ)⁻¹ * ∫ s' : ℝ, F' 0 s') 0 := by
    have h1 := hderiv_int.2.const_mul (π : ℂ)⁻¹
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact hH_eq s hs
  have hriesz_eq : rieszNegOrder 1 u 0 = (π : ℂ)⁻¹ * ∫ s' : ℝ, F' 0 s' :=
    (hasDerivAt_hilbertTransformPV hu_supp hu_smooth 0).unique hderiv_H
  have hre_neg : (rieszNegOrder 1 u 0).re < 0 := by
    let g : ℝ → ℝ := fun s' ↦ f (s' - 2) / s' ^ 2
    have hg_cont : Continuous g := by
      refine continuous_iff_continuousAt.mpr fun s' ↦ ?_
      rcases lt_or_ge s' (3 / 4) with hs' | hs'
      · have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 s'] g := by
          filter_upwards [Iio_mem_nhds (by linarith : s' < 1)] with y (hy : y < 1)
          have hle : 1 - (y - 2) ^ 2 ≤ 0 := by nlinarith
          simp [g, f, Real.smoothTransition.zero_of_nonpos hle]
        exact continuousAt_const.congr hev
      · exact ((hf_smooth.continuous.comp (continuous_id.sub continuous_const)).continuousAt).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 (by linarith))
    have hg_nonneg : ∀ s' : ℝ, 0 ≤ g s' := fun s' ↦
      div_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg s')
    have hg_int : Integrable g volume := by
      refine (hderiv_int.1.re).neg.congr (ae_of_all _ fun s' ↦ ?_)
      simp only [Pi.neg_apply, RCLike.re_to_complex, F', u, zero_sub, neg_sq, Complex.neg_re,
        ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, g, neg_neg]
    have hg_pos : 0 < ∫ s' : ℝ, g s' := by
      refine (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr ?_
      have hg2 : g 2 = 1 / 4 := by
        have htr : Real.smoothTransition (1 - ((2 : ℝ) - 2) ^ 2) = 1 :=
          Real.smoothTransition.one_of_one_le (by norm_num)
        simp only [g, f, htr]; norm_num
      have hopen : IsOpen (Function.support g) :=
        isOpen_ne_fun hg_cont continuous_const
      refine hopen.measure_pos volume ⟨2, ?_⟩
      rw [Function.mem_support, hg2]; norm_num
    have hF'_re : (∫ s' : ℝ, F' 0 s').re = -∫ s' : ℝ, g s' := by
      have hg_neg_int : Integrable (fun s' : ℝ ↦ -g s') volume := hg_int.neg
      have hcast : (∫ s' : ℝ, F' 0 s') = ((-∫ s' : ℝ, g s' : ℝ) : ℂ) := by
        rw [← integral_neg]
        change ∫ s' : ℝ, F' 0 s' = Complex.ofRealCLM (∫ s' : ℝ, -g s')
        rw [← Complex.ofRealCLM.integral_comp_comm hg_neg_int]
        refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
        simp only [Complex.ofRealCLM_apply, F', u, g, zero_sub, Complex.ofReal_neg, neg_sq]
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hriesz_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hF'_re]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr Real.pi_pos) (neg_lt_zero.mpr hg_pos)
  refine ⟨u, hu_supp, hu_smooth, fun x hx ↦ hu_vanish x hx.2, h2_zero, hre_neg, fun h0 ↦ ?_⟩
  rw [h0, Complex.zero_re] at hre_neg
  exact lt_irrefl 0 hre_neg

end Witnesses

end MeasureTheory

end

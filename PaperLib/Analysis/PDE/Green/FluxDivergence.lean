module

public import TauCeti.Analysis.Green.Cycle
public import TauCeti.Analysis.Green.Jordan
public import TauCeti.Analysis.Green.Orientation
public import TauCeti.Analysis.Green.Winding
public import TauCeti.LinearAlgebra.Trace.Complex

import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Convex.Segment
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Planar Vector Calculus, Winding-Weighted Flux–Divergence, and Banach-Valued Green Identities

This module extends `TauCeti.Analysis.Green` with:
1. **Planar vector calculus API**: evaluation, linearity, and Leibniz rules for `circulationFun`,
   `curl`, outward flux 1-form `fluxForm`, raw flux integrand `fluxFun`, and planar divergence
   `planarDiv`, plus the real-trace identity `planarDiv_re_im_eq_trace`.
2. **Winding-weighted flux–divergence theorems**: local, global, finite `ℤ`-weighted family, and
   `Contour.Cycle` flux–divergence identities without Jordan simplicity hypotheses.
3. **Banach-valued planar Green identities**: `vectorCirculationFun` and `vectorCurl` valued in any
   real Banach space `F` (`[CompleteSpace F]`, without finite-dimensionality or separability),
   proved via `SeparatingDual ℝ F` and direct Bochner integrability bounds.

## Main declarations

- `PaperLib.Green.circulationFun_apply`, `PaperLib.Green.curl_apply`,
  `PaperLib.Green.curl_mul_left`
- `PaperLib.Green.fluxForm`, `PaperLib.Green.fluxFun`, `PaperLib.Green.planarDiv`,
  `PaperLib.Green.planarDiv_mul_left`, `PaperLib.Green.planarDiv_re_im_eq_trace`
- `PaperLib.Green.green_ac_flux_winding`, `PaperLib.Green.green_ac_flux_global`,
  `PaperLib.Green.green_ac_flux_winding_sum`, `PaperLib.Contour.Cycle.green_flux_winding`
- `PaperLib.Green.vectorCirculationFun`, `PaperLib.Green.vectorCurl`,
  `PaperLib.ContinuousLinearMap.comp_vectorCirculationFun`,
  `PaperLib.ContinuousLinearMap.comp_vectorCirculationFun_real`,
  `PaperLib.ContinuousLinearMap.apply_vectorCurl`,
  `PaperLib.Green.green_ac_winding_banach`, `PaperLib.Green.green_ac_banach`,
  `PaperLib.Green.green_ac_jordan_banach`, `PaperLib.Green.green_ac_winding_sum_banach`,
  `PaperLib.Contour.Cycle.green_winding_banach`
- `PaperLib.Green.planarDiv_radial`, `PaperLib.Green.planarDiv_rotational`,
  `PaperLib.Green.vectorCurl_conj`, `PaperLib.Green.integral_fluxFun_radial_circleMap`,
  `PaperLib.Green.integral_fluxFun_rotational_circleMap`,
  `PaperLib.Green.integral_vectorCirculationFun_conj_circleMap`

## References

* Michael I. Tribelsky, Boris Y. Rubinstein, *Nature of the Poynting Vector Field Singularities
  in Resonant Light Scattering by Nanoparticles*, arXiv:2205.03482 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric TauCeti TauCeti.Green
open scoped Topology InnerProductSpace

namespace PaperLib

namespace Green
/-! ### Part 1: Algebraic and Leibniz calculus for `circulationFun`, `curl`, `fluxForm`, `fluxFun`,
and `planarDiv` -/
section CirculationAndCurl

/-- Evaluation formula for `circulationFun`. -/
@[simp, grind =]
theorem circulationFun_apply (P Q : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    circulationFun P Q γ t = P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im := by
  rw [circulationFun_eq_oneForm, oneForm_apply]

/-- The circulation integrand of the zero planar vector field vanishes identically. -/
@[simp]
theorem circulationFun_zero (γ : ℝ → ℂ) : circulationFun 0 0 γ = 0 := by ext t; simp

/-- Pointwise additivity of the planar circulation integrand in the vector field components. -/
theorem circulationFun_add (P₁ Q₁ P₂ Q₂ : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    circulationFun (P₁ + P₂) (Q₁ + Q₂) γ t =
      circulationFun P₁ Q₁ γ t + circulationFun P₂ Q₂ γ t := by
  simp only [circulationFun_apply, Pi.add_apply]; ring

/-- Pointwise subtraction of the planar circulation integrand in the vector field components. -/
theorem circulationFun_sub (P₁ Q₁ P₂ Q₂ : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    circulationFun (P₁ - P₂) (Q₁ - Q₂) γ t =
      circulationFun P₁ Q₁ γ t - circulationFun P₂ Q₂ γ t := by
  simp only [circulationFun_apply, Pi.sub_apply]; ring

/-- Pointwise negation of the planar circulation integrand in the vector field components. -/
theorem circulationFun_neg (P Q : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    circulationFun (-P) (-Q) γ t = -circulationFun P Q γ t := by
  simp only [circulationFun_apply, Pi.neg_apply]; ring

/-- Scalar homogeneity of the planar circulation integrand under constant real scaling. -/
theorem circulationFun_const_mul (c : ℝ) (P Q : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    circulationFun (fun z ↦ c * P z) (fun z ↦ c * Q z) γ t = c * circulationFun P Q γ t := by
  simp only [circulationFun_apply]; ring

/-- Evaluation formula for `curl`. -/
@[simp, grind =]
theorem curl_apply (P Q : ℂ → ℝ) (z : ℂ) : curl P Q z = fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I :=
  rfl

/-- The planar curl of the zero vector field vanishes everywhere. -/
@[simp]
theorem curl_zero : curl 0 0 = 0 := by ext z; simp

/-- Unconditional negation law for planar curl under negated field components. -/
theorem curl_neg (P Q : ℂ → ℝ) (z : ℂ) : curl (-P) (-Q) z = -curl P Q z := by
  simp only [curl_apply, fderiv_neg, neg_apply]; ring

/-- Linearity of planar curl under addition for real-differentiable field components at `z`. -/
theorem curl_add {P₁ Q₁ P₂ Q₂ : ℂ → ℝ} {z : ℂ}
    (hP₁ : DifferentiableAt ℝ P₁ z) (hQ₁ : DifferentiableAt ℝ Q₁ z)
    (hP₂ : DifferentiableAt ℝ P₂ z) (hQ₂ : DifferentiableAt ℝ Q₂ z) :
    curl (P₁ + P₂) (Q₁ + Q₂) z = curl P₁ Q₁ z + curl P₂ Q₂ z := by
  simp only [curl_apply, fderiv_add hQ₁ hQ₂, fderiv_add hP₁ hP₂, add_apply]; ring

/-- Linearity of planar curl under subtraction for real-differentiable field components at `z`. -/
theorem curl_sub {P₁ Q₁ P₂ Q₂ : ℂ → ℝ} {z : ℂ}
    (hP₁ : DifferentiableAt ℝ P₁ z) (hQ₁ : DifferentiableAt ℝ Q₁ z)
    (hP₂ : DifferentiableAt ℝ P₂ z) (hQ₂ : DifferentiableAt ℝ Q₂ z) :
    curl (P₁ - P₂) (Q₁ - Q₂) z = curl P₁ Q₁ z - curl P₂ Q₂ z := by
  simp only [curl_apply, fderiv_sub hQ₁ hQ₂, fderiv_sub hP₁ hP₂, sub_apply]; ring

/-- Constant-scalar homogeneity of planar curl for real-differentiable field components at `z`. -/
theorem curl_const_mul (c : ℝ) {P Q : ℂ → ℝ} {z : ℂ}
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z) :
    curl (fun w ↦ c * P w) (fun w ↦ c * Q w) z = c * curl P Q z := by
  have hcP := (hP.hasFDerivAt.const_mul c).fderiv
  have hcQ := (hQ.hasFDerivAt.const_mul c).fderiv
  simp only [curl_apply, hcP, hcQ, smul_apply, smul_eq_mul]; ring

/-- Scalar-multiplier Leibniz rule for planar curl (`∂ₓφ Q - ∂ᵧφ P` cross-term). -/
theorem curl_mul_left {φ P Q : ℂ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z) :
    curl (fun w ↦ φ w * P w) (fun w ↦ φ w * Q w) z =
      φ z * curl P Q z + (fderiv ℝ φ z 1 * Q z - fderiv ℝ φ z Complex.I * P z) := by
  have hφP : fderiv ℝ (fun w ↦ φ w * P w) z = φ z • fderiv ℝ P z + P z • fderiv ℝ φ z :=
    (hφ.hasFDerivAt.mul hP.hasFDerivAt).fderiv
  have hφQ : fderiv ℝ (fun w ↦ φ w * Q w) z = φ z • fderiv ℝ Q z + Q z • fderiv ℝ φ z :=
    (hφ.hasFDerivAt.mul hQ.hasFDerivAt).fderiv
  simp only [curl_apply, hφP, hφQ, add_apply, smul_apply, smul_eq_mul]; ring

end CirculationAndCurl

section FluxAndDivergence

/-- The outward planar flux 1-form `X dy - Y dx` on the positively oriented complex plane `ℂ`. -/
def fluxForm (X Y : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ := oneForm (fun w ↦ -Y w) X z

/-- Defining formula for `fluxForm`. -/
theorem fluxForm_def (X Y : ℂ → ℝ) (z : ℂ) : fluxForm X Y z = oneForm (fun w ↦ -Y w) X z := by rfl

/-- Evaluation formula for `fluxForm`. -/
@[simp, grind =]
theorem fluxForm_apply (X Y : ℂ → ℝ) (z v : ℂ) : fluxForm X Y z v = X z * v.im - Y z * v.re := by
  rw [fluxForm_def, oneForm_apply]; ring

/-- The outward flux 1-form equals the real inner product with `-I * v`. -/
theorem fluxForm_eq_inner (X Y : ℂ → ℝ) (z v : ℂ) :
    fluxForm X Y z v = ⟪(⟨X z, Y z⟩ : ℂ), -Complex.I * v⟫_ℝ := by
  rw [fluxForm_def, oneForm_flux_eq_inner]

/-- The raw outward planar flux integrand `X(γ t) y'(t) - Y(γ t) x'(t)` along `γ : ℝ → ℂ`. -/
def fluxFun (X Y : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re

/-- Evaluation formula for `fluxFun`. -/
@[simp, grind =]
theorem fluxFun_apply (X Y : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    fluxFun X Y γ t = X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re := by rfl

/-- The outward flux integrand of `(X, Y)` is the circulation integrand of `(-Y, X)`. -/
theorem fluxFun_eq_circulationFun (X Y : ℂ → ℝ) (γ : ℝ → ℂ) :
    fluxFun X Y γ = circulationFun (fun z ↦ -Y z) X γ := by
  ext t; rw [fluxFun_apply, circulationFun_apply]; ring

/-- The raw outward flux integrand evaluates `fluxForm X Y` on the velocity `deriv γ t`. -/
theorem fluxFun_eq_fluxForm (X Y : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    fluxFun X Y γ t = fluxForm X Y (γ t) (deriv γ t) := by rw [fluxFun_apply, fluxForm_apply]

/-- The raw outward flux integrand equals the real inner product with `-I * deriv γ t`. -/
theorem fluxFun_eq_inner (X Y : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    fluxFun X Y γ t = ⟪(⟨X (γ t), Y (γ t)⟩ : ℂ), -Complex.I * deriv γ t⟫_ℝ := by
  rw [fluxFun_eq_fluxForm, fluxForm_eq_inner]

/-- The outward flux integrand of the zero vector field vanishes identically. -/
@[simp]
theorem fluxFun_zero (γ : ℝ → ℂ) : fluxFun 0 0 γ = 0 := by ext t; simp

/-- Pointwise additivity of the outward flux integrand in the vector field components. -/
theorem fluxFun_add (X₁ Y₁ X₂ Y₂ : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    fluxFun (X₁ + X₂) (Y₁ + Y₂) γ t = fluxFun X₁ Y₁ γ t + fluxFun X₂ Y₂ γ t := by
  simp only [fluxFun_apply, Pi.add_apply]; ring

/-- Pointwise subtraction of the outward flux integrand in the vector field components. -/
theorem fluxFun_sub (X₁ Y₁ X₂ Y₂ : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    fluxFun (X₁ - X₂) (Y₁ - Y₂) γ t = fluxFun X₁ Y₁ γ t - fluxFun X₂ Y₂ γ t := by
  simp only [fluxFun_apply, Pi.sub_apply]; ring

/-- Pointwise negation of the outward flux integrand in the vector field components. -/
theorem fluxFun_neg (X Y : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    fluxFun (-X) (-Y) γ t = -fluxFun X Y γ t := by
  simp only [fluxFun_apply, Pi.neg_apply]; ring

/-- Scalar homogeneity of the outward flux integrand under constant real scaling. -/
theorem fluxFun_const_mul (c : ℝ) (X Y : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    fluxFun (fun z ↦ c * X z) (fun z ↦ c * Y z) γ t = c * fluxFun X Y γ t := by
  simp only [fluxFun_apply]; ring

/-- Planar divergence `∂ₓX + ∂ᵧY` in the positive real basis `(1, Complex.I)` of `ℂ`. -/
def planarDiv (X Y : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I

/-- Evaluation formula for `planarDiv`. -/
@[simp, grind =]
theorem planarDiv_apply (X Y : ℂ → ℝ) (z : ℂ) :
    planarDiv X Y z = fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I := by rfl

/-- Unconditional duality `planarDiv X Y = curl (-Y) X` without differentiability guards. -/
theorem planarDiv_eq_curl (X Y : ℂ → ℝ) :
    planarDiv X Y = curl (fun z ↦ -Y z) X := by
  ext z
  rw [planarDiv_apply, curl_apply]
  change fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I = fderiv ℝ X z 1 - fderiv ℝ (-Y) z Complex.I
  rw [fderiv_neg, neg_apply, sub_neg_eq_add]

/-- The planar divergence of the zero vector field vanishes everywhere. -/
@[simp]
theorem planarDiv_zero : planarDiv 0 0 = 0 := by ext z; simp

/-- Unconditional negation law for planar divergence. -/
theorem planarDiv_neg (X Y : ℂ → ℝ) (z : ℂ) : planarDiv (-X) (-Y) z = -planarDiv X Y z := by
  simp only [planarDiv_apply, fderiv_neg, neg_apply]; ring

/-- Linearity of planar divergence under addition for real-differentiable components at `z`. -/
theorem planarDiv_add {X₁ Y₁ X₂ Y₂ : ℂ → ℝ} {z : ℂ}
    (hX₁ : DifferentiableAt ℝ X₁ z) (hY₁ : DifferentiableAt ℝ Y₁ z)
    (hX₂ : DifferentiableAt ℝ X₂ z) (hY₂ : DifferentiableAt ℝ Y₂ z) :
    planarDiv (X₁ + X₂) (Y₁ + Y₂) z = planarDiv X₁ Y₁ z + planarDiv X₂ Y₂ z := by
  simp only [planarDiv_apply, fderiv_add hX₁ hX₂, fderiv_add hY₁ hY₂, add_apply]; ring

/-- Linearity of planar divergence under subtraction for real-differentiable components at `z`. -/
theorem planarDiv_sub {X₁ Y₁ X₂ Y₂ : ℂ → ℝ} {z : ℂ}
    (hX₁ : DifferentiableAt ℝ X₁ z) (hY₁ : DifferentiableAt ℝ Y₁ z)
    (hX₂ : DifferentiableAt ℝ X₂ z) (hY₂ : DifferentiableAt ℝ Y₂ z) :
    planarDiv (X₁ - X₂) (Y₁ - Y₂) z = planarDiv X₁ Y₁ z - planarDiv X₂ Y₂ z := by
  simp only [planarDiv_apply, fderiv_sub hX₁ hX₂, fderiv_sub hY₁ hY₂, sub_apply]; ring

/-- Constant-scalar homogeneity of planar divergence for real-differentiable components at `z`. -/
theorem planarDiv_const_mul (c : ℝ) {X Y : ℂ → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z) :
    planarDiv (fun w ↦ c * X w) (fun w ↦ c * Y w) z = c * planarDiv X Y z := by
  have hcX := (hX.hasFDerivAt.const_mul c).fderiv
  have hcY := (hY.hasFDerivAt.const_mul c).fderiv
  simp only [planarDiv_apply, hcX, hcY, smul_apply, smul_eq_mul]; ring

/-- Scalar-multiplier Leibniz rule for planar divergence: `div(φ V) = φ div V + ⟨∇φ, V⟩`. -/
theorem planarDiv_mul_left {φ X Y : ℂ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z) :
    planarDiv (fun w ↦ φ w * X w) (fun w ↦ φ w * Y w) z =
      φ z * planarDiv X Y z + (fderiv ℝ φ z 1 * X z + fderiv ℝ φ z Complex.I * Y z) := by
  have hφX : fderiv ℝ (fun w ↦ φ w * X w) z = φ z • fderiv ℝ X z + X z • fderiv ℝ φ z :=
    (hφ.hasFDerivAt.mul hX.hasFDerivAt).fderiv
  have hφY : fderiv ℝ (fun w ↦ φ w * Y w) z = φ z • fderiv ℝ Y z + Y z • fderiv ℝ φ z :=
    (hφ.hasFDerivAt.mul hY.hasFDerivAt).fderiv
  simp only [planarDiv_apply, hφX, hφY, add_apply, smul_apply, smul_eq_mul]; ring

/-- For real-differentiable `F : ℂ → ℂ`, `planarDiv (Re F) (Im F) z` equals `tr(fderiv ℝ F z)`. -/
theorem planarDiv_re_im_eq_trace {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    planarDiv (fun w ↦ (F w).re) (fun w ↦ (F w).im) z =
      LinearMap.trace ℝ ℂ (fderiv ℝ F z).toLinearMap := by
  have hre : fderiv ℝ (fun w ↦ (F w).re) z = Complex.reCLM.comp (fderiv ℝ F z) :=
    (Complex.reCLM.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun w ↦ (F w).im) z = Complex.imCLM.comp (fderiv ℝ F z) :=
    (Complex.imCLM.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  rw [planarDiv_apply, hre, him, LinearMap.trace_complex_apply]; rfl

end FluxAndDivergence
/-! ### Part 2: General winding-weighted planar flux–divergence theorems -/
section FluxWinding

/-- **Winding-weighted planar flux–divergence theorem** for a closed absolutely continuous curve
with winding number vanishing outside the open `C¹` domain `U`. -/
theorem green_ac_flux_winding {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {X Y : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (fluxFun X Y γ) volume a b ∧
      IntegrableOn (fun z ↦ windingWeight γ a b z * planarDiv X Y z) U ∧
      (∫ t in a..b, fluxFun X Y γ t) =
        ∫ z in U, windingWeight γ a b z * planarDiv X Y z := by
  have h := green_ac_winding hab hγ hclosed hU htrace hY.neg hX hindex
  rwa [← fluxFun_eq_circulationFun, ← planarDiv_eq_curl] at h

/-- **Global winding-weighted planar flux–divergence theorem** for globally `C¹` vector fields
along an arbitrary closed absolutely continuous curve in `ℂ`. -/
theorem green_ac_flux_global {γ : ℝ → ℂ} {a b : ℝ} {X Y : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y) :
    IntervalIntegrable (fluxFun X Y γ) volume a b ∧
      Integrable (fun z ↦ windingWeight γ a b z * planarDiv X Y z) ∧
      (∫ t in a..b, fluxFun X Y γ t) =
        ∫ z : ℂ, windingWeight γ a b z * planarDiv X Y z := by
  have h := green_ac hab hγ hclosed hY.neg hX
  rwa [← fluxFun_eq_circulationFun, ← planarDiv_eq_curl] at h

/-- **Winding-weighted planar flux–divergence theorem for finite `ℤ`-weighted families** of closed
absolutely continuous curves whose total winding number vanishes outside `U`. -/
theorem green_ac_flux_winding_sum {ι : Type*} {s : Finset ι} {γ : ι → ℝ → ℂ}
    {a b : ι → ℝ} {w : ι → ℤ} {U : Set ℂ} {X Y : ℂ → ℝ}
    (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i)) (hU : IsOpen U)
    (htrace : ∀ i ∈ s, γ i '' uIcc (a i) (b i) ⊆ U)
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hindex : ∀ z ∉ U,
      ∑ i ∈ s, (w i : ℂ) * Contour.windingNumber (γ i) (a i) (b i) z = 0) :
    (∀ i ∈ s, IntervalIntegrable (fluxFun X Y (γ i)) volume (a i) (b i)) ∧
      IntegrableOn (fun z ↦
        (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) * planarDiv X Y z) U ∧
      (∑ i ∈ s, (w i : ℝ) * ∫ t in a i..b i, fluxFun X Y (γ i) t) =
        ∫ z in U, (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) *
          planarDiv X Y z := by
  have h := green_ac_winding_sum hab hγ hclosed hU htrace hY.neg hX hindex
  simp_rw [← fluxFun_eq_circulationFun, ← planarDiv_eq_curl] at h
  exact h

end FluxWinding

end Green

/-- **Winding-weighted planar flux–divergence theorem for null-homologous contour cycles** in an
open `C¹` domain `U`. -/
theorem Contour.Cycle.green_flux_winding (C : Contour.Cycle) {U : Set ℂ}
    {X Y : ℂ → ℝ} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hindex : Contour.Cycle.IsNullHomologous C U) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (Green.fluxFun X Y γ) volume γ.a γ.b) ∧
      IntegrableOn (fun z ↦ C.windingWeight z * Green.planarDiv X Y z) U ∧
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, Green.fluxFun X Y γ t) =
        ∫ z in U, C.windingWeight z * Green.planarDiv X Y z := by
  have h := C.green_winding hU htrace hY.neg hX hindex
  simp_rw [← Green.fluxFun_eq_circulationFun, ← Green.planarDiv_eq_curl] at h
  exact h

/-! ### Part 3: Banach-space-valued planar Green identities -/
section BanachCalculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Green

/-- The raw circulation integrand `(deriv γ t).re • P (γ t) + (deriv γ t).im • Q (γ t)` for a
planar vector field `(P, Q)` taking values in a real normed space `F`. -/
def vectorCirculationFun (P Q : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) : F :=
  (deriv γ t).re • P (γ t) + (deriv γ t).im • Q (γ t)

/-- Evaluation formula for `vectorCirculationFun`. -/
@[simp, grind =]
theorem vectorCirculationFun_apply (P Q : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    vectorCirculationFun P Q γ t = (deriv γ t).re • P (γ t) + (deriv γ t).im • Q (γ t) := by rfl

/-- Scalar-valued `vectorCirculationFun` coincides with `circulationFun`. -/
theorem vectorCirculationFun_real_eq (P Q : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    vectorCirculationFun P Q γ t = circulationFun P Q γ t := by
  rw [vectorCirculationFun_apply, circulationFun_apply]; simp only [smul_eq_mul, mul_comm]

/-- Planar curl `fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I` for a field `(P, Q)` valued in `F`. -/
def vectorCurl (P Q : ℂ → F) (z : ℂ) : F := fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I

/-- Evaluation formula for `vectorCurl`. -/
@[simp, grind =]
theorem vectorCurl_apply (P Q : ℂ → F) (z : ℂ) :
    vectorCurl P Q z = fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I := by rfl

/-- Scalar-valued `vectorCurl` coincides with `curl`. -/
theorem vectorCurl_real_eq (P Q : ℂ → ℝ) (z : ℂ) : vectorCurl P Q z = curl P Q z := by rfl

end Green

/-- Continuous real-linear maps commute with `Green.vectorCirculationFun`. -/
theorem ContinuousLinearMap.comp_vectorCirculationFun
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : F →L[ℝ] G) (P Q : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    φ (Green.vectorCirculationFun P Q γ t) =
      Green.vectorCirculationFun (φ ∘ P) (φ ∘ Q) γ t := by
  simp only [Green.vectorCirculationFun_apply, map_add, map_smul, comp_apply]

/-- Applying a continuous linear functional `φ : F →L[ℝ] ℝ` to `Green.vectorCirculationFun P Q γ t`
yields the scalar `circulationFun (φ ∘ P) (φ ∘ Q) γ t`. -/
theorem ContinuousLinearMap.comp_vectorCirculationFun_real
    (φ : F →L[ℝ] ℝ) (P Q : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    φ (Green.vectorCirculationFun P Q γ t) = circulationFun (φ ∘ P) (φ ∘ Q) γ t := by
  rw [PaperLib.ContinuousLinearMap.comp_vectorCirculationFun, Green.vectorCirculationFun_real_eq]

/-- Continuous real-linear maps commute with `Green.vectorCurl` at points where `P` and `Q` are
real-differentiable. -/
theorem ContinuousLinearMap.apply_vectorCurl
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : F →L[ℝ] G) {P Q : ℂ → F} {z : ℂ}
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z) :
    φ (Green.vectorCurl P Q z) = Green.vectorCurl (φ ∘ P) (φ ∘ Q) z := by
  have hφP := (φ.hasFDerivAt.comp z hP.hasFDerivAt).fderiv
  have hφQ := (φ.hasFDerivAt.comp z hQ.hasFDerivAt).fderiv
  simp only [Green.vectorCurl_apply, map_sub, hφP, hφQ, ContinuousLinearMap.comp_apply]

namespace Green

private lemma intervalIntegrable_vectorCirculationFun
    {γ : ℝ → ℂ} {a b : ℝ} {P Q : ℂ → F}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hP : ContinuousOn P (γ '' uIcc a b)) (hQ : ContinuousOn Q (γ '' uIcc a b)) :
    IntervalIntegrable (vectorCirculationFun P Q γ) volume a b := by
  have hd := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hr : IntervalIntegrable (fun t ↦ (deriv γ t).re) volume a b :=
    ⟨Complex.reCLM.integrable_comp hd.1, Complex.reCLM.integrable_comp hd.2⟩
  have hi : IntervalIntegrable (fun t ↦ (deriv γ t).im) volume a b :=
    ⟨Complex.imCLM.integrable_comp hd.1, Complex.imCLM.integrable_comp hd.2⟩
  exact (hr.smul_continuousOn (hP.comp hγ.continuousOn (mapsTo_image _ _))).add
    (hi.smul_continuousOn (hQ.comp hγ.continuousOn (mapsTo_image _ _)))

private lemma continuousOn_vectorCurl {U : Set ℂ} {P Q : ℂ → F}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    ContinuousOn (vectorCurl P Q) U := by
  have hfQ : ContinuousOn (fderiv ℝ Q) U :=
    (hQ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  have hfP : ContinuousOn (fderiv ℝ P) U :=
    (hP.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen hU hz).symm
  exact ((ContinuousLinearMap.apply ℝ F 1).continuous.comp_continuousOn hfQ).sub
    ((ContinuousLinearMap.apply ℝ F Complex.I).continuous.comp_continuousOn hfP)

private lemma integrableOn_sum_windingWeight_smul_vectorCurl
    {ι : Type*} {s : Finset ι} {γ : ι → ℝ → ℂ} {a b : ι → ℝ} {w : ι → ℤ} {U : Set ℂ}
    {P Q : ℂ → F}
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i)) (hU : IsOpen U)
    (htrace : ∀ i ∈ s, γ i '' uIcc (a i) (b i) ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hindex : ∀ z ∉ U, ∑ i ∈ s, (w i : ℂ) * Contour.windingNumber (γ i) (a i) (b i) z = 0) :
    IntegrableOn (fun z ↦ (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) •
      vectorCurl P Q z) U := by
  let W : ℂ → ℝ := fun z ↦ ∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z
  have hK : IsCompact (tsupport W) := hasCompactSupport_sum_windingWeight hγ hclosed
  have hKU : tsupport W ⊆ U := tsupport_sum_windingWeight_subset hγ hclosed htrace hindex
  have hW : IntegrableOn W U := (integrable_sum_windingWeight hγ hclosed).integrableOn
  have hcont : ContinuousOn (vectorCurl P Q) U := continuousOn_vectorCurl hU hP hQ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKU)
  have hmeas : AEStronglyMeasurable (fun z ↦ W z • vectorCurl P Q z) (volume.restrict U) :=
    hW.aestronglyMeasurable.smul (hcont.aestronglyMeasurable hU.measurableSet)
  refine (hW.norm.mul_const C).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hzW : W z = 0
  · simp [W, hzW]
  · simp only [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC z (subset_tsupport W hzW)) (norm_nonneg _)

end Green

end BanachCalculus

section BanachGreen

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

namespace Green

/-- **Banach-valued Green's theorem for finite `ℤ`-weighted families** in any real Banach space `F`
(no finite-dimensionality or separability assumed). -/
theorem green_ac_winding_sum_banach
    {ι : Type*} {s : Finset ι} {γ : ι → ℝ → ℂ} {a b : ι → ℝ} {w : ι → ℤ} {U : Set ℂ}
    {P Q : ℂ → F}
    (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i)) (hU : IsOpen U)
    (htrace : ∀ i ∈ s, γ i '' uIcc (a i) (b i) ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hindex : ∀ z ∉ U, ∑ i ∈ s, (w i : ℂ) * Contour.windingNumber (γ i) (a i) (b i) z = 0) :
    (∀ i ∈ s, IntervalIntegrable (vectorCirculationFun P Q (γ i)) volume (a i) (b i)) ∧
      IntegrableOn (fun z ↦
        (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) • vectorCurl P Q z) U ∧
      (∑ i ∈ s, (w i : ℝ) • ∫ t in a i..b i, vectorCirculationFun P Q (γ i) t) =
        ∫ z in U, (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) •
          vectorCurl P Q z := by
  have hbnd : ∀ i ∈ s, IntervalIntegrable (vectorCirculationFun P Q (γ i)) volume (a i) (b i) :=
    fun i hi ↦ intervalIntegrable_vectorCirculationFun (hγ i hi)
      (hP.continuousOn.mono (htrace i hi)) (hQ.continuousOn.mono (htrace i hi))
  have harea : IntegrableOn (fun z ↦
      (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) • vectorCurl P Q z) U :=
    integrableOn_sum_windingWeight_smul_vectorCurl hγ hclosed hU htrace hP hQ hindex
  refine ⟨hbnd, harea, (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_⟩
  rw [map_sum, ← φ.integral_comp_comm harea]
  have hscal := (green_ac_winding_sum hab hγ hclosed hU htrace
    (φ.contDiff.comp_contDiffOn hP) (φ.contDiff.comp_contDiffOn hQ) hindex).2.2
  have hlhs : (∑ x ∈ s, φ ((w x : ℝ) • ∫ t in a x..b x, vectorCirculationFun P Q (γ x) t)) =
      ∑ i ∈ s, (w i : ℝ) * ∫ t in a i..b i, circulationFun (φ ∘ P) (φ ∘ Q) (γ i) t := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [φ.map_smul, smul_eq_mul, ← φ.intervalIntegral_comp_comm (hbnd i hi)]
    simp_rw [PaperLib.ContinuousLinearMap.comp_vectorCirculationFun_real]
  have hrhs : (∫ z in U, φ ((∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) •
        vectorCurl P Q z)) =
      ∫ z in U, (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) *
        curl (φ ∘ P) (φ ∘ Q) z := by
    refine setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
    have hdP := (((hP z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    have hdQ := (((hQ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
    change φ ((∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) • vectorCurl P Q z) = _
    rw [φ.map_smul, smul_eq_mul, PaperLib.ContinuousLinearMap.apply_vectorCurl φ hdP hdQ,
      vectorCurl_real_eq]
  rw [hlhs, hrhs]
  exact hscal

/-- **Banach-valued winding-weighted Green's theorem** for a closed absolutely continuous curve
whose winding number vanishes outside an open `C¹` domain `U` of `P, Q : ℂ → F`. -/
theorem green_ac_winding_banach {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {P Q : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (vectorCirculationFun P Q γ) volume a b ∧
      IntegrableOn (fun z ↦ windingWeight γ a b z • vectorCurl P Q z) U ∧
      (∫ t in a..b, vectorCirculationFun P Q γ t) =
        ∫ z in U, windingWeight γ a b z • vectorCurl P Q z := by
  have h := green_ac_winding_sum_banach (s := {()}) (γ := fun _ : Unit ↦ γ)
    (a := fun _ ↦ a) (b := fun _ ↦ b) (w := fun _ ↦ (1 : ℤ))
    (fun _ _ ↦ hab) (fun _ _ ↦ hγ) (fun _ _ ↦ hclosed) hU
    (fun _ _ ↦ htrace) hP hQ (fun z hz ↦ by simpa using hindex z hz)
  simpa only [Finset.sum_singleton, Int.cast_one, one_mul, one_smul, Finset.mem_singleton,
    forall_eq, forall_const, true_implies] using h

/-- **Global Banach-valued Green's theorem** for globally `C¹` fields `P, Q : ℂ → F` along any
closed absolutely continuous curve in `ℂ`. -/
theorem green_ac_banach {γ : ℝ → ℂ} {a b : ℝ} {P Q : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    IntervalIntegrable (vectorCirculationFun P Q γ) volume a b ∧
      Integrable (fun z ↦ windingWeight γ a b z • vectorCurl P Q z) ∧
      (∫ t in a..b, vectorCirculationFun P Q γ t) =
        ∫ z : ℂ, windingWeight γ a b z • vectorCurl P Q z := by
  simpa only [IntegrableOn, Measure.restrict_univ, setIntegral_univ] using
    green_ac_winding_banach hab hγ hclosed isOpen_univ (subset_univ _)
      hP.contDiffOn hQ.contDiffOn (fun z hz ↦ False.elim (hz (mem_univ z)))

/-- **Banach-valued Jordan–Green theorem** for a simple closed absolutely continuous curve over
`filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` with orientation sign `Contour.jordanSign γ a b`. -/
theorem green_ac_jordan_banach {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {P Q : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    IntervalIntegrable (vectorCirculationFun P Q γ) volume a b ∧
      IntegrableOn (vectorCurl P Q) (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ t in a..b, vectorCirculationFun P Q γ t) =
        (Contour.jordanSign γ a b : ℝ) •
          ∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), vectorCurl P Q z := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let σ : ℝ := Contour.jordanSign γ a b
  have hD : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hzero (z) (hz : z ∉ U) : Contour.windingNumber γ a b z = 0 :=
    hγ.windingNumber_eq_zero_of_notMem_filledHull hclosed (mt (hregion ·) hz)
  have h := green_ac_winding_banach hab hγ hclosed hU (subset_filledHull.trans hregion) hP hQ hzero
  have hw : (fun z ↦ windingWeight γ a b z • vectorCurl P Q z) =
      D.indicator (fun z ↦ σ • vectorCurl P Q z) := by
    rw [hγ.windingWeight_eq_indicator_jordanSign hab hclosed hinj]
    ext z; by_cases hz : z ∈ D <;> simp [D, σ, hz]
  have hintσ : IntegrableOn (fun z ↦ σ • vectorCurl P Q z) D :=
    (h.2.1.mono_set hDU).congr_fun (fun z hz ↦ by rw [hw, indicator_of_mem hz]) hD
  have hσsq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  have hint : IntegrableOn (vectorCurl P Q) D :=
    IntegrableOn.congr_fun (Integrable.smul σ hintσ)
      (fun z _ ↦ by simp only [Pi.smul_apply, smul_smul, hσsq, one_smul]) hD
  refine ⟨h.1, hint, ?_⟩
  rw [h.2.2, hw, setIntegral_indicator hD, inter_eq_right.mpr hDU, integral_smul]

private lemma integral_vectorCirculationFun_comp_lineMap
    {γ : ℝ → ℂ} {a b : ℝ} {P Q : ℂ → F}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hP : ContinuousOn P (γ '' uIcc a b)) (hQ : ContinuousOn Q (γ '' uIcc a b)) :
    (∫ t in (0 : ℝ)..1, vectorCirculationFun P Q (γ ∘ AffineMap.lineMap a b) t) =
      ∫ t in a..b, vectorCirculationFun P Q γ t := by
  have himg := Set.image_comp_lineMap_uIcc_zero_one γ a b
  have hbnd1 := intervalIntegrable_vectorCirculationFun
    (absolutelyContinuousOnInterval_comp_lineMap_iff.2 hγ) (himg ▸ hP) (himg ▸ hQ)
  have hbnd2 := intervalIntegrable_vectorCirculationFun hγ hP hQ
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  rw [← φ.intervalIntegral_comp_comm hbnd1, ← φ.intervalIntegral_comp_comm hbnd2]
  simp_rw [PaperLib.ContinuousLinearMap.comp_vectorCirculationFun_real]
  exact integral_circulationFun_comp_lineMap

end Green

/-- **Banach-valued winding-weighted Green's theorem for contour cycles** in an open `C¹` domain
`U` in which `C` is null-homologous. -/
theorem Contour.Cycle.green_winding_banach (C : Contour.Cycle) {U : Set ℂ}
    {P Q : ℂ → F} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hindex : Contour.Cycle.IsNullHomologous C U) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (Green.vectorCirculationFun P Q γ) volume γ.a γ.b) ∧
      IntegrableOn (fun z ↦ C.windingWeight z • Green.vectorCurl P Q z) U ∧
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) •
        ∫ t in γ.a..γ.b, Green.vectorCirculationFun P Q γ t) =
        ∫ z in U, C.windingWeight z • Green.vectorCurl P Q z := by
  classical
  let η : Contour.AbsolutelyContinuousClosedCurve → ℝ → ℂ := fun γ ↦ γ ∘ AffineMap.lineMap γ.a γ.b
  have hac (γ : Contour.AbsolutelyContinuousClosedCurve) := γ.absolutelyContinuousOnInterval
  have himage (γ : Contour.AbsolutelyContinuousClosedCurve) :
      η γ '' uIcc (0 : ℝ) 1 = γ '' uIcc γ.a γ.b := Set.image_comp_lineMap_uIcc_zero_one γ γ.a γ.b
  have htr (γ : Contour.AbsolutelyContinuousClosedCurve) (hγ : γ ∈ FreeAddCommGroup.support C) :
      γ '' uIcc γ.a γ.b ⊆ U :=
    fun _ hz ↦ (Contour.Cycle.isIn_iff.mp htrace)
      (Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hz⟩)
  have hidx : ∀ z ∉ U, ∑ γ ∈ FreeAddCommGroup.support C,
      (FreeAddCommGroup.coeff γ C : ℂ) * Contour.windingNumber (η γ) 0 1 z = 0 := by
    intro z hz
    have hh := Contour.Cycle.isNullHomologous_iff.mp hindex z hz
    rw [Contour.Cycle.windingNumber_eq_sum_support] at hh
    convert hh using 1
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [Contour.windingNumber_comp_lineMap]
  have hcl (γ : Contour.AbsolutelyContinuousClosedCurve) : η γ 0 = η γ 1 := by
    simpa only [η, Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using γ.source_eq_target
  obtain ⟨_, hi, heq⟩ := Green.green_ac_winding_sum_banach (s := FreeAddCommGroup.support C)
    (γ := η) (a := fun _ ↦ 0) (b := fun _ ↦ 1) (w := fun γ ↦ FreeAddCommGroup.coeff γ C)
    (fun _ _ ↦ zero_lt_one) (fun γ _ ↦ absolutelyContinuousOnInterval_comp_lineMap_iff.2 (hac γ))
    (fun γ _ ↦ hcl γ)
    hU (fun γ hγ ↦ by rw [himage]; exact htr γ hγ) hP hQ hidx
  have haeU : (fun z ↦ ∑ γ ∈ FreeAddCommGroup.support C,
      (FreeAddCommGroup.coeff γ C : ℝ) * windingWeight (η γ) 0 1 z) =ᵐ[volume.restrict U]
      C.windingWeight :=
    (sum_windingWeight_comp_lineMap_ae C).filter_mono ae_restrict_le
  refine ⟨fun γ hγ ↦ Green.intervalIntegrable_vectorCirculationFun (hac γ)
    (hP.continuousOn.mono (htr γ hγ)) (hQ.continuousOn.mono (htr γ hγ)), ?_, ?_⟩
  · exact hi.congr (haeU.mono fun z hz ↦ congrArg (· • Green.vectorCurl P Q z) hz)
  · have hsum_eq : (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) •
          ∫ t in (0 : ℝ)..1, Green.vectorCirculationFun P Q (η γ) t) =
        ∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) •
          ∫ t in γ.a..γ.b, Green.vectorCirculationFun P Q γ t :=
      Finset.sum_congr rfl fun γ hγ ↦ congrArg ((FreeAddCommGroup.coeff γ C : ℝ) • ·) <|
        Green.integral_vectorCirculationFun_comp_lineMap (hac γ)
          (hP.continuousOn.mono (htr γ hγ)) (hQ.continuousOn.mono (htr γ hγ))
    rw [hsum_eq] at heq
    exact heq.trans
      (integral_congr_ae (haeU.mono fun z hz ↦ congrArg (· • Green.vectorCurl P Q z) hz))

end BanachGreen

namespace Green

/-! ### Part 4: Non-vacuity and separation witnesses on positively oriented circles -/
section Witnesses

/-- The radial vector field `(x, y) = (Complex.re, Complex.im)` has constant planar divergence `2`
at every point of `ℂ`. -/
theorem planarDiv_radial (z : ℂ) : planarDiv Complex.re Complex.im z = 2 := by
  have hre : fderiv ℝ Complex.re z = Complex.reCLM := Complex.reCLM.hasFDerivAt.fderiv
  have him : fderiv ℝ Complex.im z = Complex.imCLM := Complex.imCLM.hasFDerivAt.fderiv
  rw [planarDiv_apply, hre, him]; norm_num

/-- Non-vacuity witness for `green_ac_flux_global`: the outward flux of the radial field
`(Complex.re, Complex.im)` across `circleMap 0 R` (`0 < R`) equals `2 * π * R ^ 2 ≠ 0`. -/
theorem integral_fluxFun_radial_circleMap {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), fluxFun Complex.re Complex.im (circleMap 0 R) t) =
      2 * Real.pi * R ^ 2 ∧
    2 * Real.pi * R ^ 2 ≠ 0 := by
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi)
  have hclosed : circleMap 0 R 0 = circleMap 0 R (2 * Real.pi) :=
    by simpa using ((periodic_circleMap 0 R) 0).symm
  have h := (green_ac_flux_global (X := Complex.re) (Y := Complex.im) Real.two_pi_pos hac hclosed
    Complex.reCLM.contDiff Complex.imCLM.contDiff).2.2
  simp_rw [planarDiv_radial] at h
  rw [h, integral_mul_const, Examples.integral_windingWeight_circleMap hR]
  exact ⟨by ring, by positivity⟩

/-- The incompressible rotational vector field `(-y, x)` has planar divergence `0` everywhere. -/
theorem planarDiv_rotational (z : ℂ) : planarDiv (fun w : ℂ ↦ -w.im) Complex.re z = 0 := by
  have him : fderiv ℝ (fun w : ℂ ↦ -w.im) z = -Complex.imCLM :=
    Complex.imCLM.hasFDerivAt.neg.fderiv
  have hre : fderiv ℝ Complex.re z = Complex.reCLM := Complex.reCLM.hasFDerivAt.fderiv
  rw [planarDiv_apply, him, hre]; simp

/-- Divergence-free separation witness: the outward flux of the rotational field `(-y, x)` across
`circleMap 0 R` (`0 < R`) vanishes identically while the enclosed winding-weighted area is
`π * R ^ 2`. -/
theorem integral_fluxFun_rotational_circleMap {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      fluxFun (fun w : ℂ ↦ -w.im) Complex.re (circleMap 0 R) t) = 0 ∧
    (∫ z : ℂ, windingWeight (circleMap 0 R) 0 (2 * Real.pi) z) = Real.pi * R ^ 2 := by
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi)
  have hclosed : circleMap 0 R 0 = circleMap 0 R (2 * Real.pi) :=
    by simpa using ((periodic_circleMap 0 R) 0).symm
  have h := (green_ac_flux_global (X := fun w : ℂ ↦ -w.im) (Y := Complex.re) Real.two_pi_pos hac
    hclosed Complex.imCLM.contDiff.neg Complex.reCLM.contDiff).2.2
  simp_rw [planarDiv_rotational, mul_zero, integral_zero] at h
  exact ⟨h, Examples.integral_windingWeight_circleMap hR⟩

/-- For the `ℂ`-valued field `P(z) = conj z`, `Q(z) = I * conj z` (representing `z̄ dz`), the
Banach-valued curl `vectorCurl` is the nonzero constant `2 * I` throughout `ℂ`. -/
theorem vectorCurl_conj (z : ℂ) :
    vectorCurl (fun w : ℂ ↦ starRingEnd ℂ w)
      (fun w : ℂ ↦ Complex.I * starRingEnd ℂ w) z = 2 * Complex.I := by
  have hP : fderiv ℝ (fun w : ℂ ↦ starRingEnd ℂ w) z = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.hasFDerivAt.fderiv
  have hQ : fderiv ℝ (fun w : ℂ ↦ Complex.I * starRingEnd ℂ w) z =
      Complex.I • Complex.conjCLE.toContinuousLinearMap :=
    ((Complex.conjCLE.hasFDerivAt (x := z)).const_mul Complex.I).fderiv
  rw [vectorCurl_apply, hP, hQ]
  simp only [smul_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I, smul_eq_mul]
  ring

/-- Non-vacuity witness for `green_ac_banach` in the nontrivial Banach space `ℂ`: the vector
circulation of `(z̄, I z̄)` around `circleMap 0 R` (`0 < R`) equals
`(2 * π * R ^ 2) • I ≠ 0`. -/
theorem integral_vectorCirculationFun_conj_circleMap {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      vectorCirculationFun (fun w : ℂ ↦ starRingEnd ℂ w)
        (fun w : ℂ ↦ Complex.I * starRingEnd ℂ w) (circleMap 0 R) t) =
      (2 * Real.pi * R ^ 2 : ℝ) • Complex.I ∧
    ((2 * Real.pi * R ^ 2 : ℝ) • Complex.I : ℂ) ≠ 0 := by
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi)
  have hclosed : circleMap 0 R 0 = circleMap 0 R (2 * Real.pi) :=
    by simpa using ((periodic_circleMap 0 R) 0).symm
  have hP : ContDiff ℝ 1 (fun w : ℂ ↦ starRingEnd ℂ w) := Complex.conjCLE.contDiff
  have hQ : ContDiff ℝ 1 (fun w : ℂ ↦ Complex.I * starRingEnd ℂ w) :=
    contDiff_const.mul Complex.conjCLE.contDiff
  have h := (green_ac_banach Real.two_pi_pos hac hclosed hP hQ).2.2
  simp_rw [vectorCurl_conj] at h
  rw [h, integral_smul_const, Examples.integral_windingWeight_circleMap hR]
  refine ⟨?_, smul_ne_zero (by positivity) Complex.I_ne_zero⟩
  simp only [Complex.real_smul]; push_cast; ring

end Witnesses

end Green

end PaperLib

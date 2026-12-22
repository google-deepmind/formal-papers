module

public import PaperLib.Analysis.MellinTransform.Strip
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.MellinTransform.Asymptotics
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Gamma-Normalized Split Mellin Zeta Regularization

This module develops the Gamma-normalized split Mellin zeta function and its regularized
multiplicative Haar integral for functions `f : ℝ → E` valued in a complex normed or Banach space
`E` with small-`u` asymptotics `f u = u⁻¹ • c_neg1 + c_0 + O(u ^ δ₀)` and large-`u` asymptotics
`f u = c_top + O(u ^ (-δ_top))`:

1. **Gamma-normalized split Mellin zeta functions and regularized integral**:
   `MeasureTheory.mellinZetaLeftExt`, `MeasureTheory.mellinZetaRightExt`,
   `MeasureTheory.mellinGammaZeta`, and `MeasureTheory.mellinRegularizedIntegral`, together with
   their algebraic, congruence, constant-shift, `u⁻¹`-cancellation, and continuous linear map
   commutation APIs.
2. **Half-plane representations, analytic continuation, and derivative at `s = 0`**:
   on `1 < s.re` (`mellinZetaLeftExt`) and `s.re < 0` (or `s ≠ 0` when `c_top = 0`,
   `mellinZetaRightExt`), the split extensions recover `(Complex.Gamma s)⁻¹ • mellin (...) s`;
   under power-law remainder bounds, `mellinGammaZeta` is analytic on
   `Complex.HadamardThreeLines.verticalStrip (-δ₀) δ_top \ {1}` with value `c_0 - c_top` and
   complex derivative `mellinRegularizedIntegral f c_neg1 c_0 c_top` at `s = 0`.
3. **Euler-derivative transgression, inversion, and multiplicative rescaling**:
   for `u • g' u`, the regularized integral equals `g_top - g_0`, yielding operator transgression
   across continuous linear maps `L : E →L[ℂ] F`; inversion `u ↦ u⁻¹` (for `c_neg1 = 0`) shifts by
   `-(2 * Real.eulerMascheroniConstant) • (c_0 - c_top)`; dilation `u ↦ f (a * u)` (`0 < a`) scales
   `mellinGammaZeta` by `(a : ℂ) ^ (-s)` and shifts `mellinRegularizedIntegral` by
   `-Real.log a • (c_0 - c_top)`.

Holomorphic parameter dependence, two-step cutoff regularization, and concrete witnesses are
developed in `PaperLib.Analysis.MellinTransform.CutoffRegularization`.

## Main declarations

- **Core definitions and algebraic API**: `MeasureTheory.mellinZetaLeftExt`,
  `MeasureTheory.mellinZetaRightExt`, `MeasureTheory.mellinGammaZeta`,
  `MeasureTheory.mellinRegularizedIntegral`,
  `MeasureTheory.mellinRegularizedIntegral_eq_sub_deriv_Gamma_one`,
  `MeasureTheory.mellinGammaZeta_zero`, `MeasureTheory.mellinGammaZeta_sub_const`,
  `MeasureTheory.mellinRegularizedIntegral_sub_const`, `MeasureTheory.mellinGammaZeta_const`,
  `MeasureTheory.mellinRegularizedIntegral_const`,
  `MeasureTheory.mellinGammaZeta_inv_smul_const`,
  `MeasureTheory.mellinRegularizedIntegral_inv_smul_const`,
  `MeasureTheory.map_mellinZetaLeftExt`, `MeasureTheory.map_mellinZetaRightExt`,
  `MeasureTheory.map_mellinGammaZeta`, `MeasureTheory.map_mellinRegularizedIntegral`.
- **Half-plane representations, analyticity, and derivative at `0`**:
  `MeasureTheory.mellinZetaLeftExt_eq_inv_Gamma_smul_mellin`,
  `MeasureTheory.mellinZetaRightExt_eq_inv_Gamma_smul_mellin`,
  `MeasureTheory.mellinZetaRightExt_zero_eq_inv_Gamma_smul_mellin`,
  `MeasureTheory.mellinGammaZeta_eq_inv_Gamma_smul_mellin`,
  `MeasureTheory.analyticOnNhd_mellinZetaLeftExt`,
  `MeasureTheory.analyticOnNhd_mellinZetaRightExt`,
  `MeasureTheory.analyticOnNhd_mellinGammaZeta`,
  `MeasureTheory.hasDerivAt_mellinZetaLeftExt_zero`,
  `MeasureTheory.hasDerivAt_mellinZetaRightExt_zero`,
  `MeasureTheory.hasDerivAt_mellinGammaZeta_zero_of_continuousAt`,
  `MeasureTheory.hasDerivAt_mellinGammaZeta_zero`,
  `MeasureTheory.deriv_mellinGammaZeta_zero`.
- **Transgression, inversion, and multiplicative rescaling**:
  `MeasureTheory.mellinRegularizedIntegral_mul_deriv`,
  `MeasureTheory.map_mellinRegularizedIntegral_eq_sub_of_transgression`,
  `MeasureTheory.mellinRegularizedIntegral_comp_inv`,
  `MeasureTheory.mellinRegularizedIntegral_comp_mul_left`,
  `MeasureTheory.mellinGammaZeta_comp_mul_left`.
-/

@[expose] public section

open Filter Asymptotics Set Real Complex
open scoped Topology

namespace MeasureTheory

/-! ### Core definitions and algebraic API -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Left Gamma-normalized Mellin zeta extension of `f` on `(0, 1]` after subtracting `u⁻¹ • c_neg1`
and `c_0`. For `1 < s.re`, this equals `(Complex.Gamma s)⁻¹ • mellin ((Ioc 0 1).indicator f) s`. -/
noncomputable def mellinZetaLeftExt (f : ℝ → E) (c_neg1 c_0 : E) (s : ℂ) : E :=
  (Complex.Gamma (s + 1))⁻¹ •
    (s • mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s +
      (s / (s - 1)) • c_neg1 + c_0)

/-- Function-level unfolding equation for `MeasureTheory.mellinZetaLeftExt`. -/
theorem mellinZetaLeftExt_def (f : ℝ → E) (c_neg1 c_0 : E) :
    mellinZetaLeftExt f c_neg1 c_0 = fun s ↦ (Complex.Gamma (s + 1))⁻¹ •
      (s • mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s +
        (s / (s - 1)) • c_neg1 + c_0) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinZetaLeftExt`. -/
@[grind =]
theorem mellinZetaLeftExt_apply (f : ℝ → E) (c_neg1 c_0 : E) (s : ℂ) :
    mellinZetaLeftExt f c_neg1 c_0 s = (Complex.Gamma (s + 1))⁻¹ •
      (s • mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s +
        (s / (s - 1)) • c_neg1 + c_0) := by rfl

/-- Right Gamma-normalized Mellin zeta extension of `f` on `(1, ∞)` after subtracting `c_top`. For
`s.re < 0` (or `s ≠ 0` when `c_top = 0`), this equals
`(Complex.Gamma s)⁻¹ • mellin ((Ioi 1).indicator f) s`. -/
noncomputable def mellinZetaRightExt (f : ℝ → E) (c_top : E) (s : ℂ) : E :=
  (Complex.Gamma (s + 1))⁻¹ •
    (s • mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s - c_top)

/-- Function-level unfolding equation for `MeasureTheory.mellinZetaRightExt`. -/
theorem mellinZetaRightExt_def (f : ℝ → E) (c_top : E) :
    mellinZetaRightExt f c_top = fun s ↦ (Complex.Gamma (s + 1))⁻¹ •
      (s • mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s - c_top) := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinZetaRightExt`. -/
@[grind =]
theorem mellinZetaRightExt_apply (f : ℝ → E) (c_top : E) (s : ℂ) :
    mellinZetaRightExt f c_top s = (Complex.Gamma (s + 1))⁻¹ •
      (s • mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s - c_top) := by rfl

/-- Total Gamma-normalized split Mellin zeta function `mellinZetaLeftExt + mellinZetaRightExt`. -/
noncomputable def mellinGammaZeta (f : ℝ → E) (c_neg1 c_0 c_top : E) (s : ℂ) : E :=
  mellinZetaLeftExt f c_neg1 c_0 s + mellinZetaRightExt f c_top s

/-- Function-level unfolding equation for `MeasureTheory.mellinGammaZeta`. -/
theorem mellinGammaZeta_def (f : ℝ → E) (c_neg1 c_0 c_top : E) :
    mellinGammaZeta f c_neg1 c_0 c_top =
      fun s ↦ mellinZetaLeftExt f c_neg1 c_0 s + mellinZetaRightExt f c_top s := by rfl

/-- Pointwise evaluation of `MeasureTheory.mellinGammaZeta`. -/
@[grind =]
theorem mellinGammaZeta_apply (f : ℝ → E) (c_neg1 c_0 c_top : E) (s : ℂ) :
    mellinGammaZeta f c_neg1 c_0 c_top s =
      mellinZetaLeftExt f c_neg1 c_0 s + mellinZetaRightExt f c_top s := by rfl

/-- Zeta-regularized multiplicative Haar integral of `f` on `(0, ∞)` with small-`u` asymptotics
`u⁻¹ • c_neg1 + c_0` and large-`u` limit `c_top`, matching `deriv (mellinGammaZeta f ...) 0`. -/
noncomputable def mellinRegularizedIntegral (f : ℝ → E) (c_neg1 c_0 c_top : E) : E :=
  (∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) +
    (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) -
    c_neg1 + Real.eulerMascheroniConstant • (c_0 - c_top)

/-- Unfolding equation for `MeasureTheory.mellinRegularizedIntegral`. -/
theorem mellinRegularizedIntegral_def (f : ℝ → E) (c_neg1 c_0 c_top : E) :
    mellinRegularizedIntegral f c_neg1 c_0 c_top =
      (∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) +
        (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) -
        c_neg1 + Real.eulerMascheroniConstant • (c_0 - c_top) := by rfl

/-- Equivalent form of `mellinRegularizedIntegral` using `deriv Complex.Gamma 1 = -γ`. -/
theorem mellinRegularizedIntegral_eq_sub_deriv_Gamma_one (f : ℝ → E) (c_neg1 c_0 c_top : E) :
    mellinRegularizedIntegral f c_neg1 c_0 c_top =
      (∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) +
        (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) -
        c_neg1 - (deriv Complex.Gamma 1) • (c_0 - c_top) := by
  rw [mellinRegularizedIntegral_def, Complex.hasDerivAt_Gamma_one.deriv, neg_smul, Complex.coe_smul,
    sub_neg_eq_add]

@[simp, grind =]
theorem mellinZetaLeftExt_zero_s (f : ℝ → E) (c_neg1 c_0 : E) :
    mellinZetaLeftExt f c_neg1 c_0 0 = c_0 := by simp [mellinZetaLeftExt_apply]

@[simp, grind =]
theorem mellinZetaRightExt_zero_s (f : ℝ → E) (c_top : E) :
    mellinZetaRightExt f c_top 0 = -c_top := by simp [mellinZetaRightExt_apply]

/-- Evaluation of `mellinGammaZeta` at `s = 0`: `c_0 - c_top`. -/
@[simp, grind =]
theorem mellinGammaZeta_zero (f : ℝ → E) (c_neg1 c_0 c_top : E) :
    mellinGammaZeta f c_neg1 c_0 c_top 0 = c_0 - c_top := by
  rw [mellinGammaZeta_apply, mellinZetaLeftExt_zero_s, mellinZetaRightExt_zero_s, sub_eq_add_neg]

@[simp, grind =]
theorem mellinZetaLeftExt_zero_fun (s : ℂ) : mellinZetaLeftExt (0 : ℝ → E) 0 0 s = 0 := by
  simp [mellinZetaLeftExt_apply, mellin]

@[simp, grind =]
theorem mellinZetaRightExt_zero_fun (s : ℂ) : mellinZetaRightExt (0 : ℝ → E) 0 s = 0 := by
  simp [mellinZetaRightExt_apply, mellin]

@[simp, grind =]
theorem mellinGammaZeta_zero_fun (s : ℂ) : mellinGammaZeta (0 : ℝ → E) 0 0 0 s = 0 := by
  rw [mellinGammaZeta_apply, mellinZetaLeftExt_zero_fun, mellinZetaRightExt_zero_fun, add_zero]

@[simp, grind =]
theorem mellinRegularizedIntegral_zero : mellinRegularizedIntegral (0 : ℝ → E) 0 0 0 = 0 := by
  simp [mellinRegularizedIntegral_def]

@[simp, grind =]
theorem mellinRegularizedIntegral_neg (f : ℝ → E) (c_neg1 c_0 c_top : E) :
    mellinRegularizedIntegral (-f) (-c_neg1) (-c_0) (-c_top) =
      -mellinRegularizedIntegral f c_neg1 c_0 c_top := by
  have h1 : (fun u : ℝ ↦ u⁻¹ • ((-f) u - u⁻¹ • (-c_neg1) - (-c_0))) =
      fun u : ℝ ↦ -(u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) := by
    ext u
    have hinner : (-f) u - u⁻¹ • (-c_neg1) - (-c_0) = -(f u - u⁻¹ • c_neg1 - c_0) := by
      rw [Pi.neg_apply, smul_neg]
      abel
    rw [hinner, smul_neg]
  have h2 : (fun u : ℝ ↦ u⁻¹ • ((-f) u - (-c_top))) =
      fun u : ℝ ↦ -(u⁻¹ • (f u - c_top)) := by
    ext u; rw [Pi.neg_apply, ← smul_neg]; congr 1; abel
  rw [mellinRegularizedIntegral_def, mellinRegularizedIntegral_def, h1, h2, integral_neg,
    integral_neg, show -c_0 - -c_top = -(c_0 - c_top) by abel, smul_neg]
  abel

/-- Complex scalar homogeneity of `mellinRegularizedIntegral`. -/
theorem mellinRegularizedIntegral_const_smul (a : ℂ) (f : ℝ → E) (c_neg1 c_0 c_top : E) :
    mellinRegularizedIntegral (fun u ↦ a • f u) (a • c_neg1) (a • c_0) (a • c_top) =
      a • mellinRegularizedIntegral f c_neg1 c_0 c_top := by
  have h1 : (fun u : ℝ ↦ u⁻¹ • (a • f u - u⁻¹ • (a • c_neg1) - a • c_0)) =
      fun u : ℝ ↦ a • (u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) := by
    ext u; rw [smul_comm u⁻¹ a c_neg1, ← smul_sub, ← smul_sub, smul_comm]
  have h2 : (fun u : ℝ ↦ u⁻¹ • (a • f u - a • c_top)) =
      fun u : ℝ ↦ a • (u⁻¹ • (f u - c_top)) := by
    ext u; rw [← smul_sub, smul_comm]
  rw [mellinRegularizedIntegral_def, mellinRegularizedIntegral_def, h1, h2, integral_smul,
    integral_smul, ← smul_sub, smul_comm Real.eulerMascheroniConstant a]
  simp only [smul_add, smul_sub]

/-- Subtracting `c_top` from `f` leaves `mellinGammaZeta` identically unchanged. -/
theorem mellinGammaZeta_sub_const (f : ℝ → E) (c_neg1 c_0 c_top : E) (s : ℂ) :
    mellinGammaZeta (fun u ↦ f u - c_top) c_neg1 (c_0 - c_top) 0 s =
      mellinGammaZeta f c_neg1 c_0 c_top s := by
  have hsub : (fun u : ℝ ↦ f u - c_top - u⁻¹ • c_neg1 - (c_0 - c_top)) =
      fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0 := by ext u; abel
  simp only [mellinGammaZeta_apply, mellinZetaLeftExt_apply, mellinZetaRightExt_apply, hsub,
    sub_zero, ← smul_add]
  congr 1; abel

/-- Subtracting `c_top` from `f` leaves `mellinRegularizedIntegral` identically unchanged. -/
theorem mellinRegularizedIntegral_sub_const (f : ℝ → E) (c_neg1 c_0 c_top : E) :
    mellinRegularizedIntegral (fun u ↦ f u - c_top) c_neg1 (c_0 - c_top) 0 =
      mellinRegularizedIntegral f c_neg1 c_0 c_top := by
  have hsub : (fun u : ℝ ↦ u⁻¹ • (f u - c_top - u⁻¹ • c_neg1 - (c_0 - c_top))) =
      fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0) := by ext u; congr 1; abel
  simp [mellinRegularizedIntegral_def, hsub]

/-- `mellinGammaZeta` depends on `f` only through its values on `(0, ∞)`. -/
theorem mellinGammaZeta_congr_Ioi {f₁ f₂ : ℝ → E} (h : EqOn f₁ f₂ (Ioi 0))
    (c_neg1 c_0 c_top : E) (s : ℂ) :
    mellinGammaZeta f₁ c_neg1 c_0 c_top s = mellinGammaZeta f₂ c_neg1 c_0 c_top s := by
  have h1 : mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f₁ u - u⁻¹ • c_neg1 - c_0) s =
      mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f₂ u - u⁻¹ • c_neg1 - c_0) s :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      by_cases hm : u ∈ Ioc (0 : ℝ) 1 <;> simp [hm, h hu]
  have h2 : mellin ((Ioi 1).indicator fun u : ℝ ↦ f₁ u - c_top) s =
      mellin ((Ioi 1).indicator fun u : ℝ ↦ f₂ u - c_top) s :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      by_cases hm : u ∈ Ioi (1 : ℝ) <;> simp [hm, h hu]
  simp only [mellinGammaZeta_apply, mellinZetaLeftExt_apply, mellinZetaRightExt_apply, h1, h2]

/-- `mellinRegularizedIntegral` depends on `f` only through its values on `(0, ∞)`. -/
theorem mellinRegularizedIntegral_congr_Ioi {f₁ f₂ : ℝ → E} (h : EqOn f₁ f₂ (Ioi 0))
    (c_neg1 c_0 c_top : E) :
    mellinRegularizedIntegral f₁ c_neg1 c_0 c_top =
      mellinRegularizedIntegral f₂ c_neg1 c_0 c_top := by
  have h1 : (∫ u : ℝ in Ioc 0 1, u⁻¹ • (f₁ u - u⁻¹ • c_neg1 - c_0)) =
      ∫ u : ℝ in Ioc 0 1, u⁻¹ • (f₂ u - u⁻¹ • c_neg1 - c_0) :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
      congrArg (fun x ↦ u⁻¹ • (x - u⁻¹ • c_neg1 - c_0)) (h hu.1)
  have h2 : (∫ u : ℝ in Ioi 1, u⁻¹ • (f₁ u - c_top)) =
      ∫ u : ℝ in Ioi 1, u⁻¹ • (f₂ u - c_top) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      congrArg (fun x ↦ u⁻¹ • (x - c_top)) (h (zero_lt_one.trans hu))
  rw [mellinRegularizedIntegral_def, mellinRegularizedIntegral_def, h1, h2]

/-- A constant function `u ↦ c` has identically vanishing `mellinGammaZeta` with `(0, c, c)`. -/
@[simp, grind =]
theorem mellinGammaZeta_const (c : E) (s : ℂ) : mellinGammaZeta (fun _ : ℝ ↦ c) 0 c c s = 0 := by
  simp [mellinGammaZeta_apply, mellinZetaLeftExt_apply, mellinZetaRightExt_apply, mellin]

/-- A constant function `u ↦ c` has vanishing `mellinRegularizedIntegral` with `(0, c, c)`. -/
@[simp, grind =]
theorem mellinRegularizedIntegral_const (c : E) :
    mellinRegularizedIntegral (fun _ : ℝ ↦ c) 0 c c = 0 := by
  simp [mellinRegularizedIntegral_def]

/-- Additivity of `mellinRegularizedIntegral` under integrability of both remainder pieces. -/
theorem mellinRegularizedIntegral_add {f₁ f₂ : ℝ → E} {a₁ b₁ d₁ a₂ b₂ d₂ : E}
    (h10 : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f₁ u - u⁻¹ • a₁ - b₁)) (Ioc 0 1))
    (h1t : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f₁ u - d₁)) (Ioi 1))
    (h20 : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f₂ u - u⁻¹ • a₂ - b₂)) (Ioc 0 1))
    (h2t : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f₂ u - d₂)) (Ioi 1)) :
    mellinRegularizedIntegral (fun u ↦ f₁ u + f₂ u) (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) =
      mellinRegularizedIntegral f₁ a₁ b₁ d₁ + mellinRegularizedIntegral f₂ a₂ b₂ d₂ := by
  have hsum0 : (fun u : ℝ ↦ u⁻¹ • (f₁ u + f₂ u - u⁻¹ • (a₁ + a₂) - (b₁ + b₂))) =
      fun u : ℝ ↦ u⁻¹ • (f₁ u - u⁻¹ • a₁ - b₁) + u⁻¹ • (f₂ u - u⁻¹ • a₂ - b₂) := by
    ext u; rw [← smul_add]; congr 1; rw [smul_add]; abel
  have hsumt : (fun u : ℝ ↦ u⁻¹ • (f₁ u + f₂ u - (d₁ + d₂))) =
      fun u : ℝ ↦ u⁻¹ • (f₁ u - d₁) + u⁻¹ • (f₂ u - d₂) := by
    ext u; rw [← smul_add]; congr 1; abel
  rw [mellinRegularizedIntegral_def, mellinRegularizedIntegral_def, mellinRegularizedIntegral_def,
    hsum0, hsumt, integral_add h10 h20, integral_add h1t h2t,
    show b₁ + b₂ - (d₁ + d₂) = (b₁ - d₁) + (b₂ - d₂) by abel, smul_add]
  abel

/-- Pure `u⁻¹ • c` vanishes identically under `mellinGammaZeta` for `s.re < 1`. -/
theorem mellinGammaZeta_inv_smul_const [CompleteSpace E] (c : E) {s : ℂ} (hs : s.re < 1) :
    mellinGammaZeta (fun u : ℝ ↦ u⁻¹ • c) c 0 0 s = 0 := by
  have hleft : mellinZetaLeftExt (fun u : ℝ ↦ u⁻¹ • c) c 0 s =
      (Complex.Gamma (s + 1))⁻¹ • ((s / (s - 1)) • c) := by
    simp [mellinZetaLeftExt_apply, mellin]
  have hexp : (s - 1 - 1).re < -1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hcongr : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (u⁻¹ • c))
      (fun u : ℝ ↦ ((u : ℂ) ^ (s - 1 - 1)) • c) (Ioi 1) := fun u hu ↦ by
    have hune : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
    simp only [← Complex.coe_smul, Complex.ofReal_inv, smul_smul, ← Complex.cpow_neg_one,
      ← Complex.cpow_add _ _ hune, sub_eq_add_neg (s - 1) 1]
  have hright : mellin ((Ioi 1).indicator fun u : ℝ ↦ u⁻¹ • c - 0) s = -((s - 1)⁻¹ • c) := by
    simp only [sub_zero]
    rw [TauCeti.mellin_indicator_Ioi _ zero_le_one, setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_smul_const, integral_Ioi_cpow_of_lt hexp zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow, show s - 1 - 1 + 1 = s - 1 by ring, neg_div, one_div, neg_smul]
  rw [mellinGammaZeta_apply, hleft, mellinZetaRightExt_apply, hright, sub_zero, smul_neg,
    smul_smul s, ← div_eq_mul_inv, smul_neg, add_neg_cancel]

/-- Pure `u⁻¹ • c` has vanishing `mellinRegularizedIntegral` for every `c : E`. -/
@[simp, grind =]
theorem mellinRegularizedIntegral_inv_smul_const [CompleteSpace E] (c : E) :
    mellinRegularizedIntegral (fun u : ℝ ↦ u⁻¹ • c) c 0 0 = 0 := by
  have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • (u⁻¹ • c)) (fun u : ℝ ↦ (u ^ (-2 : ℝ)) • c) (Ioi 1) :=
    fun u hu ↦ by
      have hu0 : 0 < u := zero_lt_one.trans hu
      simp only [smul_smul, ← Real.rpow_neg_one, ← Real.rpow_add hu0]; norm_num
  have hright : (∫ u : ℝ in Ioi 1, u⁻¹ • (u⁻¹ • c)) = c := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_smul_const,
      integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  simp [mellinRegularizedIntegral_def, hright]

end CoreDefs

section ContinuousLinearMapComm

private lemma map_real_smul_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) (r : ℝ) (x : E) :
    L (r • x) = r • L x := by
  rw [← Complex.coe_smul, L.map_smul, Complex.coe_smul]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Continuous `ℂ`-linear maps commute with `mellinZetaLeftExt`. -/
theorem map_mellinZetaLeftExt (L : E →L[ℂ] F) {f : ℝ → E} {c_neg1 c_0 : E} {s : ℂ}
    (h : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s) :
    L (mellinZetaLeftExt f c_neg1 c_0 s) = mellinZetaLeftExt (L ∘ f) (L c_neg1) (L c_0) s := by
  have hL : L (mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s) =
      mellin ((Ioc 0 1).indicator fun u : ℝ ↦ L (f u) - u⁻¹ • L c_neg1 - L c_0) s := by
    rw [mellin, mellin, ← L.integral_comp_comm h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    change L ((u : ℂ) ^ (s - 1) • _) = (u : ℂ) ^ (s - 1) • _
    rw [L.map_smul]
    by_cases hm : u ∈ Ioc (0 : ℝ) 1
    · simp only [indicator_of_mem hm, map_sub, map_real_smul_aux]
    · simp only [indicator_of_notMem hm, map_zero]
  simp only [mellinZetaLeftExt_apply, L.map_smul, map_add, hL, Function.comp_apply]

/-- Continuous `ℂ`-linear maps commute with `mellinZetaRightExt`. -/
theorem map_mellinZetaRightExt (L : E →L[ℂ] F) {f : ℝ → E} {c_top : E} {s : ℂ}
    (h : MellinConvergent ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s) :
    L (mellinZetaRightExt f c_top s) = mellinZetaRightExt (L ∘ f) (L c_top) s := by
  have hL : L (mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s) =
      mellin ((Ioi 1).indicator fun u : ℝ ↦ L (f u) - L c_top) s := by
    rw [mellin, mellin, ← L.integral_comp_comm h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    change L ((u : ℂ) ^ (s - 1) • _) = (u : ℂ) ^ (s - 1) • _
    rw [L.map_smul]
    by_cases hm : u ∈ Ioi (1 : ℝ)
    · simp only [indicator_of_mem hm, map_sub]
    · simp only [indicator_of_notMem hm, map_zero]
  simp only [mellinZetaRightExt_apply, L.map_smul, map_sub, hL, Function.comp_apply]

/-- Continuous `ℂ`-linear maps commute with `mellinGammaZeta`. -/
theorem map_mellinGammaZeta (L : E →L[ℂ] F) {f : ℝ → E} {c_neg1 c_0 c_top : E} {s : ℂ}
    (h0 : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s)
    (htop : MellinConvergent ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s) :
    L (mellinGammaZeta f c_neg1 c_0 c_top s) =
      mellinGammaZeta (L ∘ f) (L c_neg1) (L c_0) (L c_top) s := by
  rw [mellinGammaZeta_apply, mellinGammaZeta_apply, map_add, map_mellinZetaLeftExt L h0,
    map_mellinZetaRightExt L htop]

/-- Continuous `ℂ`-linear maps commute with `mellinRegularizedIntegral`. -/
theorem map_mellinRegularizedIntegral (L : E →L[ℂ] F) {f : ℝ → E} {c_neg1 c_0 c_top : E}
    (h0 : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) (Ioc 0 1))
    (htop : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - c_top)) (Ioi 1)) :
    L (mellinRegularizedIntegral f c_neg1 c_0 c_top) =
      mellinRegularizedIntegral (L ∘ f) (L c_neg1) (L c_0) (L c_top) := by
  have h1 : L (∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) =
      ∫ u : ℝ in Ioc 0 1, u⁻¹ • (L (f u) - u⁻¹ • L c_neg1 - L c_0) := by
    rw [← L.integral_comp_comm h0]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    change L (u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) = u⁻¹ • (L (f u) - u⁻¹ • L c_neg1 - L c_0)
    rw [map_real_smul_aux, map_sub, map_sub, map_real_smul_aux]
  have h2 : L (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) =
      ∫ u : ℝ in Ioi 1, u⁻¹ • (L (f u) - L c_top) := by
    rw [← L.integral_comp_comm htop]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    change L (u⁻¹ • (f u - c_top)) = u⁻¹ • (L (f u) - L c_top)
    rw [map_real_smul_aux, map_sub]
  rw [mellinRegularizedIntegral_def, mellinRegularizedIntegral_def, map_add, map_sub, map_add,
    map_real_smul_aux, map_sub, h1, h2]
  rfl

end ContinuousLinearMapComm

/-! ### Half-plane representations, analyticity, and derivative at `s = 0` -/

section HalfPlaneAndDerivZero

private lemma mellin_indicator_Ioc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) (s : ℂ) :
    mellin ((Ioc 0 1).indicator g) s = ∫ u : ℝ in Ioc 0 1, (u : ℂ) ^ (s - 1) • g u := by
  rw [mellin, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1 with u
  by_cases hu : u ∈ Ioc (0 : ℝ) 1
  · have hu0 : u ∈ Ioi (0 : ℝ) := hu.1
    rw [indicator_of_mem hu0, indicator_of_mem hu, indicator_of_mem hu]
  · rw [indicator_of_notMem hu]
    by_cases hu0 : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu0, indicator_of_notMem hu, smul_zero]
    · rw [indicator_of_notMem hu0]

private lemma mellin_indicator_Ioc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) :
    mellin ((Ioc 0 1).indicator g) 0 = ∫ u : ℝ in Ioc 0 1, u⁻¹ • g u := by
  rw [mellin_indicator_Ioc_eq]
  exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
    simp only [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv, Complex.coe_smul]

private lemma mellin_indicator_Ioi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℝ → E) :
    mellin ((Ioi 1).indicator g) 0 = ∫ u : ℝ in Ioi 1, u⁻¹ • g u := by
  rw [TauCeti.mellin_indicator_Ioi g zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    simp only [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv, Complex.coe_smul]

private lemma hasMellin_smul_const_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {φ : ℝ → ℂ} {s z : ℂ} (hφ : HasMellin φ s z) (v : E) :
    HasMellin (fun t : ℝ ↦ φ t • v) s (z • v) := by
  have hcongr : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • (φ t • v) = (((t : ℂ) ^ (s - 1) • φ t) • v) :=
    fun _ ↦ (smul_assoc _ _ _).symm
  refine ⟨IntegrableOn.congr_fun (hφ.1.smul_const v) (fun t _ ↦ (hcongr t).symm)
    measurableSet_Ioi, ?_⟩
  rw [mellin]; simp_rw [hcongr]; rw [integral_smul_const, ← mellin, hφ.2]

private lemma hasMellin_indicator_Ioc_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (v : E) {s : ℂ} (hs : 1 < s.re) :
    HasMellin ((Ioc 0 1).indicator fun u : ℝ ↦ u⁻¹ • v) s ((s - 1)⁻¹ • v) := by
  have h1 := hasMellin_smul_const_aux (hasMellin_indicator_Ioc_cpow_mul_log_pow (-1) 0 (s := s)
    (by simp only [Complex.add_re, Complex.neg_re, Complex.one_re]; linarith)) v
  have hval : ((-1 : ℂ) ^ 0 * ((0 : ℕ).factorial : ℂ) / (s + -1) ^ (0 + 1)) • v =
      (s - 1)⁻¹ • v := by simp [sub_eq_add_neg, one_div]
  rw [hval] at h1
  have hpt : ∀ u : ℝ, (u : ℂ) ^ (s - 1) • (((Ioc 0 1).indicator
      (fun t : ℝ ↦ (t : ℂ) ^ (-1 : ℂ) * (Real.log t : ℂ) ^ 0) u) • v) =
      (u : ℂ) ^ (s - 1) • ((Ioc 0 1).indicator (fun t : ℝ ↦ t⁻¹ • v) u) := fun u ↦ by
    by_cases hm : u ∈ Ioc (0 : ℝ) 1 <;>
      simp [hm, Complex.cpow_neg_one, ← Complex.ofReal_inv, Complex.coe_smul]
  refine ⟨h1.1.congr_fun (fun u _ ↦ hpt u) measurableSet_Ioi, ?_⟩
  rw [← h1.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hpt u).symm

private lemma hasMellin_indicator_Ioc_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (v : E) {s : ℂ} (hs : 0 < s.re) :
    HasMellin ((Ioc 0 1).indicator fun _ : ℝ ↦ v) s (s⁻¹ • v) := by
  have h1 := hasMellin_smul_const_aux
    (hasMellin_indicator_Ioc_cpow_mul_log_pow 0 0 (s := s) (by simpa using hs)) v
  have hval : ((-1 : ℂ) ^ 0 * ((0 : ℕ).factorial : ℂ) / (s + 0) ^ (0 + 1)) • v = s⁻¹ • v := by
    simp [one_div]
  rw [hval] at h1
  have hpt : ∀ u : ℝ, (u : ℂ) ^ (s - 1) • (((Ioc 0 1).indicator
      (fun t : ℝ ↦ (t : ℂ) ^ (0 : ℂ) * (Real.log t : ℂ) ^ 0) u) • v) =
      (u : ℂ) ^ (s - 1) • ((Ioc 0 1).indicator (fun _ : ℝ ↦ v) u) := fun u ↦ by
    by_cases hm : u ∈ Ioc (0 : ℝ) 1 <;> simp [hm]
  refine ⟨h1.1.congr_fun (fun u _ ↦ hpt u) measurableSet_Ioi, ?_⟩
  rw [← h1.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hpt u).symm

private lemma hasMellin_indicator_Ioi_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (v : E) {s : ℂ} (hs : s.re < 0) :
    HasMellin ((Ioi 1).indicator fun _ : ℝ ↦ v) s (-(s⁻¹ • v)) := by
  have h1 := hasMellin_smul_const_aux
    (hasMellin_indicator_Ioi_cpow_neg_mul_log_pow 0 0 (s := s) (by simpa using hs)) v
  have hval : (((0 : ℕ).factorial : ℂ) / (0 - s) ^ (0 + 1)) • v = -(s⁻¹ • v) := by
    simp [div_neg, one_div]
  rw [hval] at h1
  have hpt : ∀ u : ℝ, (u : ℂ) ^ (s - 1) • (((Ioi 1).indicator
      (fun t : ℝ ↦ (t : ℂ) ^ (-(0 : ℂ)) * (Real.log t : ℂ) ^ 0) u) • v) =
      (u : ℂ) ^ (s - 1) • ((Ioi 1).indicator (fun _ : ℝ ↦ v) u) := fun u ↦ by
    by_cases hm : u ∈ Ioi (1 : ℝ) <;> simp [hm]
  refine ⟨h1.1.congr_fun (fun u _ ↦ hpt u) measurableSet_Ioi, ?_⟩
  rw [← h1.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hpt u).symm

private lemma inv_Gamma_eq_div_Gamma_add_one {s : ℂ} (hs : s ≠ 0) :
    (Complex.Gamma s)⁻¹ = s / Complex.Gamma (s + 1) := by
  rw [Complex.Gamma_add_one s hs, div_mul_eq_div_div, div_self hs, one_div]

private lemma hasDerivAt_inv_Gamma_add_one_zero :
    HasDerivAt (fun s : ℂ ↦ (Complex.Gamma (s + 1))⁻¹) (Real.eulerMascheroniConstant : ℂ) 0 := by
  have h1 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s + 1))
      (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have hg : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
      simpa using Complex.hasDerivAt_Gamma_one
    have hc := hg.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).add_const (1 : ℂ))
    simpa only [Function.comp_def, mul_one] using hc
  convert h1.inv (by simp) using 1
  simp

private lemma hasDerivAt_id_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} (hg : ContinuousAt g 0) :
    HasDerivAt (fun s : ℂ ↦ s • g s) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  simp [zero_add, smul_smul, inv_mul_cancel₀ hs]

private lemma locallyIntegrableOn_indicator_Ioc_aux {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0)) :
    LocallyIntegrableOn ((Ioc 0 1).indicator g) (Ioi 0) := fun x hx ↦
  let ⟨u, hu, hgu⟩ := hg x hx; ⟨u, hu, hgu.indicator measurableSet_Ioc⟩

private lemma locallyIntegrableOn_indicator_Ioi_aux {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0)) :
    LocallyIntegrableOn ((Ioi 1).indicator g) (Ioi 0) := fun x hx ↦
  let ⟨u, hu, hgu⟩ := hg x hx; ⟨u, hu, hgu.indicator measurableSet_Ioi⟩

private lemma isBigO_indicator_Ioc_atTop_aux {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (a : ℝ) : (Ioc 0 1).indicator g =O[atTop] (· ^ (-a)) :=
  IsBigO.of_bound 0 ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
    simp [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 ↦ not_lt_of_ge h.2 ht)])

private lemma isBigO_indicator_Ioi_nhdsGT_zero_aux {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (b : ℝ) : (Ioi 1).indicator g =O[𝓝[>] 0] (· ^ (-b)) :=
  IsBigO.of_bound 0 (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ by
    have hnot : t ∉ Ioi (1 : ℝ) := not_lt_of_ge ht.2
    simp [indicator_of_notMem hnot])

private lemma isBigO_indicator_Ioc_nhdsGT_zero_aux {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {b : ℝ} (hg : g =O[𝓝[>] 0] (· ^ (-b))) :
    (Ioc 0 1).indicator g =O[𝓝[>] 0] (· ^ (-b)) :=
  hg.congr' (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ ht ↦
    (indicator_of_mem ht g).symm) EventuallyEq.rfl

private lemma isBigO_indicator_Ioi_atTop_aux {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a : ℝ} (hg : g =O[atTop] (· ^ (-a))) :
    (Ioi 1).indicator g =O[atTop] (· ^ (-a)) :=
  hg.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦
    (indicator_of_mem (mem_Ioi.mpr ht) g).symm) EventuallyEq.rfl

private lemma locallyIntegrableOn_rem0_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} (hfc : LocallyIntegrableOn f (Ioi 0)) (c_neg1 c_0 : E) :
    LocallyIntegrableOn (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) (Ioi 0) :=
  (hfc.sub (((continuousOn_inv₀.mono fun _ hu ↦ ne_of_gt hu).smul
    continuousOn_const).locallyIntegrableOn measurableSet_Ioi)).sub
      (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)

private lemma analyticOnNhd_inv_Gamma_add_one :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ (Complex.Gamma (s + 1))⁻¹) univ :=
  (Complex.differentiable_one_div_Gamma.comp
    (differentiable_id.add (differentiable_const (1 : ℂ)))).differentiableOn.analyticOnNhd
    isOpen_univ

/-- When `c_top = 0`, `mellinZetaRightExt f 0 s` unconditionally equals
`(Complex.Gamma s)⁻¹ • mellin ((Set.Ioi 1).indicator f) s` for every `s ≠ 0`. -/
theorem mellinZetaRightExt_zero_eq_inv_Gamma_smul_mellin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℝ → E) {s : ℂ} (hs : s ≠ 0) :
    mellinZetaRightExt f 0 s = (Complex.Gamma s)⁻¹ • mellin ((Ioi 1).indicator f) s := by
  simp only [mellinZetaRightExt_apply, sub_zero, inv_Gamma_eq_div_Gamma_add_one hs,
    div_eq_inv_mul, mul_smul]

/-- Derivative of `mellinZetaLeftExt` at `s = 0` assuming continuity of the left Mellin remainder
at `0`. -/
theorem hasDerivAt_mellinZetaLeftExt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {c_neg1 c_0 : E}
    (h0 : ContinuousAt (mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0)) 0) :
    HasDerivAt (mellinZetaLeftExt f c_neg1 c_0)
      ((∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) - c_neg1 +
        Real.eulerMascheroniConstant • c_0) 0 := by
  have h_pole : HasDerivAt (fun s : ℂ ↦ (s / (s - 1)) • c_neg1) (-c_neg1) 0 := by
    have hdiv : HasDerivAt (fun s : ℂ ↦ s / (s - 1)) (-1) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℂ)).div ((hasDerivAt_id' (0 : ℂ)).sub_const 1)
        (by norm_num)).congr_deriv (show ((1 : ℂ) * ((0 : ℂ) - 1) - 0 * 1) / (0 - 1) ^ 2 = -1
          by norm_num)
      exact h1
    simpa only [neg_one_smul] using hdiv.smul_const c_neg1
  have h_inner : HasDerivAt
      (fun s : ℂ ↦ s • mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s +
        (s / (s - 1)) • c_neg1 + c_0)
      ((∫ u : ℝ in Ioc 0 1, u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) - c_neg1) 0 := by
    have h1 := ((hasDerivAt_id_smul_zero h0).add h_pole).add (hasDerivAt_const (0 : ℂ) c_0)
    convert h1 using 1
    rw [mellin_indicator_Ioc_zero, add_zero, sub_eq_add_neg]
  have hprod := hasDerivAt_inv_Gamma_add_one_zero.smul h_inner
  rw [mellinZetaLeftExt_def]
  convert hprod using 1
  simp only [zero_smul, zero_div, zero_add, Complex.Gamma_one, inv_one, one_smul, Complex.coe_smul]

/-- Derivative of `mellinZetaRightExt` at `s = 0` assuming continuity of the right Mellin remainder
at `0`. -/
theorem hasDerivAt_mellinZetaRightExt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {c_top : E}
    (htop : ContinuousAt (mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top)) 0) :
    HasDerivAt (mellinZetaRightExt f c_top)
      ((∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) -
        Real.eulerMascheroniConstant • c_top) 0 := by
  have h_inner : HasDerivAt
      (fun s : ℂ ↦ s • mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s - c_top)
      (∫ u : ℝ in Ioi 1, u⁻¹ • (f u - c_top)) 0 := by
    convert (hasDerivAt_id_smul_zero htop).sub (hasDerivAt_const (0 : ℂ) c_top) using 1
    rw [mellin_indicator_Ioi_zero, sub_zero]
  rw [mellinZetaRightExt_def]
  convert hasDerivAt_inv_Gamma_add_one_zero.smul h_inner using 1
  simp only [zero_smul, zero_sub, smul_neg, zero_add, Complex.Gamma_one, inv_one, one_smul,
    Complex.coe_smul]
  abel

/-- Derivative of `mellinGammaZeta` at `s = 0` under continuity of the two Mellin remainders
at `0`. -/
theorem hasDerivAt_mellinGammaZeta_zero_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {c_neg1 c_0 c_top : E}
    (h0 : ContinuousAt (mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0)) 0)
    (htop : ContinuousAt (mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top)) 0) :
    HasDerivAt (mellinGammaZeta f c_neg1 c_0 c_top)
      (mellinRegularizedIntegral f c_neg1 c_0 c_top) 0 := by
  have h := (hasDerivAt_mellinZetaLeftExt_zero h0).add (hasDerivAt_mellinZetaRightExt_zero htop)
  rw [mellinGammaZeta_def]
  convert h using 1
  rw [mellinRegularizedIntegral_def, smul_sub]
  abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On the right half-plane `1 < s.re`, `mellinZetaLeftExt` recovers
`(Complex.Gamma s)⁻¹ • mellin ((Set.Ioc 0 1).indicator f) s`. -/
theorem mellinZetaLeftExt_eq_inv_Gamma_smul_mellin {f : ℝ → E} {c_neg1 c_0 : E} {s : ℂ}
    (hs : 1 < s.re)
    (hrem : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s) :
    mellinZetaLeftExt f c_neg1 c_0 s = (Complex.Gamma s)⁻¹ • mellin ((Ioc 0 1).indicator f) s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hinv := hasMellin_indicator_Ioc_inv_smul c_neg1 hs
  have hconst := hasMellin_indicator_Ioc_const c_0 (zero_lt_one.trans hs)
  have hsum := hasMellin_add (hasMellin_add hrem hinv.1).1 hconst.1
  have hmellin : mellin ((Ioc 0 1).indicator f) s =
      mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s +
        (s - 1)⁻¹ • c_neg1 + s⁻¹ • c_0 := by
    have heq2 := hsum.2
    rw [(hasMellin_add hrem hinv.1).2, hinv.2, hconst.2] at heq2
    rw [← heq2, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    by_cases hm : u ∈ Ioc (0 : ℝ) 1
    · simp only [indicator_of_mem hm]; congr 1; abel
    · simp only [indicator_of_notMem hm, add_zero]
  rw [mellinZetaLeftExt_apply, hmellin, inv_Gamma_eq_div_Gamma_add_one hs0,
    div_eq_inv_mul s (Complex.Gamma (s + 1)), mul_smul (Complex.Gamma (s + 1))⁻¹ s]
  congr 1
  rw [smul_add, smul_add, smul_smul, smul_smul, ← div_eq_mul_inv, mul_inv_cancel₀ hs0, one_smul]

/-- On the left half-plane `s.re < 0`, `mellinZetaRightExt` recovers
`(Complex.Gamma s)⁻¹ • mellin ((Set.Ioi 1).indicator f) s`. -/
theorem mellinZetaRightExt_eq_inv_Gamma_smul_mellin {f : ℝ → E} {c_top : E} {s : ℂ}
    (hs : s.re < 0)
    (hrem : MellinConvergent ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s) :
    mellinZetaRightExt f c_top s = (Complex.Gamma s)⁻¹ • mellin ((Ioi 1).indicator f) s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hconst := hasMellin_indicator_Ioi_const c_top hs
  have hsum := hasMellin_add hrem hconst.1
  have hmellin : mellin ((Ioi 1).indicator f) s =
      mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s - s⁻¹ • c_top := by
    have heq := hsum.2
    rw [hconst.2, ← sub_eq_add_neg] at heq
    rw [← heq, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    by_cases hm : u ∈ Ioi (1 : ℝ)
    · simp only [indicator_of_mem hm, sub_add_cancel]
    · simp only [indicator_of_notMem hm, add_zero]
  rw [mellinZetaRightExt_apply, hmellin, inv_Gamma_eq_div_Gamma_add_one hs0,
    div_eq_inv_mul s (Complex.Gamma (s + 1)), mul_smul (Complex.Gamma (s + 1))⁻¹ s]
  congr 1
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hs0, one_smul]

/-- When `c_top = 0` and `1 < s.re` (or `c_neg1 = 0` and `0 < s.re`), `mellinGammaZeta` agrees with
`(Complex.Gamma s)⁻¹ • mellin f s`. -/
theorem mellinGammaZeta_eq_inv_Gamma_smul_mellin {f : ℝ → E} {c_neg1 c_0 : E} {s : ℂ}
    (hs : 0 < s.re) (hc : c_neg1 = 0 ∨ 1 < s.re)
    (h0 : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s)
    (htop : MellinConvergent ((Ioi 1).indicator f) s) :
    mellinGammaZeta f c_neg1 c_0 0 s = (Complex.Gamma s)⁻¹ • mellin f s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hconst := hasMellin_indicator_Ioc_const c_0 hs
  have hleft_eq : mellinZetaLeftExt f c_neg1 c_0 s =
      (Complex.Gamma s)⁻¹ • mellin ((Ioc 0 1).indicator f) s := by
    rcases hc with hc0 | hs1
    · have hrem0 : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦ f u - c_0) s := by
        refine h0.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        by_cases hm : u ∈ Ioc (0 : ℝ) 1
        · simp only [indicator_of_mem hm, hc0, smul_zero, sub_zero]
        · simp only [indicator_of_notMem hm]
      have hsum := hasMellin_add hrem0 hconst.1
      have hmellin : mellin ((Ioc 0 1).indicator f) s =
          mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - c_0) s + s⁻¹ • c_0 := by
        have heq := hsum.2; rw [hconst.2] at heq; rw [← heq, mellin, mellin]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        by_cases hm : u ∈ Ioc (0 : ℝ) 1 <;> simp [hm]
      have hind_eq : ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) =
          (Ioc 0 1).indicator fun u : ℝ ↦ f u - c_0 := by
        ext u; rw [hc0]; simp only [smul_zero, sub_zero]
      rw [mellinZetaLeftExt_apply, hind_eq, hc0, smul_zero, add_zero, hmellin,
        inv_Gamma_eq_div_Gamma_add_one hs0, div_eq_inv_mul s (Complex.Gamma (s + 1)),
        mul_smul (Complex.Gamma (s + 1))⁻¹ s]
      congr 1
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    · exact mellinZetaLeftExt_eq_inv_Gamma_smul_mellin hs1 h0
  have hleft_conv : MellinConvergent ((Ioc 0 1).indicator f) s := by
    rcases hc with hc0 | hs1
    · have hrem0 : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦ f u - c_0) s := by
        refine h0.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        by_cases hm : u ∈ Ioc (0 : ℝ) 1
        · simp only [indicator_of_mem hm, hc0, smul_zero, sub_zero]
        · simp only [indicator_of_notMem hm]
      refine (hrem0.add hconst.1).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      simp only [Pi.add_apply]
      by_cases hm : u ∈ Ioc (0 : ℝ) 1 <;> simp [hm, ← smul_add]
    · have hinv := (hasMellin_indicator_Ioc_inv_smul c_neg1 hs1).1
      refine ((h0.add hinv).add hconst.1).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      simp only [Pi.add_apply]
      by_cases hm : u ∈ Ioc (0 : ℝ) 1
      · simp only [indicator_of_mem hm, ← smul_add]; congr 1; abel
      · simp [hm]
  have hsplit : mellin ((Ioc 0 1).indicator f) s + mellin ((Ioi 1).indicator f) s = mellin f s := by
    rw [← (hasMellin_add hleft_conv htop).2, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rcases le_or_gt u 1 with hu1 | hu1
    · simp [show u ∈ Ioc 0 1 from ⟨hu, hu1⟩, show u ∉ Ioi (1 : ℝ) from not_lt_of_ge hu1]
    · simp [show u ∉ Ioc 0 1 from fun h ↦ h.2.not_gt hu1, show u ∈ Ioi (1 : ℝ) from hu1]
  rw [mellinGammaZeta_apply, hleft_eq, mellinZetaRightExt_zero_eq_inv_Gamma_smul_mellin f hs0,
    ← smul_add, hsplit]

/-- Analyticity of `mellinZetaLeftExt` on `{s : ℂ | -δ₀ < s.re} \ {1}` under a small-`u`
remainder bound `O(u ^ δ₀)`. -/
theorem analyticOnNhd_mellinZetaLeftExt {f : ℝ → E} {c_neg1 c_0 : E} {δ₀ : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hrem0 : (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀)) :
    AnalyticOnNhd ℂ (mellinZetaLeftExt f c_neg1 c_0) ({s : ℂ | -δ₀ < s.re} \ {1}) := by
  intro s hs
  have hrem0' : (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ (-(-δ₀))) := by
    simpa only [neg_neg] using hrem0
  have hmem : s ∈ Complex.HadamardThreeLines.verticalStrip (-δ₀) (s.re + 1) := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    exact ⟨hs.1, lt_add_one s.re⟩
  have hmellin : AnalyticAt ℂ
      (mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0)) s :=
    analyticOnNhd_mellin_verticalStrip
      (locallyIntegrableOn_indicator_Ioc_aux (locallyIntegrableOn_rem0_aux hfc c_neg1 c_0))
      (isBigO_indicator_Ioc_atTop_aux _ (s.re + 1))
      (isBigO_indicator_Ioc_nhdsGT_zero_aux hrem0') s hmem
  have hpole : AnalyticAt ℂ (fun z : ℂ ↦ (z / (z - 1)) • c_neg1) s :=
    (analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs.2)).smul
      analyticAt_const
  exact (analyticOnNhd_inv_Gamma_add_one s (mem_univ s)).smul
    (((analyticAt_id.smul hmellin).add hpole).add analyticAt_const)

/-- Analyticity of `mellinZetaRightExt` on `{s : ℂ | s.re < δ_top}` under a large-`u` remainder
bound `O(u ^ (-δ_top))`. -/
theorem analyticOnNhd_mellinZetaRightExt {f : ℝ → E} {c_top : E} {δ_top : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hrem_top : (fun u : ℝ ↦ f u - c_top) =O[atTop] (· ^ (-δ_top))) :
    AnalyticOnNhd ℂ (mellinZetaRightExt f c_top) {s : ℂ | s.re < δ_top} := by
  intro s hs
  have hmem : s ∈ Complex.HadamardThreeLines.verticalStrip (s.re - 1) δ_top := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]
    exact ⟨sub_one_lt s.re, hs⟩
  have hmellin : AnalyticAt ℂ (mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top)) s :=
    analyticOnNhd_mellin_verticalStrip
      (locallyIntegrableOn_indicator_Ioi_aux
        (hfc.sub (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)))
      (isBigO_indicator_Ioi_atTop_aux hrem_top)
      (isBigO_indicator_Ioi_nhdsGT_zero_aux _ (s.re - 1)) s hmem
  exact (analyticOnNhd_inv_Gamma_add_one s (mem_univ s)).smul
    ((analyticAt_id.smul hmellin).sub analyticAt_const)

/-- Analyticity of `mellinGammaZeta` on `verticalStrip (-δ₀) δ_top \ {1}` under small-`u` and
large-`u` power-law remainder bounds. -/
theorem analyticOnNhd_mellinGammaZeta {f : ℝ → E} {c_neg1 c_0 c_top : E} {δ₀ δ_top : ℝ}
    (hfc : LocallyIntegrableOn f (Ioi 0))
    (hrem0 : (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀))
    (hrem_top : (fun u : ℝ ↦ f u - c_top) =O[atTop] (· ^ (-δ_top))) :
    AnalyticOnNhd ℂ (mellinGammaZeta f c_neg1 c_0 c_top)
      (Complex.HadamardThreeLines.verticalStrip (-δ₀) δ_top \ {1}) := by
  have hsub1 : Complex.HadamardThreeLines.verticalStrip (-δ₀) δ_top \ {1} ⊆
      {s : ℂ | -δ₀ < s.re} \ {1} := fun s hs ↦ by
    have h := hs.1; rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] at h
    exact ⟨h.1, hs.2⟩
  have hsub2 : Complex.HadamardThreeLines.verticalStrip (-δ₀) δ_top \ {1} ⊆
      {s : ℂ | s.re < δ_top} := fun s hs ↦ by
    have h := hs.1; rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] at h
    exact h.2
  exact ((analyticOnNhd_mellinZetaLeftExt hfc hrem0).mono hsub1).add
    ((analyticOnNhd_mellinZetaRightExt hfc hrem_top).mono hsub2)

/-- Main derivative theorem at `s = 0`: under `0 < δ₀`, `0 < δ_top`, local integrability on
`(0, ∞)`, and power-law remainder bounds `O(u ^ δ₀)` at `0⁺` and `O(u ^ (-δ_top))` at `+∞`,
`mellinGammaZeta f c_neg1 c_0 c_top` has complex derivative
`mellinRegularizedIntegral f c_neg1 c_0 c_top` at `s = 0`. -/
theorem hasDerivAt_mellinGammaZeta_zero {f : ℝ → E} {c_neg1 c_0 c_top : E} {δ₀ δ_top : ℝ}
    (hδ₀ : 0 < δ₀) (hδ_top : 0 < δ_top) (hfc : LocallyIntegrableOn f (Ioi 0))
    (hrem0 : (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀))
    (hrem_top : (fun u : ℝ ↦ f u - c_top) =O[atTop] (· ^ (-δ_top))) :
    HasDerivAt (mellinGammaZeta f c_neg1 c_0 c_top)
      (mellinRegularizedIntegral f c_neg1 c_0 c_top) 0 := by
  have hrem0' : (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ (-(-δ₀))) := by
    simpa only [neg_neg] using hrem0
  have h0_mem : (0 : ℂ) ∈ Complex.HadamardThreeLines.verticalStrip (-δ₀) 1 := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; exact ⟨by simp [hδ₀], by simp⟩
  have h0_cont : ContinuousAt
      (mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0)) 0 :=
    (analyticOnNhd_mellin_verticalStrip
      (locallyIntegrableOn_indicator_Ioc_aux (locallyIntegrableOn_rem0_aux hfc c_neg1 c_0))
      (isBigO_indicator_Ioc_atTop_aux _ 1)
      (isBigO_indicator_Ioc_nhdsGT_zero_aux hrem0') 0 h0_mem).continuousAt
  have htop_mem : (0 : ℂ) ∈ Complex.HadamardThreeLines.verticalStrip (-1) δ_top := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; exact ⟨by simp, by simp [hδ_top]⟩
  have htop_cont : ContinuousAt (mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top)) 0 :=
    (analyticOnNhd_mellin_verticalStrip
      (locallyIntegrableOn_indicator_Ioi_aux
        (hfc.sub (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)))
      (isBigO_indicator_Ioi_atTop_aux hrem_top)
      (isBigO_indicator_Ioi_nhdsGT_zero_aux _ (-1)) 0 htop_mem).continuousAt
  exact hasDerivAt_mellinGammaZeta_zero_of_continuousAt h0_cont htop_cont

/-- `deriv` form of `hasDerivAt_mellinGammaZeta_zero`. -/
theorem deriv_mellinGammaZeta_zero {f : ℝ → E} {c_neg1 c_0 c_top : E} {δ₀ δ_top : ℝ}
    (hδ₀ : 0 < δ₀) (hδ_top : 0 < δ_top) (hfc : LocallyIntegrableOn f (Ioi 0))
    (hrem0 : (fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) =O[𝓝[>] 0] (· ^ δ₀))
    (hrem_top : (fun u : ℝ ↦ f u - c_top) =O[atTop] (· ^ (-δ_top))) :
    deriv (mellinGammaZeta f c_neg1 c_0 c_top) 0 =
      mellinRegularizedIntegral f c_neg1 c_0 c_top :=
  (hasDerivAt_mellinGammaZeta_zero hδ₀ hδ_top hfc hrem0 hrem_top).deriv

end HalfPlaneAndDerivZero

/-! ### Euler-derivative transgression, inversion, and multiplicative rescaling -/

section TransgressionAndRescaling

private lemma tendsto_setIntegral_Ioc_right_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hh : IntegrableOn h (Ioc 0 1)) :
    Tendsto (fun a : ℝ ↦ ∫ u : ℝ in Ioc a 1, h u) (𝓝[>] 0) (𝓝 (∫ u : ℝ in Ioc 0 1, h u)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have h_eq : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (∫ u : ℝ in Ioc a 1, h u) = ∫ u : ℝ, (Ioc a 1).indicator h u ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_left ha.1.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖h u‖)
    (Eventually.of_forall fun _ ↦ hh.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun a ↦ Eventually.of_forall fun u ↦ ?_) hh.norm ?_).congr'
    (h_eq.mono fun _ h ↦ h.symm)
  · by_cases hu : u ∈ Ioc a 1 <;> simp [hu]
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun u (hu : u ∈ Ioc 0 1) ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu.1] with a (ha : a ∈ Ioo 0 u)
    have hu_mem : u ∈ Ioc a 1 := ⟨ha.2, hu.2⟩
    exact (indicator_of_mem hu_mem h).symm

private lemma integral_Ioc_zero_one_of_hasDerivAt_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} {g_0 : E}
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u) (hg'0 : IntegrableOn g' (Ioc 0 1))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 g_0)) :
    (∫ u : ℝ in Ioc 0 1, g' u) = g 1 - g_0 := by
  have hev : (fun a : ℝ ↦ ∫ u : ℝ in Ioc a 1, g' u) =ᶠ[𝓝[>] 0] fun a : ℝ ↦ g 1 - g a := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    rw [← intervalIntegral.integral_of_le ha.2.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) ?_
    · rw [uIcc_of_le ha.2.le] at hu; exact hderiv u (ha.1.trans_le hu.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      exact hg'0.mono_set (Ioc_subset_Ioc_left ha.1.le)
  exact tendsto_nhds_unique ((tendsto_setIntegral_Ioc_right_one hg'0).congr' hev)
    (tendsto_const_nhds.sub h0)

private lemma intervalIntegral_inv_sq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : E) :
    (∫ u : ℝ in a..b, u⁻¹ • (u⁻¹ • v)) = (a⁻¹ - b⁻¹) • v := by
  have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • (u⁻¹ • v)) (fun u : ℝ ↦ (u ^ (-2 : ℝ)) • v) (uIcc a b) :=
    fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le (lt_min ha hb) hu.1
      simp only [smul_smul, ← Real.rpow_neg_one, ← Real.rpow_add hu0]; norm_num
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
    integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt ha hb⟩)]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  ring

private lemma intervalIntegral_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : E) :
    (∫ u : ℝ in a..b, u⁻¹ • v) = (Real.log b - Real.log a) • v := by
  rw [intervalIntegral.integral_smul_const, integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']

private lemma integral_Ioc_comp_mul_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 < a) (h : ℝ → F) :
    (∫ u : ℝ in Ioc 0 1, u⁻¹ • h (a * u)) = ∫ v : ℝ in Ioc 0 a, v⁻¹ • h v := by
  have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • h (a * u))
      (fun u : ℝ ↦ a • ((fun v : ℝ ↦ v⁻¹ • h v) (a * u))) (Ioc 0 1) := fun u _ ↦ by
    change u⁻¹ • h (a * u) = a • ((a * u)⁻¹ • h (a * u))
    rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_smul,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun v : ℝ ↦ v⁻¹ • h v) ha.ne',
    mul_zero, mul_one, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
    intervalIntegral.integral_of_le ha.le]

private lemma integral_Ioi_comp_mul_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 < a) (h : ℝ → F) :
    (∫ u : ℝ in Ioi 1, u⁻¹ • h (a * u)) = ∫ v : ℝ in Ioi a, v⁻¹ • h v := by
  have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • h (a * u))
      (fun u : ℝ ↦ a • ((fun v : ℝ ↦ v⁻¹ • h v) (a * u))) (Ioi 1) := fun u _ ↦ by
    change u⁻¹ • h (a * u) = a • ((a * u)⁻¹ • h (a * u))
    rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_smul,
    integral_comp_mul_left_Ioi' (fun v : ℝ ↦ v⁻¹ • h v) 1 ha, mul_one]

private lemma split_interval_shift_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 < a) {g₀ g₁ b : ℝ → F}
    (hg₀ : IntegrableOn g₀ (Ioc 0 1)) (hg₁ : IntegrableOn g₁ (Ioi 1))
    (hb : IntervalIntegrable b volume 1 a) (hrel : ∀ v, g₁ v - g₀ v = b v) :
    ((∫ v : ℝ in Ioc 0 a, g₀ v) + ∫ v : ℝ in Ioi a, g₁ v) -
      ((∫ v : ℝ in Ioc 0 1, g₀ v) + ∫ v : ℝ in Ioi 1, g₁ v) = -(∫ v : ℝ in (1 : ℝ)..a, b v) := by
  have hg₀_01 : IntervalIntegrable g₀ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg₀
  have hg₀_1a : IntervalIntegrable g₀ volume 1 a := by
    rcases le_or_gt 1 a with h1a | ha1
    · have hg₁_1a : IntervalIntegrable g₁ volume 1 a :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h1a).mpr (hg₁.mono_set Ioc_subset_Ioi_self)
      convert hg₁_1a.sub hb using 1; ext v; simp [← hrel v]
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).mpr
        (hg₀.mono_set (Ioc_subset_Ioc_left ha.le))).symm
  have hg₁_a1 : IntervalIntegrable g₁ volume a 1 := by
    convert hg₀_1a.symm.add hb.symm using 1; ext v; simp [← hrel v]
  have h1 : (∫ v : ℝ in Ioc 0 a, g₀ v) - ∫ v : ℝ in Ioc 0 1, g₀ v =
      ∫ v : ℝ in (1 : ℝ)..a, g₀ v := by
    rw [← intervalIntegral.integral_of_le ha.le, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_interval_sub_left (hg₀_01.trans hg₀_1a) hg₀_01
  have h2 : (∫ v : ℝ in Ioi a, g₁ v) - ∫ v : ℝ in Ioi 1, g₁ v =
      -(∫ v : ℝ in (1 : ℝ)..a, g₁ v) := by
    rw [← intervalIntegral.integral_symm,
      ← intervalIntegral.integral_interval_add_Ioi' hg₁_a1 hg₁, add_sub_cancel_right]
  have h3 : (∫ v : ℝ in (1 : ℝ)..a, g₀ v) - ∫ v : ℝ in (1 : ℝ)..a, g₁ v =
      -(∫ v : ℝ in (1 : ℝ)..a, b v) := by
    rw [← intervalIntegral.integral_sub hg₀_1a hg₁_a1.symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v _ ↦ by simp [← hrel v]
  calc
    ((∫ v : ℝ in Ioc 0 a, g₀ v) + ∫ v : ℝ in Ioi a, g₁ v) -
        ((∫ v : ℝ in Ioc 0 1, g₀ v) + ∫ v : ℝ in Ioi 1, g₁ v)
      = ((∫ v : ℝ in Ioc 0 a, g₀ v) - ∫ v : ℝ in Ioc 0 1, g₀ v) +
          ((∫ v : ℝ in Ioi a, g₁ v) - ∫ v : ℝ in Ioi 1, g₁ v) := by abel
    _ = (∫ v : ℝ in (1 : ℝ)..a, g₀ v) - ∫ v : ℝ in (1 : ℝ)..a, g₁ v := by
        rw [h1, h2, sub_eq_add_neg]
    _ = -(∫ v : ℝ in (1 : ℝ)..a, b v) := h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Euler-Derivative Transgression Theorem**: if `g` has derivative `g'` on `(0, ∞)` with
`g' ∈ L¹((0, 1]) ∩ L¹((1, ∞))`, `g(u) → g_0` as `u → 0⁺`, and `g(u) → g_top` as `u → +∞`, then
`mellinRegularizedIntegral (fun u ↦ u • g' u) 0 0 0 = g_top - g_0`. -/
theorem mellinRegularizedIntegral_mul_deriv {g g' : ℝ → E} {g_0 g_top : E}
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u)
    (hg'0 : IntegrableOn g' (Ioc 0 1)) (hg'top : IntegrableOn g' (Ioi 1))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 g_0)) (htop : Tendsto g atTop (𝓝 g_top)) :
    mellinRegularizedIntegral (fun u ↦ u • g' u) 0 0 0 = g_top - g_0 := by
  have h1 : (∫ u : ℝ in Ioc 0 1, u⁻¹ • (u • g' u - u⁻¹ • (0 : E) - 0)) = g 1 - g_0 := by
    have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • (u • g' u - u⁻¹ • (0 : E) - 0)) g' (Ioc 0 1) :=
      fun u hu ↦ by simp [smul_smul, inv_mul_cancel₀ hu.1.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      integral_Ioc_zero_one_of_hasDerivAt_of_tendsto hderiv hg'0 h0]
  have h2 : (∫ u : ℝ in Ioi 1, u⁻¹ • (u • g' u - 0)) = g_top - g 1 := by
    have hcongr : EqOn (fun u : ℝ ↦ u⁻¹ • (u • g' u - 0)) g' (Ioi 1) := fun u hu ↦ by
      simp [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans hu).ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun u hu ↦ hderiv u (zero_lt_one.trans_le hu)) hg'top htop]
  rw [mellinRegularizedIntegral_def, h1, h2, sub_zero, sub_zero, smul_zero, add_zero]
  abel

/-- **Operator Transgression Theorem**: if a continuous `ℂ`-linear map `L : E →L[ℂ] F` annihilates
the asymptotic coefficients `c_neg1, c_0, c_top` and satisfies `L (f u) = u • g' u` on `(0, ∞)`,
then `L (mellinRegularizedIntegral f c_neg1 c_0 c_top) = g_top - g_0`. -/
theorem map_mellinRegularizedIntegral_eq_sub_of_transgression {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℝ → E} {c_neg1 c_0 c_top : E} {g g' : ℝ → F} {g_0 g_top : F}
    (h0_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - c_top)) (Ioi 1))
    (hc_neg1 : L c_neg1 = 0) (hc_0 : L c_0 = 0) (hc_top : L c_top = 0)
    (htrans : ∀ u ∈ Ioi (0 : ℝ), L (f u) = u • g' u)
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u)
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 g_0)) (htop : Tendsto g atTop (𝓝 g_top)) :
    L (mellinRegularizedIntegral f c_neg1 c_0 c_top) = g_top - g_0 := by
  have hg'0 : IntegrableOn g' (Ioc 0 1) := by
    have hc : IntegrableOn (fun u : ℝ ↦ L (u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0))) (Ioc 0 1) :=
      L.integrable_comp h0_int
    refine hc.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    change L (u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) = g' u
    rw [map_real_smul_aux, map_sub, map_sub, map_real_smul_aux, hc_neg1, hc_0, smul_zero, sub_zero,
      sub_zero, htrans u hu.1, smul_smul, inv_mul_cancel₀ hu.1.ne', one_smul]
  have hg'top : IntegrableOn g' (Ioi 1) := by
    have hc : IntegrableOn (fun u : ℝ ↦ L (u⁻¹ • (f u - c_top))) (Ioi 1) :=
      L.integrable_comp htop_int
    refine hc.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    change L (u⁻¹ • (f u - c_top)) = g' u
    rw [map_real_smul_aux, map_sub, hc_top, sub_zero, htrans u (zero_lt_one.trans hu),
      smul_smul, inv_mul_cancel₀ (zero_lt_one.trans hu).ne', one_smul]
  rw [map_mellinRegularizedIntegral L h0_int htop_int, hc_neg1, hc_0, hc_top,
    mellinRegularizedIntegral_congr_Ioi (f₁ := L ∘ f) (f₂ := fun u ↦ u • g' u)
      (fun u hu ↦ htrans u hu),
    mellinRegularizedIntegral_mul_deriv hderiv hg'0 hg'top h0 htop]

/-- Inversion symmetry `u ↦ u⁻¹` of `mellinRegularizedIntegral` when `c_neg1 = 0`. -/
theorem mellinRegularizedIntegral_comp_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℝ → F) (c_0 c_top : F) :
    mellinRegularizedIntegral (fun u : ℝ ↦ f u⁻¹) 0 c_top c_0 =
      mellinRegularizedIntegral f 0 c_0 c_top -
        (2 * Real.eulerMascheroniConstant) • (c_0 - c_top) := by
  have hinv_gen : ∀ (g : ℝ → F) (d : F),
      (∫ u : ℝ in Ioc 0 1, u⁻¹ • (g u⁻¹ - d)) = ∫ v : ℝ in Ioi 1, v⁻¹ • (g v - d) := fun g d ↦ by
    have h1 := integral_comp_rpow_Ioi
      (fun v : ℝ ↦ (Ioi 1).indicator (fun t ↦ t⁻¹ • (g t - d)) v) (p := -1) (by norm_num)
    have hlhs : (∫ u : ℝ in Ioc 0 1, u⁻¹ • (g u⁻¹ - d)) =
        ∫ u : ℝ in Ioi 0, (Ioc 0 1).indicator (fun t ↦ t⁻¹ • (g t⁻¹ - d)) u := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      congr 1 with u
      by_cases hu : u ∈ Ioc (0 : ℝ) 1
      · have hu0 : u ∈ Ioi (0 : ℝ) := hu.1
        rw [indicator_of_mem hu, indicator_of_mem hu0, indicator_of_mem hu]
      · rw [indicator_of_notMem hu]
        by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hu0, indicator_of_notMem hu]
        · rw [indicator_of_notMem hu0]
    have hrhs : (∫ v : ℝ in Ioi 1, v⁻¹ • (g v - d)) =
        ∫ v : ℝ in Ioi 0, (Ioi 1).indicator (fun t ↦ t⁻¹ • (g t - d)) v := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1 with v
      by_cases hv : v ∈ Ioi (1 : ℝ)
      · have hv0 : v ∈ Ioi (0 : ℝ) := zero_lt_one.trans hv
        rw [indicator_of_mem hv, indicator_of_mem hv0, indicator_of_mem hv]
      · rw [indicator_of_notMem hv]
        by_cases hv0 : v ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hv0, indicator_of_notMem hv]
        · rw [indicator_of_notMem hv0]
    rw [hlhs, hrhs, ← h1]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hae1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by
      rw [ae_iff]
      simp [Set.ofPred_eq_eq_singleton]
    filter_upwards [hae1] with u (hu : u ≠ 1) (hupos : 0 < u)
    simp only [Real.rpow_neg_one, abs_neg, abs_one, one_mul]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hu_mem : u ∈ Ioc 0 1 := ⟨hupos, hlt.le⟩
      have huinv_mem : u⁻¹ ∈ Ioi (1 : ℝ) := (one_lt_inv₀ hupos).mpr hlt
      rw [indicator_of_mem hu_mem, indicator_of_mem huinv_mem,
        inv_inv, smul_smul, show (-1 : ℝ) - 1 = -2 by norm_num, ← Real.rpow_add_one hupos.ne',
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    · rw [indicator_of_notMem (fun h : u ∈ Ioc 0 1 ↦ h.2.not_gt hgt),
        indicator_of_notMem (show u⁻¹ ∉ Ioi (1 : ℝ) by
          simp only [mem_Ioi, not_lt]; exact inv_le_one_of_one_le₀ hgt.le), smul_zero]
  have hinv_Ioc := hinv_gen f c_top
  have hinv_Ioi : (∫ u : ℝ in Ioi 1, u⁻¹ • (f u⁻¹ - c_0)) =
      ∫ v : ℝ in Ioc 0 1, v⁻¹ • (f v - c_0) := by
    simpa only [inv_inv] using (hinv_gen (fun u ↦ f u⁻¹) c_0).symm
  rw [mellinRegularizedIntegral_def, mellinRegularizedIntegral_def]
  simp only [smul_zero, sub_zero]
  rw [hinv_Ioc, hinv_Ioi, show c_top - c_0 = -(c_0 - c_top) by abel, smul_neg, two_mul, add_smul]
  abel

/-- **Multiplicative Rescaling Law for `mellinRegularizedIntegral`**: for every `0 < a`, dilating
`f` by `a` shifts `mellinRegularizedIntegral` by `-Real.log a • (c_0 - c_top)`. -/
theorem mellinRegularizedIntegral_comp_mul_left {a : ℝ} (ha : 0 < a) {f : ℝ → E}
    {c_neg1 c_0 c_top : E}
    (h0_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - u⁻¹ • c_neg1 - c_0)) (Ioc 0 1))
    (htop_int : IntegrableOn (fun u : ℝ ↦ u⁻¹ • (f u - c_top)) (Ioi 1)) :
    mellinRegularizedIntegral (fun u : ℝ ↦ f (a * u)) (a⁻¹ • c_neg1) c_0 c_top =
      mellinRegularizedIntegral f c_neg1 c_0 c_top - Real.log a • (c_0 - c_top) := by
  have hleft_sub : (∫ u : ℝ in Ioc 0 1, u⁻¹ • (f (a * u) - u⁻¹ • (a⁻¹ • c_neg1) - c_0)) =
      ∫ v : ℝ in Ioc 0 a, v⁻¹ • (f v - v⁻¹ • c_neg1 - c_0) := by
    have hfn : (fun u : ℝ ↦ u⁻¹ • (f (a * u) - u⁻¹ • (a⁻¹ • c_neg1) - c_0)) =
        fun u : ℝ ↦ u⁻¹ • ((fun v ↦ f v - v⁻¹ • c_neg1 - c_0) (a * u)) := by
      ext u; simp only [smul_smul, mul_inv, mul_comm a⁻¹ u⁻¹]
    rw [hfn, integral_Ioc_comp_mul_inv ha (fun v ↦ f v - v⁻¹ • c_neg1 - c_0)]
  have hright_sub := integral_Ioi_comp_mul_inv ha (fun v ↦ f v - c_top)
  have hinv_c : ContinuousOn (fun v : ℝ ↦ v⁻¹) (uIcc 1 a) :=
    continuousOn_inv₀.mono fun v hv ↦ (lt_of_lt_of_le (lt_min zero_lt_one ha) hv.1).ne'
  have hb1 : IntervalIntegrable (fun v : ℝ ↦ v⁻¹ • (v⁻¹ • c_neg1)) volume 1 a :=
    (hinv_c.smul (hinv_c.smul continuousOn_const)).intervalIntegrable
  have hb2 : IntervalIntegrable (fun v : ℝ ↦ v⁻¹ • (c_0 - c_top)) volume 1 a :=
    (hinv_c.smul continuousOn_const).intervalIntegrable
  have hcore := split_interval_shift_aux ha h0_int htop_int (hb1.add hb2) fun v ↦ by
    change v⁻¹ • (f v - c_top) - v⁻¹ • (f v - v⁻¹ • c_neg1 - c_0) =
      v⁻¹ • (v⁻¹ • c_neg1) + v⁻¹ • (c_0 - c_top)
    rw [← smul_add, ← smul_sub]; congr 1; abel
  have hb_eval : -(∫ v : ℝ in (1 : ℝ)..a, (fun t ↦ t⁻¹ • (t⁻¹ • c_neg1)) v +
        (fun t ↦ t⁻¹ • (c_0 - c_top)) v) =
      (a⁻¹ - 1) • c_neg1 - Real.log a • (c_0 - c_top) := by
    rw [intervalIntegral.integral_add hb1 hb2,
      intervalIntegral_inv_sq_smul zero_lt_one ha c_neg1,
      intervalIntegral_inv_smul zero_lt_one ha (c_0 - c_top), inv_one, Real.log_one, sub_zero,
      neg_add, ← neg_smul, show -(1 - a⁻¹) = a⁻¹ - 1 by ring, ← sub_eq_add_neg]
  have hIa := eq_add_of_sub_eq' (hcore.trans hb_eval)
  rw [mellinRegularizedIntegral_def, mellinRegularizedIntegral_def, hleft_sub, hright_sub, hIa,
    sub_smul, one_smul]
  abel

/-- **Multiplicative Rescaling Law for `mellinGammaZeta`**: for `0 < a` and `s ∉ {0, 1}`, dilating
`f` by `a` scales `mellinGammaZeta` by `(a : ℂ) ^ (-s)`. -/
theorem mellinGammaZeta_comp_mul_left {a : ℝ} (ha : 0 < a) {f : ℝ → E} {c_neg1 c_0 c_top : E}
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hm0 : MellinConvergent ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s)
    (hmtop : MellinConvergent ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s) :
    mellinGammaZeta (fun u ↦ f (a * u)) (a⁻¹ • c_neg1) c_0 c_top s =
      (a : ℂ) ^ (-s) • mellinGammaZeta f c_neg1 c_0 c_top s := by
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpow_neg1 : (a : ℂ) ^ (-s) * (a : ℂ) ^ (s - 1) = (a : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ ha_c, show -s + (s - 1) = -1 by ring, Complex.cpow_neg_one]
  have hpow_zero : (a : ℂ) ^ (-s) * (a : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ ha_c, neg_add_cancel, Complex.cpow_zero]
  have hmul_pow : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ (s - 1) = (a : ℂ) ^ (-s) * ((a : ℂ) * ((a * u : ℝ) : ℂ) ^ (s - 1)) := fun u _ ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow ha.le, ← mul_assoc, ← mul_assoc]
    have h1 : (a : ℂ) ^ (-s) * (a : ℂ) * (a : ℂ) ^ (s - 1) = 1 := by
      calc (a : ℂ) ^ (-s) * (a : ℂ) * (a : ℂ) ^ (s - 1)
        _ = (a : ℂ) * ((a : ℂ) ^ (-s) * (a : ℂ) ^ (s - 1)) := by ring
        _ = (a : ℂ) * (a : ℂ)⁻¹ := by rw [hpow_neg1]
        _ = 1 := mul_inv_cancel₀ ha_c
    rw [h1, one_mul]
  let g₀ : ℝ → E := fun v ↦ (v : ℂ) ^ (s - 1) • (f v - v⁻¹ • c_neg1 - c_0)
  let g₁ : ℝ → E := fun v ↦ (v : ℂ) ^ (s - 1) • (f v - c_top)
  have hm0_eq : mellin ((Ioc 0 1).indicator fun u : ℝ ↦ f u - u⁻¹ • c_neg1 - c_0) s =
      ∫ v : ℝ in Ioc 0 1, g₀ v := mellin_indicator_Ioc_eq _ s
  have hmtop_eq : mellin ((Ioi 1).indicator fun u : ℝ ↦ f u - c_top) s = ∫ v : ℝ in Ioi 1, g₁ v :=
    TauCeti.mellin_indicator_Ioi (fun u : ℝ ↦ f u - c_top) zero_le_one s
  have hlhs_left : mellin ((Ioc 0 1).indicator
      fun u : ℝ ↦ f (a * u) - u⁻¹ • (a⁻¹ • c_neg1) - c_0) s =
      (a : ℂ) ^ (-s) • ∫ v : ℝ in Ioc 0 a, g₀ v := by
    have hind : mellin ((Ioc 0 1).indicator
        fun u : ℝ ↦ f (a * u) - u⁻¹ • (a⁻¹ • c_neg1) - c_0) s =
        ∫ u : ℝ in Ioc 0 1, (a : ℂ) ^ (-s) • (a • g₀ (a * u)) := by
      rw [mellin_indicator_Ioc_eq]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hsmul_inv : u⁻¹ • (a⁻¹ • c_neg1) = (a * u)⁻¹ • c_neg1 := by
        rw [smul_smul, mul_inv, mul_comm]
      dsimp only [g₀]
      rw [hsmul_inv, hmul_pow u hu.1, ← Complex.coe_smul a, smul_smul, smul_smul, ← mul_assoc]
    rw [hind, integral_smul, integral_smul, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left g₀ ha.ne', mul_zero, mul_one, smul_smul,
      mul_inv_cancel₀ ha.ne', one_smul, intervalIntegral.integral_of_le ha.le]
  have hlhs_right : mellin ((Ioi 1).indicator fun u : ℝ ↦ f (a * u) - c_top) s =
      (a : ℂ) ^ (-s) • ∫ v : ℝ in Ioi a, g₁ v := by
    rw [TauCeti.mellin_indicator_Ioi _ zero_le_one]
    have hcongr : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (f (a * u) - c_top))
        (fun u : ℝ ↦ (a : ℂ) ^ (-s) • (a • g₁ (a * u))) (Ioi 1) := fun u hu ↦ by
      simp only [hmul_pow u (zero_lt_one.trans hu), ← Complex.coe_smul, smul_smul, g₁]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_smul, integral_smul,
      integral_comp_mul_left_Ioi' g₁ 1 ha, mul_one]
  have hg₀_int : IntegrableOn g₀ (Ioc 0 1) := by
    have h : IntegrableOn ((Ioc 0 1).indicator g₀) (Ioi 0) :=
      hm0.congr_fun (fun v _ ↦ by
        by_cases hv : v ∈ Ioc (0 : ℝ) 1
        · simp only [indicator_of_mem hv, g₀]
        · simp only [indicator_of_notMem hv, smul_zero]) measurableSet_Ioi
    have h_sub : IntegrableOn ((Ioc 0 1).indicator g₀) (Ioc 0 1) :=
      h.mono_set Ioc_subset_Ioi_self
    exact h_sub.congr_fun (fun v hv ↦ indicator_of_mem hv g₀) measurableSet_Ioc
  have hg₁_int : IntegrableOn g₁ (Ioi 1) :=
    (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mp hmtop
  have hcpow_c : ∀ r : ℂ, ContinuousOn (fun v : ℝ ↦ (v : ℂ) ^ r) (uIcc 1 a) := fun r ↦
    (Complex.continuous_ofReal.continuousOn.cpow_const fun v hv ↦ Or.inl
      (lt_of_lt_of_le (lt_min zero_lt_one ha) hv.1))
  have hb1 : IntervalIntegrable (fun v : ℝ ↦ ((v : ℂ) ^ (s - 2)) • c_neg1) volume 1 a :=
    ((hcpow_c (s - 2)).smul continuousOn_const).intervalIntegrable
  have hb2 : IntervalIntegrable (fun v : ℝ ↦ ((v : ℂ) ^ (s - 1)) • (c_0 - c_top)) volume 1 a :=
    ((hcpow_c (s - 1)).smul continuousOn_const).intervalIntegrable
  let b : ℝ → E := fun v ↦ (v : ℂ) ^ (s - 1) • (v⁻¹ • c_neg1 + (c_0 - c_top))
  have hb_congr : EqOn b (fun v ↦ ((v : ℂ) ^ (s - 2)) • c_neg1 +
      ((v : ℂ) ^ (s - 1)) • (c_0 - c_top)) (uIcc 1 a) := fun v hv ↦ by
    have hv0 : (v : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (lt_min zero_lt_one ha) hv.1).ne'
    simp only [b, smul_add, ← Complex.coe_smul, Complex.ofReal_inv, smul_smul,
      ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hv0, show s - 1 + -1 = s - 2 by ring]
  have hb_int : IntervalIntegrable b volume 1 a :=
    (hb1.add hb2).congr (fun v hv ↦ (hb_congr ⟨hv.1.le, hv.2⟩).symm)
  have hcore := split_interval_shift_aux ha hg₀_int hg₁_int hb_int fun v ↦ by
    simp only [g₀, g₁, b, ← smul_sub]; congr 1; abel
  have hb_eval : -(∫ v : ℝ in (1 : ℝ)..a, b v) =
      (-(((a : ℂ) ^ (s - 1) - 1) / (s - 1))) • c_neg1 -
        (((a : ℂ) ^ s - 1) / s) • (c_0 - c_top) := by
    rw [intervalIntegral.integral_congr hb_congr, intervalIntegral.integral_add hb1 hb2,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      integral_cpow (Or.inr ⟨by intro h; apply hs1_sub; linear_combination h,
        notMem_uIcc_of_lt zero_lt_one ha⟩),
      integral_cpow (Or.inr ⟨by intro h; apply hs0; linear_combination h,
        notMem_uIcc_of_lt zero_lt_one ha⟩),
      show s - 2 + 1 = s - 1 by ring, sub_add_cancel, Complex.ofReal_one, Complex.one_cpow,
      Complex.one_cpow, neg_add, ← neg_smul, ← sub_eq_add_neg]
  have hIa := eq_add_of_sub_eq' (hcore.trans hb_eval)
  simp only [mellinGammaZeta_apply, mellinZetaLeftExt_apply, mellinZetaRightExt_apply,
    hlhs_left, hlhs_right, hm0_eq, hmtop_eq, ← smul_add]
  rw [smul_comm ((a : ℂ) ^ (-s)) (Complex.Gamma (s + 1))⁻¹]
  congr 1
  set I₁ := (∫ v : ℝ in Ioc 0 1, g₀ v) + ∫ v : ℝ in Ioi 1, g₁ v
  have hlhs_alg : s • ((a : ℂ) ^ (-s) • ∫ v : ℝ in Ioc 0 a, g₀ v) +
        (s / (s - 1)) • (a⁻¹ • c_neg1) + c_0 +
      (s • ((a : ℂ) ^ (-s) • ∫ v : ℝ in Ioi a, g₁ v) - c_top) =
      ((a : ℂ) ^ (-s) * s) • ((∫ v : ℝ in Ioc 0 a, g₀ v) + ∫ v : ℝ in Ioi a, g₁ v) +
        ((s / (s - 1)) * (a : ℂ)⁻¹) • c_neg1 + (c_0 - c_top) := by
    rw [← Complex.coe_smul a⁻¹ c_neg1, Complex.ofReal_inv, smul_smul s, smul_smul s,
      smul_smul (s / (s - 1)), mul_comm s ((a : ℂ) ^ (-s)), smul_add]
    abel
  have hrhs_alg : (a : ℂ) ^ (-s) •
      (s • (∫ v : ℝ in Ioc 0 1, g₀ v) + (s / (s - 1)) • c_neg1 + c_0 +
        (s • (∫ v : ℝ in Ioi 1, g₁ v) - c_top)) =
      ((a : ℂ) ^ (-s) * s) • I₁ + ((a : ℂ) ^ (-s) * (s / (s - 1))) • c_neg1 +
        (a : ℂ) ^ (-s) • (c_0 - c_top) := by
    have : s • (∫ v : ℝ in Ioc 0 1, g₀ v) + (s / (s - 1)) • c_neg1 + c_0 +
        (s • (∫ v : ℝ in Ioi 1, g₁ v) - c_top) =
        s • I₁ + (s / (s - 1)) • c_neg1 + (c_0 - c_top) := by simp only [I₁, smul_add]; abel
    rw [this, smul_add, smul_add, smul_smul, smul_smul]
  have hc1_smul : (((a : ℂ) ^ (-s) * s) * -(((a : ℂ) ^ (s - 1) - 1) / (s - 1))) • c_neg1 +
      ((s / (s - 1)) * (a : ℂ)⁻¹) • c_neg1 =
      ((a : ℂ) ^ (-s) * (s / (s - 1))) • c_neg1 := by
    rw [← add_smul]
    congr 1
    have : (a : ℂ) ^ (-s) * ((a : ℂ) ^ (s - 1) - 1) = (a : ℂ)⁻¹ - (a : ℂ) ^ (-s) := by
      rw [mul_sub, mul_one, hpow_neg1]
    calc ((a : ℂ) ^ (-s) * s) * -(((a : ℂ) ^ (s - 1) - 1) / (s - 1)) + s / (s - 1) * (a : ℂ)⁻¹
      _ = -(s / (s - 1)) * ((a : ℂ) ^ (-s) * ((a : ℂ) ^ (s - 1) - 1)) +
          s / (s - 1) * (a : ℂ)⁻¹ := by ring
      _ = -(s / (s - 1)) * ((a : ℂ)⁻¹ - (a : ℂ) ^ (-s)) + s / (s - 1) * (a : ℂ)⁻¹ := by rw [this]
      _ = (a : ℂ) ^ (-s) * (s / (s - 1)) := by ring
  have hc2_smul : (c_0 - c_top) -
      (((a : ℂ) ^ (-s) * s) * (((a : ℂ) ^ s - 1) / s)) • (c_0 - c_top) =
      (a : ℂ) ^ (-s) • (c_0 - c_top) := by
    have hcoeff : (1 : ℂ) - ((a : ℂ) ^ (-s) * s) * (((a : ℂ) ^ s - 1) / s) = (a : ℂ) ^ (-s) := by
      have : (a : ℂ) ^ (-s) * ((a : ℂ) ^ s - 1) = 1 - (a : ℂ) ^ (-s) := by
        rw [mul_sub, mul_one, hpow_zero]
      calc (1 : ℂ) - ((a : ℂ) ^ (-s) * s) * (((a : ℂ) ^ s - 1) / s)
        _ = 1 - ((a : ℂ) ^ (-s) * ((a : ℂ) ^ s - 1)) := by field_simp [hs0]
        _ = 1 - (1 - (a : ℂ) ^ (-s)) := by rw [this]
        _ = (a : ℂ) ^ (-s) := by ring
    calc (c_0 - c_top) - (((a : ℂ) ^ (-s) * s) * (((a : ℂ) ^ s - 1) / s)) • (c_0 - c_top)
      _ = ((1 : ℂ) - ((a : ℂ) ^ (-s) * s) * (((a : ℂ) ^ s - 1) / s)) • (c_0 - c_top) := by
          rw [sub_smul, one_smul]
      _ = (a : ℂ) ^ (-s) • (c_0 - c_top) := by rw [hcoeff]
  rw [hlhs_alg, hrhs_alg, hIa, smul_add, smul_sub, smul_smul, smul_smul, ← hc1_smul, ← hc2_smul]
  abel

end TransgressionAndRescaling

end MeasureTheory

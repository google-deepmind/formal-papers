module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Basic
public import TauCeti.Analysis.Pseudodifferential.RightQuantization

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Laplacian
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Interpolated `τ`-Quantization, Jordan–Weyl Symmetrization, and Left-Symbol Reduction

Evaluating a phase-space symbol `a(x, ξ)` along the interpolated chord `(1 - τ) x + τ y` embeds
left Kohn–Nirenberg quantization (`τ = 0`) and right quantization (`τ = 1`) into a one-parameter
family `Op_τ(a)` whose midpoint `τ = 1 / 2` is Hermann Weyl's symmetric quantization `a^w(x, D)`.
This module establishes oscillatory-integral formulas, exact invariance on spatial and frequency
multipliers, Jordan–Weyl symmetrization on coupled linear position-momentum observables, and exact
reduction of compactly supported `S^m_{1,0}` symbols to uniform left Kohn–Nirenberg symbols
`a.ofTau τ ha` and `a.ofWeyl ha`.

## Main declarations

* `TauCeti.tauAmplitude`, `TauCeti.tauQuantizeValue`, `TauCeti.weylQuantizeValue`:
  `τ`-interpolated phase-space amplitudes, `τ`-quantization, and midpoint Weyl quantization.
* `TauCeti.tauQuantizeValue_eq_smul_oscillatoryIntegral`,
  `TauCeti.weylQuantizeValue_eq_smul_oscillatoryIntegral`, `TauCeti.tauQuantizeValue_zero`,
  `TauCeti.tauQuantizeValue_one`, `TauCeti.tauQuantizeValue_const`,
  `TauCeti.tauQuantizeValue_comp_snd`, `TauCeti.tauQuantizeValue_comp_fst`,
  `TauCeti.tauQuantizeValue_inner_mul_inner`, `TauCeti.weylQuantizeValue_inner_mul_inner`,
  `TauCeti.exists_tauQuantizeValue_inner_mul_inner_ne`: oscillatory representations, multiplier
  invariance, Jordan–Weyl symmetrization, and `τ`-separation witness.
* `TauCeti.Symbol.ofTau`, `TauCeti.Symbol.ofWeyl`, `TauCeti.Symbol.isUniform_ofTau`,
  `TauCeti.Symbol.isUniform_ofWeyl`, `TauCeti.Symbol.spatialDeriv_ofTau`,
  `TauCeti.Symbol.frequencyDeriv_ofTau`, `TauCeti.Symbol.ofTau_zero`, `TauCeti.Symbol.ofTau_one`,
  `TauCeti.Symbol.quantizeSchwartzValue_ofTau`, `TauCeti.Symbol.quantizeSchwartzValue_ofWeyl`:
  uniform Kohn–Nirenberg left symbols of `Op_τ(a)` and `a^w(x, D)` and exact operator reduction on
  Schwartz space.

## References

* Abdelwaheb Ifa, Michel Rouleux, *The flux norm, Bohr-Sommerfeld Quantization Rules and the
  scattering problem for h $Ψ$DO's on the real line*, arXiv:2407.18893 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace InnerProductSpace LineDeriv ContDiff
open MeasureTheory Real FourierTransform Module Finset

namespace TauCeti

/-! ### Interpolated `τ`-amplitudes, `τ`-quantization, and Jordan–Weyl symmetrization -/

section TauAmplitude

variable {E V W : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The `τ`-interpolated amplitude `A_τ(a)(x, y, ξ) = a((1 - τ) x + τ y, ξ)`. -/
def tauAmplitude (τ : ℝ) (a : E × E → V →L[ℂ] W) : E × E × E → V →L[ℂ] W :=
  fun p ↦ a ((1 - τ) • p.1 + τ • p.2.1, p.2.2)

/-- Definitional expansion of `tauAmplitude`. -/
theorem tauAmplitude_def (τ : ℝ) (a : E × E → V →L[ℂ] W) :
    tauAmplitude τ a = fun p ↦ a ((1 - τ) • p.1 + τ • p.2.1, p.2.2) := (rfl)

/-- Pointwise evaluation of `tauAmplitude`. -/
@[simp, grind =] theorem tauAmplitude_apply (τ : ℝ) (a : E × E → V →L[ℂ] W) (x y ξ : E) :
    tauAmplitude τ a (x, y, ξ) = a ((1 - τ) • x + τ • y, ξ) := (rfl)

/-- At `τ = 0`, `tauAmplitude` depends only on the left spatial variable `p.1`. -/
@[simp, grind =] theorem tauAmplitude_zero (a : E × E → V →L[ℂ] W) :
    tauAmplitude 0 a = fun p ↦ a (p.1, p.2.2) := by funext ⟨x, y, ξ⟩; simp [tauAmplitude]

/-- At `τ = 1`, `tauAmplitude` depends only on the right spatial variable `p.2.1`. -/
@[simp, grind =] theorem tauAmplitude_one (a : E × E → V →L[ℂ] W) :
    tauAmplitude 1 a = fun p ↦ a (p.2.1, p.2.2) := by funext ⟨x, y, ξ⟩; simp [tauAmplitude]

/-- Additivity of `tauAmplitude` in the phase-space symbol. -/
@[simp, grind =] theorem tauAmplitude_add (τ : ℝ) (a b : E × E → V →L[ℂ] W) :
    tauAmplitude τ (a + b) = tauAmplitude τ a + tauAmplitude τ b := (rfl)

/-- Complex scalar homogeneity of `tauAmplitude` in the phase-space symbol. -/
@[simp, grind =] theorem tauAmplitude_smul (τ : ℝ) (c : ℂ) (a : E × E → V →L[ℂ] W) :
    tauAmplitude τ (c • a) = c • tauAmplitude τ a := (rfl)

/-- The `τ`-interpolated amplitude of the zero symbol vanishes. -/
@[simp, grind =] theorem tauAmplitude_zero_right (τ : ℝ) :
    tauAmplitude τ (0 : E × E → V →L[ℂ] W) = 0 := (rfl)

/-- Negation of the phase-space symbol commutes with `tauAmplitude`. -/
@[simp, grind =] theorem tauAmplitude_neg (τ : ℝ) (a : E × E → V →L[ℂ] W) :
    tauAmplitude τ (-a) = -tauAmplitude τ a := (rfl)

/-- Subtraction of phase-space symbols commutes with `tauAmplitude`. -/
@[simp, grind =] theorem tauAmplitude_sub (τ : ℝ) (a b : E × E → V →L[ℂ] W) :
    tauAmplitude τ (a - b) = tauAmplitude τ a - tauAmplitude τ b := (rfl)

end TauAmplitude

section TauQuantization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The `τ`-quantization `Op_τ(a) u (x) = Op_amp(A_τ(a)) u (x)` on a Schwartz input `u` at `x`. -/
def tauQuantizeValue (τ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) : W :=
  quantizeAmplitudeValue (tauAmplitude τ a) u x

/-- Definitional expansion of `tauQuantizeValue`. -/
theorem tauQuantizeValue_def (τ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue τ a u x = quantizeAmplitudeValue (tauAmplitude τ a) u x := (rfl)

/-- Fourier-integral formula for `Op_τ(a) u (x)`. -/
theorem tauQuantizeValue_eq_integral (τ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue τ a u x =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ := by
  rw [tauQuantizeValue_def, quantizeAmplitudeValue_def]; rfl

/-- The Weyl quantization `a^w(x, D) u (x) = Op_{1/2}(a) u (x)` on a Schwartz input `u` at `x`. -/
def weylQuantizeValue (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) : W :=
  tauQuantizeValue (1 / 2) a u x

/-- Definitional expansion of `weylQuantizeValue`. -/
theorem weylQuantizeValue_def (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    weylQuantizeValue a u x = tauQuantizeValue (1 / 2) a u x := (rfl)

/-- Midpoint Fourier-integral formula for Weyl quantization `a^w(x, D) u (x)`. -/
theorem weylQuantizeValue_eq_integral (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    weylQuantizeValue a u x =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((2 : ℝ)⁻¹ • (x + y), (2 * π) • ζ) (u y)) ζ := by
  rw [weylQuantizeValue_def, tauQuantizeValue_eq_integral]
  have hmid (y : E) : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (2 : ℝ)⁻¹ • (x + y) := by
    rw [smul_add]; norm_num
  simp_rw [hmid]

/-- Complex scalar homogeneity of `tauQuantizeValue` in the symbol. -/
@[simp, grind =] theorem tauQuantizeValue_smul_left (τ : ℝ) (c : ℂ) (a : E × E → V →L[ℂ] W)
    (u : 𝓢(E, V)) (x : E) : tauQuantizeValue τ (c • a) u x = c • tauQuantizeValue τ a u x := by
  rw [tauQuantizeValue_eq_integral, tauQuantizeValue_eq_integral]
  have h (ζ : E) : 𝓕 (fun y ↦ (c • a) ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ =
      c • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ := by
    simp only [Real.fourier_eq, Pi.smul_apply, smul_apply, Circle.smul_def, smul_comm (𝐞 _ : ℂ) c,
      integral_smul]
  simp only [h, smul_comm (𝐞 _) c, integral_smul]

/-- `tauQuantizeValue` of the zero symbol vanishes. -/
@[simp, grind =] theorem tauQuantizeValue_zero_left (τ : ℝ) (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue τ (0 : E × E → V →L[ℂ] W) u x = 0 := by
  simpa using tauQuantizeValue_smul_left τ 0 (0 : E × E → V →L[ℂ] W) u x

/-- Negation in the symbol commutes with `tauQuantizeValue`. -/
@[simp, grind =] theorem tauQuantizeValue_neg_left (τ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) : tauQuantizeValue τ (-a) u x = -tauQuantizeValue τ a u x := by
  simpa using tauQuantizeValue_smul_left τ (-1 : ℂ) a u x

/-- Complex scalar homogeneity of `tauQuantizeValue` in the Schwartz input. -/
@[simp, grind =] theorem tauQuantizeValue_smul_right (τ : ℝ) (a : E × E → V →L[ℂ] W) (c : ℂ)
    (u : 𝓢(E, V)) (x : E) : tauQuantizeValue τ a (c • u) x = c • tauQuantizeValue τ a u x := by
  rw [tauQuantizeValue_eq_integral, tauQuantizeValue_eq_integral]
  have h (ζ : E) : 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) ((c • u) y)) ζ =
      c • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ := by
    simp only [Real.fourier_eq, smul_apply, map_smul, Circle.smul_def, smul_comm (𝐞 _ : ℂ) c,
      integral_smul]
  simp only [h, smul_comm (𝐞 _) c, integral_smul]

/-- `tauQuantizeValue` vanishes on the zero Schwartz input. -/
@[simp, grind =] theorem tauQuantizeValue_zero_right (τ : ℝ) (a : E × E → V →L[ℂ] W) (x : E) :
    tauQuantizeValue τ a 0 x = 0 := by simpa using tauQuantizeValue_smul_right τ a 0 0 x

/-- Negation in the Schwartz input commutes with `tauQuantizeValue`. -/
@[simp, grind =] theorem tauQuantizeValue_neg_right (τ : ℝ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) : tauQuantizeValue τ a (-u) x = -tauQuantizeValue τ a u x := by
  simpa using tauQuantizeValue_smul_right τ a (-1 : ℂ) u x

/-- Additivity of `tauQuantizeValue` in the symbol under integrability of the frequency profiles. -/
theorem tauQuantizeValue_add_left {τ : ℝ} {a b : E × E → V →L[ℂ] W} {u : 𝓢(E, V)} {x : E}
    (ha : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ)
    (hb : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ b ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ)
    (h_pt : ∀ ζ, Integrable fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y))
    (h_pt' : ∀ ζ, Integrable fun y ↦ b ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) :
    tauQuantizeValue τ (a + b) u x = tauQuantizeValue τ a u x + tauQuantizeValue τ b u x := by
  rw [tauQuantizeValue_eq_integral, tauQuantizeValue_eq_integral, tauQuantizeValue_eq_integral,
    ← integral_add ha hb]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only
  have hadd : (fun y ↦ (a + b) ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) =
      (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) +
        fun y ↦ b ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y) := rfl
  rw [hadd, (h_pt ζ).fourier_add (h_pt' ζ), Pi.add_apply, smul_add]

/-- Subtraction in the symbol for `tauQuantizeValue` under integrability of the profiles. -/
theorem tauQuantizeValue_sub_left {τ : ℝ} {a b : E × E → V →L[ℂ] W} {u : 𝓢(E, V)} {x : E}
    (ha : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ)
    (hb : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ b ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ)
    (h_pt : ∀ ζ, Integrable fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y))
    (h_pt' : ∀ ζ, Integrable fun y ↦ b ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) :
    tauQuantizeValue τ (a - b) u x = tauQuantizeValue τ a u x - tauQuantizeValue τ b u x := by
  have hb_neg : Integrable fun ζ ↦
      𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ (-b) ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ :=
    hb.neg.congr (.of_forall fun ζ ↦ by
      simp only [Pi.neg_apply, neg_apply, Real.fourier_eq, smul_neg, integral_neg])
  rw [sub_eq_add_neg, tauQuantizeValue_add_left ha hb_neg h_pt (fun ζ ↦ (h_pt' ζ).neg),
    tauQuantizeValue_neg_left, ← sub_eq_add_neg]

/-- Additivity of `tauQuantizeValue` in the Schwartz input under integrability of the profiles. -/
theorem tauQuantizeValue_add_right {τ : ℝ} {a : E × E → V →L[ℂ] W} {u v : 𝓢(E, V)} {x : E}
    (hu : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ)
    (hv : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (v y)) ζ)
    (h_pt : ∀ ζ, Integrable fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y))
    (h_pt' : ∀ ζ, Integrable fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (v y)) :
    tauQuantizeValue τ a (u + v) x = tauQuantizeValue τ a u x + tauQuantizeValue τ a v x := by
  rw [tauQuantizeValue_eq_integral, tauQuantizeValue_eq_integral, tauQuantizeValue_eq_integral,
    ← integral_add hu hv]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only
  have hadd : (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) ((u + v) y)) =
      (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) +
        fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (v y) := by
    funext y; simp only [add_apply, map_add, Pi.add_apply]
  rw [hadd, (h_pt ζ).fourier_add (h_pt' ζ), Pi.add_apply, smul_add]

/-- Subtraction in the Schwartz input for `tauQuantizeValue` under integrability of the profiles. -/
theorem tauQuantizeValue_sub_right {τ : ℝ} {a : E × E → V →L[ℂ] W} {u v : 𝓢(E, V)} {x : E}
    (hu : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) ζ)
    (hv : Integrable fun ζ ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (v y)) ζ)
    (h_pt : ∀ ζ, Integrable fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y))
    (h_pt' : ∀ ζ, Integrable fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) (v y)) :
    tauQuantizeValue τ a (u - v) x = tauQuantizeValue τ a u x - tauQuantizeValue τ a v x := by
  have hv_neg : Integrable fun ζ ↦
      𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) ((-v) y)) ζ :=
    hv.neg.congr (.of_forall fun ζ ↦ by
      simp only [Pi.neg_apply, neg_apply, map_neg, Real.fourier_eq, smul_neg, integral_neg])
  have h_pt_neg (ζ : E) : Integrable fun y ↦ a ((1 - τ) • x + τ • y, (2 * π) • ζ) ((-v) y) :=
    (h_pt' ζ).neg.congr (.of_forall fun y ↦ by simp only [Pi.neg_apply, neg_apply, map_neg])
  rw [sub_eq_add_neg, tauQuantizeValue_add_right hu hv_neg h_pt h_pt_neg,
    tauQuantizeValue_neg_right, ← sub_eq_add_neg]

/-- Complex scalar homogeneity of `weylQuantizeValue` in the symbol. -/
@[simp, grind =] theorem weylQuantizeValue_smul_left (c : ℂ) (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) : weylQuantizeValue (c • a) u x = c • weylQuantizeValue a u x :=
  tauQuantizeValue_smul_left (1 / 2) c a u x

/-- `weylQuantizeValue` of the zero symbol vanishes. -/
@[simp, grind =] theorem weylQuantizeValue_zero_left (u : 𝓢(E, V)) (x : E) :
    weylQuantizeValue (0 : E × E → V →L[ℂ] W) u x = 0 := tauQuantizeValue_zero_left (1 / 2) u x

/-- Negation in the symbol commutes with `weylQuantizeValue`. -/
@[simp, grind =] theorem weylQuantizeValue_neg_left (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    weylQuantizeValue (-a) u x = -weylQuantizeValue a u x :=
  tauQuantizeValue_neg_left (1 / 2) a u x

/-- Complex scalar homogeneity of `weylQuantizeValue` in the Schwartz input. -/
@[simp, grind =] theorem weylQuantizeValue_smul_right (a : E × E → V →L[ℂ] W) (c : ℂ) (u : 𝓢(E, V))
    (x : E) : weylQuantizeValue a (c • u) x = c • weylQuantizeValue a u x :=
  tauQuantizeValue_smul_right (1 / 2) a c u x

/-- `weylQuantizeValue` vanishes on the zero Schwartz input. -/
@[simp, grind =] theorem weylQuantizeValue_zero_right (a : E × E → V →L[ℂ] W) (x : E) :
    weylQuantizeValue a 0 x = 0 := tauQuantizeValue_zero_right (1 / 2) a x

/-- Negation in the Schwartz input commutes with `weylQuantizeValue`. -/
@[simp, grind =] theorem weylQuantizeValue_neg_right (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) : weylQuantizeValue a (-u) x = -weylQuantizeValue a u x :=
  tauQuantizeValue_neg_right (1 / 2) a u x

/-- Oscillatory-integral representation of `Op_τ(a) u (x)` in angular frequency. -/
theorem tauQuantizeValue_eq_smul_oscillatoryIntegral (τ : ℝ) (a : E × E → V →L[ℂ] W)
    (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue τ a u x = ((2 * π) ^ finrank ℝ E)⁻¹ •
      oscillatoryIntegral fun p : E × E ↦
        Complex.exp (⟪x, p.2⟫ * Complex.I) • a ((1 - τ) • x + τ • p.1, p.2) (u p.1) :=
  quantizeAmplitudeValue_eq_smul_oscillatoryIntegral (tauAmplitude τ a) u x

/-- Oscillatory-integral representation of Weyl quantization `a^w(x, D) u (x)`. -/
theorem weylQuantizeValue_eq_smul_oscillatoryIntegral (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) :
    weylQuantizeValue a u x = ((2 * π) ^ finrank ℝ E)⁻¹ •
      oscillatoryIntegral fun p : E × E ↦
        Complex.exp (⟪x, p.2⟫ * Complex.I) • a ((2 : ℝ)⁻¹ • (x + p.1), p.2) (u p.1) := by
  rw [weylQuantizeValue_def, tauQuantizeValue_eq_smul_oscillatoryIntegral]; congr 2; funext ⟨y, ξ⟩
  have hmid : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (2 : ℝ)⁻¹ • (x + y) := by
    rw [smul_add]; norm_num
  rw [hmid]

/-- At `τ = 0`, `tauQuantizeValue` coincides with left Kohn–Nirenberg quantization. -/
@[simp, grind =] theorem tauQuantizeValue_zero [CompleteSpace V] [CompleteSpace W]
    (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue 0 a u x = quantizeSchwartzValue a u x := by
  rw [tauQuantizeValue_def, tauAmplitude_zero, quantizeAmplitudeValue_eq_quantizeSchwartzValue]

/-- At `τ = 1`, `tauQuantizeValue` coincides with right quantization. -/
theorem tauQuantizeValue_one (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue 1 a u x = ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ a (y, (2 * π) • ζ) (u y)) ζ := by
  simp [tauQuantizeValue_def, quantizeAmplitudeValue_def]

/-- Exact `τ`-invariance on frequency-only symbols `(z, ξ) ↦ m(ξ)`. -/
theorem tauQuantizeValue_comp_snd [CompleteSpace V] [CompleteSpace W] (τ : ℝ)
    (m : E → V →L[ℂ] W) (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue τ (fun p ↦ m p.2) u x = quantizeSchwartzValue (fun p ↦ m p.2) u x :=
  quantizeAmplitudeValue_eq_quantizeSchwartzValue (fun p : E × E ↦ m p.2) u x

/-- Exact `τ`-invariance on constant operators: `Op_τ((z, ξ) ↦ B) u (x) = B (u x)`. -/
theorem tauQuantizeValue_const [CompleteSpace V] [CompleteSpace W] (τ : ℝ) (B : V →L[ℂ] W)
    (u : 𝓢(E, V)) (x : E) : tauQuantizeValue τ (fun _ ↦ B) u x = B (u x) := by
  rw [tauQuantizeValue_comp_snd τ (fun _ ↦ B), quantizeSchwartzValue_comp_fst (fun _ ↦ B)]

/-- Exact Weyl quantization of a constant operator `B`. -/
theorem weylQuantizeValue_const [CompleteSpace V] [CompleteSpace W] (B : V →L[ℂ] W)
    (u : 𝓢(E, V)) (x : E) : weylQuantizeValue (fun _ ↦ B) u x = B (u x) :=
  tauQuantizeValue_const (1 / 2) B u x

/-- Exact Weyl quantization of the identity operator `I_V`. -/
@[simp, grind =] theorem weylQuantizeValue_id [CompleteSpace V] (u : 𝓢(E, V)) (x : E) :
    weylQuantizeValue (fun _ ↦ ContinuousLinearMap.id ℂ V) u x = u x :=
  weylQuantizeValue_const (ContinuousLinearMap.id ℂ V) u x

/-- Exact `τ`-invariance on pure momentum symbols `(z, ξ) ↦ ⟪ξ, v⟫ I_V`. -/
theorem tauQuantizeValue_inner_eq_lineDerivOp [CompleteSpace V] (τ : ℝ) (v : E) (u : 𝓢(E, V))
    (x : E) : tauQuantizeValue τ (fun p ↦ (⟪p.2, v⟫ : ℂ) • ContinuousLinearMap.id ℂ V) u x =
      -Complex.I • ∂_{v} u x := by
  rw [tauQuantizeValue_comp_snd τ (fun ξ : E ↦ (⟪ξ, v⟫ : ℂ) • ContinuousLinearMap.id ℂ V),
    quantizeSchwartzValue_inner_eq_lineDerivOp]

private lemma integral_fourierChar_fourier_bilin_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace W] (B : V →L[ℂ] F →L[ℂ] W) {g : E → F}
    (hg : g.HasTemperateGrowth) (u : 𝓢(E, V)) (x : E) :
    ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ B (u y) (g y)) ζ = B (u x) (g x) := by
  set G : 𝓢(E, W) := SchwartzMap.bilinLeftCLM B hg u
  have hG : ⇑G = fun y ↦ B (u y) (g y) := SchwartzMap.bilinLeftCLM_apply B hg u
  rw [show (fun y ↦ B (u y) (g y)) = ⇑G from hG.symm, ← SchwartzMap.fourier_coe,
    ← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  exact congrFun hG x

/-- Exact `τ`-invariance on smooth spatial multipliers `M : E → (V →L[ℂ] W)` of temperate growth. -/
theorem tauQuantizeValue_comp_fst [CompleteSpace W] (τ : ℝ) {M : E → V →L[ℂ] W}
    (hM : M.HasTemperateGrowth) (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue τ (fun p ↦ M p.1) u x = M x (u x) := by
  have hg : (fun y : E ↦ M ((1 - τ) • x + τ • y)).HasTemperateGrowth :=
    hM.comp (by fun_prop : (fun y : E ↦ (1 - τ) • x + τ • y).HasTemperateGrowth)
  simpa only [tauQuantizeValue_def, quantizeAmplitudeValue_def, tauAmplitude_apply,
    ContinuousLinearMap.apply_apply, ← add_smul, sub_add_cancel, one_smul] using
      integral_fourierChar_fourier_bilin_apply (ContinuousLinearMap.apply ℂ W) hg u x

/-- Exact Weyl quantization of a smooth spatial multiplier `M` of temperate growth. -/
theorem weylQuantizeValue_comp_fst [CompleteSpace W] {M : E → V →L[ℂ] W}
    (hM : M.HasTemperateGrowth) (u : 𝓢(E, V)) (x : E) :
    weylQuantizeValue (fun p ↦ M p.1) u x = M x (u x) := tauQuantizeValue_comp_fst (1 / 2) hM u x

/-- Jordan–Weyl ordering decomposition for `a_{w, v}(z, ξ) = ⟪z, w⟫ ⟪ξ, v⟫ I_V`. -/
theorem tauQuantizeValue_inner_mul_inner_eq_add [CompleteSpace V] (τ : ℝ) (v w : E)
    (u : 𝓢(E, V)) (x : E) :
    tauQuantizeValue τ
        (fun p : E × E ↦ ((⟪p.1, w⟫ : ℂ) * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ V) u x =
      ((1 - τ : ℂ) * (⟪x, w⟫ : ℂ)) • (-Complex.I • ∂_{v} u x) +
        (τ : ℂ) • (-Complex.I • ∂_{v} (SchwartzMap.smulLeftCLM V (innerSL ℝ w) u) x) := by
  set u_w : 𝓢(E, V) := SchwartzMap.smulLeftCLM V (innerSL ℝ w) u
  have hu_w (y : E) : u_w y = (⟪y, w⟫ : ℂ) • u y := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (innerSL ℝ w).hasTemperateGrowth,
      innerSL_apply_apply ℝ, real_inner_comm, ← Complex.coe_smul]
  set W_x : 𝓢(E, V) := ((1 - τ : ℂ) * (⟪x, w⟫ : ℂ)) • (-Complex.I • ∂_{v} u) +
    (τ : ℂ) • (-Complex.I • ∂_{v} u_w)
  have hzeta (ζ : E) : 𝓕 (fun y ↦ (((⟪(1 - τ) • x + τ • y, w⟫ : ℝ) : ℂ) *
        ((⟪(2 * π) • ζ, v⟫ : ℝ) : ℂ)) • u y) ζ = 𝓕 W_x ζ := by
    set a₁ : ℂ := (1 - τ : ℂ) * (⟪x, w⟫ : ℂ); set b₀ : ℂ := (⟪(2 * π) • ζ, v⟫ : ℂ)
    have hfun : (fun y ↦ (((⟪(1 - τ) • x + τ • y, w⟫ : ℝ) : ℂ) * b₀) • u y) =
        ⇑((a₁ * b₀) • u + ((τ : ℂ) * b₀) • u_w) := by
      funext y; simp only [add_apply, smul_apply, hu_w, smul_smul, ← add_smul,
        inner_add_left, real_inner_smul_left, a₁]
      congr 1; push_cast; ring
    have hmom (f : 𝓢(E, V)) : b₀ • 𝓕 f ζ = -Complex.I • 𝓕 (∂_{v} f) ζ := by
      dsimp only [b₀]; rw [SchwartzMap.fourier_lineDerivOp_apply, smul_smul, real_inner_smul_left]
      congr 1; push_cast; linear_combination (2 * π * ⟪ζ, v⟫ : ℂ) * Complex.I_sq
    rw [hfun, ← SchwartzMap.fourier_coe, FourierTransform.fourier_add,
      FourierTransform.fourier_smul, FourierTransform.fourier_smul, add_apply, smul_apply,
      smul_apply, mul_smul a₁ b₀, mul_smul (τ : ℂ) b₀, hmom u, hmom u_w]
    simp only [W_x, a₁, FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
      smul_apply]
  simp only [tauQuantizeValue_eq_integral, smul_apply, ContinuousLinearMap.id_apply, hzeta]
  rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]; rfl

/-- Explicit `τ`-quantization of `a_{w, v}(z, ξ) = ⟪z, w⟫ ⟪ξ, v⟫ I_V`. -/
theorem tauQuantizeValue_inner_mul_inner [CompleteSpace V] (τ : ℝ) (v w : E) (u : 𝓢(E, V))
    (x : E) :
    tauQuantizeValue τ
        (fun p : E × E ↦ ((⟪p.1, w⟫ : ℂ) * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ V) u x =
      -Complex.I • ((⟪x, w⟫ : ℂ) • ∂_{v} u x) - (Complex.I * τ * ⟪v, w⟫) • u x := by
  rw [tauQuantizeValue_inner_mul_inner_eq_add]
  have hderiv : ∂_{v} (SchwartzMap.smulLeftCLM V (innerSL ℝ w) u) x =
      (⟪x, w⟫ : ℂ) • ∂_{v} u x + (⟪v, w⟫ : ℂ) • u x := by
    rw [SchwartzMap.lineDerivOp_smulLeftCLM_clm u (innerSL ℝ w) v, add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (innerSL ℝ w).hasTemperateGrowth, innerSL_apply_apply ℝ,
      innerSL_apply_apply ℝ, real_inner_comm w x, real_inner_comm w v, ← Complex.coe_smul,
      ← Complex.coe_smul]
  rw [hderiv]; simp only [smul_add, smul_smul]; module

/-- Jordan–Weyl symmetrization at `τ = 1 / 2` for `a_{w, v}(z, ξ) = ⟪z, w⟫ ⟪ξ, v⟫ I_V`. -/
theorem weylQuantizeValue_inner_mul_inner [CompleteSpace V] (v w : E) (u : 𝓢(E, V)) (x : E) :
    weylQuantizeValue
        (fun p : E × E ↦ ((⟪p.1, w⟫ : ℂ) * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ V) u x =
      -Complex.I • ((⟪x, w⟫ : ℂ) • ∂_{v} u x) - (Complex.I / 2 * ⟪v, w⟫) • u x := by
  rw [weylQuantizeValue_def, tauQuantizeValue_inner_mul_inner]; congr 2; push_cast; ring

/-- Distinct parameters `τ₁ ≠ τ₂` yield distinct operators on coupled linear symbols. -/
theorem exists_tauQuantizeValue_inner_mul_inner_ne [CompleteSpace V] [Nontrivial E] [Nontrivial V]
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≠ τ₂) :
    ∃ v w : E, ∃ u : 𝓢(E, V),
      tauQuantizeValue τ₁
        (fun p : E × E ↦ ((⟪p.1, w⟫ : ℂ) * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ V) u ≠
      tauQuantizeValue τ₂
        (fun p : E × E ↦ ((⟪p.1, w⟫ : ℂ) * (⟪p.2, v⟫ : ℂ)) • ContinuousLinearMap.id ℂ V) u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let f : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let F : 𝓢(E, ℝ) := f.hasCompactSupport.toSchwartzMap f.contDiff
  let u : 𝓢(E, V) := F.postcompCLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀)
  refine ⟨v, v, u, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  rw [tauQuantizeValue_inner_mul_inner, tauQuantizeValue_inner_mul_inner] at h0
  have hu0 : u 0 = v₀ := by
    change (1 : ℝ →L[ℝ] ℝ) (F 0) • v₀ = v₀
    rw [one_apply_eq_self, HasCompactSupport.toSchwartzMap_toFun,
      f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_smul]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_smul, smul_zero, zero_sub, hu0] at h0
  have hsub : ((Complex.I * τ₁ * ⟪v, v⟫ - Complex.I * τ₂ * ⟪v, v⟫ : ℂ)) • v₀ = 0 := by
    rw [sub_smul, sub_eq_zero]; exact neg_inj.mp h0
  rcases smul_eq_zero.mp hsub with hc | hc
  · exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hτ)))
      (Complex.ofReal_ne_zero.mpr (inner_self_ne_zero.mpr hv)) (by linear_combination hc)
  · exact hv₀ hc

end TauQuantization

namespace Symbol

/-! ### Reduction of `τ`-quantization and Weyl quantization to uniform left symbols -/

variable {n : ℕ} {m : ℝ}

section TauSmooth

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

private theorem coordinateDeriv_comp_smul_eq (c : ℝ) (γ : List (Fin n))
    {g : CoordinateSpace n → V →L[ℂ] W} (hg : ContDiff ℝ ∞ g) (y : CoordinateSpace n) :
    coordinateDeriv γ (fun z ↦ g (c • z)) y = c ^ γ.length • coordinateDeriv γ g (c • y) := by
  induction γ generalizing y with
  | nil => simp
  | cons j γ ih =>
    have hd0 := (((hg.coordinateDeriv γ).differentiable (by simp) (c • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul c)).const_smul (c ^ γ.length)
    have hd : HasFDerivAt (fun z ↦ c ^ γ.length • coordinateDeriv γ g (c • z)) _ y := hd0
    rw [coordinateDeriv_cons, funext (ih (y := ·)), hd.fderiv, List.length_cons, pow_succ',
      mul_smul]
    simp [coordinateDeriv_cons, smul_comm c (c ^ γ.length)]

private def scaleSpatial (c : ℝ) (a : Symbol n V W m) : Symbol n V W m where
  coefficient p := a.coefficient (c • p.1, p.2)
  contDiff_coefficient := a.contDiff_coefficient.comp (by fun_prop)
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := a.exists_bound ((c • ·) '' K) (hK.image (by fun_prop)) α β
    refine ⟨|c| ^ α.length * C, by positivity, fun x hx ξ ↦ ?_⟩
    have hg : ContDiff ℝ ∞ fun z ↦ coordinateDeriv β (fun η ↦ a.coefficient (z, η)) ξ :=
      (a.contDiff_coefficient.coordinateDeriv_snd β).comp (contDiff_id.prodMk contDiff_const)
    rw [mixedDeriv_def, coordinateDeriv_comp_smul_eq c α hg x, ← mixedDeriv_def, norm_smul,
      Real.norm_eq_abs, abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC (c • x) ⟨x, hx, rfl⟩ ξ) (by positivity)

private theorem isUniform_scaleSpatial (c : ℝ) {a : Symbol n V W m} (ha : a.IsUniform) :
    (scaleSpatial c a).IsUniform := by
  rw [isUniform_iff] at ha ⊢; intro α β; obtain ⟨C, hC0, hC⟩ := ha α β
  refine ⟨|c| ^ α.length * C, by positivity, fun x ξ ↦ ?_⟩
  have hg : ContDiff ℝ ∞ fun z ↦ coordinateDeriv β (fun η ↦ a.coefficient (z, η)) ξ :=
    (a.contDiff_coefficient.coordinateDeriv_snd β).comp (contDiff_id.prodMk contDiff_const)
  rw [mixedDeriv_def, scaleSpatial, coordinateDeriv_comp_smul_eq c α hg x, ← mixedDeriv_def,
    norm_smul, Real.norm_eq_abs, abs_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC (c • x) ξ) (by positivity)

private theorem hasCompactSpatialSupport_scaleSpatial {c : ℝ} (hc : c ≠ 0) {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) : (scaleSpatial c a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hsupp⟩ := hasCompactSpatialSupport_iff.mp ha
  refine hasCompactSpatialSupport_iff.mpr ⟨(c⁻¹ • ·) '' K, hK.image (by fun_prop), fun x hx ξ ↦
    hsupp (c • x) (fun hmem ↦ hx ⟨c • x, hmem, inv_smul_smul₀ hc x⟩) ξ⟩

private def tauCoeff (τ : ℝ) (c : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ∫ θ, (𝐞 ⟪θ, p.1⟫ : ℂ) • 𝓕 (fun z ↦ c (z, p.2 + (2 * π * τ) • θ)) θ

private theorem tauCoeff_eq_scaleSpatial_ofRight {τ : ℝ} (hτ : τ ≠ 0) {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) :
    tauCoeff τ a.coefficient =
      (scaleSpatial τ⁻¹ ((scaleSpatial τ a).ofRight
        (hasCompactSpatialSupport_scaleSpatial hτ ha))).coefficient := by
  funext ⟨x, ξ⟩; simp only [tauCoeff, scaleSpatial, coefficient_ofRight]
  have hfourier (θ : CoordinateSpace n) :
      𝓕 (fun z ↦ a.coefficient (τ • z, ξ + (2 * π) • θ)) θ =
        |τ ^ n|⁻¹ • 𝓕 (fun z ↦ a.coefficient (z, ξ + (2 * π) • θ)) (τ⁻¹ • θ) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using
      TauCeti.fourier_comp_smul (fun z ↦ a.coefficient (z, ξ + (2 * π) • θ)) τ θ
  simp_rw [hfourier]
  have hpull : ∫ θ, (𝐞 ⟪τ⁻¹ • θ, x⟫ : ℂ) •
        𝓕 (fun z ↦ a.coefficient (z, ξ + (2 * π * τ) • (τ⁻¹ • θ))) (τ⁻¹ • θ) =
      |(τ⁻¹) ^ n|⁻¹ •
        ∫ φ, (𝐞 ⟪φ, x⟫ : ℂ) • 𝓕 (fun z ↦ a.coefficient (z, ξ + (2 * π * τ) • φ)) φ := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin, abs_inv] using
      Measure.integral_comp_smul (E := CoordinateSpace n) (μ := volume)
        (fun φ ↦ (𝐞 ⟪φ, x⟫ : ℂ) • 𝓕 (fun z ↦ a.coefficient (z, ξ + (2 * π * τ) • φ)) φ) τ⁻¹
  have hinner (θ : CoordinateSpace n) : ⟪θ, τ⁻¹ • x⟫ = ⟪τ⁻¹ • θ, x⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hfreq (θ : CoordinateSpace n) : (2 * π * τ) • (τ⁻¹ • θ) = (2 * π) • θ := by
    rw [← mul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one]
  simp_rw [hinner, ← hfreq, smul_comm (_ : ℂ) |τ ^ n|⁻¹]
  rw [integral_smul, hpull, smul_smul, inv_pow, abs_inv, inv_inv,
    inv_mul_cancel₀ (abs_ne_zero.2 (pow_ne_zero n hτ)), one_smul]

private def ofTauZero (a : Symbol n V W m) : Symbol n V W m := by
  classical exact if CompleteSpace (V →L[ℂ] W) then a else 0

private theorem tauCoeff_zero_eq (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    tauCoeff 0 a.coefficient = (ofTauZero a).coefficient := by
  classical
  unfold ofTauZero; split_ifs with hC
  · funext ⟨x, ξ⟩
    set φ : 𝓢(CoordinateSpace n, V →L[ℂ] W) := ha.sliceSchwartz ξ
    have hinv := φ.continuous.fourierInv_fourier_eq φ.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable)
    rw [ha.coe_sliceSchwartz] at hinv
    simpa only [tauCoeff, mul_zero, zero_smul, add_zero, Real.fourierInv_eq, Circle.smul_def]
      using congrFun hinv x
  · funext ⟨x, ξ⟩; exact integral_of_not_completeSpace hC

private def ofTauModel (a : Symbol n V W m) (τ : ℝ) (ha : a.HasCompactSpatialSupport) :
    Symbol n V W m :=
  if hτ : τ = 0 then ofTauZero a
  else scaleSpatial τ⁻¹ ((scaleSpatial τ a).ofRight (hasCompactSpatialSupport_scaleSpatial hτ ha))

private theorem tauCoeff_eq_ofTauModel (a : Symbol n V W m) (τ : ℝ)
    (ha : a.HasCompactSpatialSupport) :
    tauCoeff τ a.coefficient = (ofTauModel a τ ha).coefficient := by
  by_cases hτ : τ = 0
  · subst hτ; simp only [ofTauModel, dite_true]; exact tauCoeff_zero_eq a ha
  · simp only [ofTauModel, hτ, dite_false]; exact tauCoeff_eq_scaleSpatial_ofRight hτ ha

/-- The Kohn–Nirenberg left symbol `b_τ(a)(x, ξ) = ∫ exp(2πi ⟪θ, x⟫) â(θ, ξ + 2πτθ) dθ` of `Op_τ(a)`
for a symbol `a ∈ S^m` with compact spatial support. -/
def ofTau (a : Symbol n V W m) (τ : ℝ) (ha : a.HasCompactSpatialSupport) : Symbol n V W m where
  coefficient := tauCoeff τ a.coefficient
  contDiff_coefficient := by
    rw [tauCoeff_eq_ofTauModel a τ ha]; exact (ofTauModel a τ ha).contDiff_coefficient
  exists_bound K hK α β := by
    simp_rw [tauCoeff_eq_ofTauModel a τ ha]; exact (ofTauModel a τ ha).exists_bound K hK α β

/-- Definitional expansion of `(a.ofTau τ ha).coefficient`. -/
theorem ofTau_def (a : Symbol n V W m) (τ : ℝ) (ha : a.HasCompactSpatialSupport) :
    (a.ofTau τ ha).coefficient = fun p ↦
      ∫ θ, (𝐞 ⟪θ, p.1⟫ : ℂ) • 𝓕 (fun z ↦ a.coefficient (z, p.2 + (2 * π * τ) • θ)) θ := (rfl)

/-- Defining Fourier-slice integral formula for `(a.ofTau τ ha).coefficient (x, ξ)`. -/
@[grind =] theorem coefficient_ofTau (a : Symbol n V W m) (τ : ℝ)
    (ha : a.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    (a.ofTau τ ha).coefficient (x, ξ) =
      ∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun z ↦ a.coefficient (z, ξ + (2 * π * τ) • θ)) θ := (rfl)

/-- The Kohn–Nirenberg left symbol `b_{1/2}(a)` of the Weyl quantization `a^w(x, D)`. -/
def ofWeyl (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) : Symbol n V W m :=
  a.ofTau (1 / 2) ha

/-- Definitional expansion of `ofWeyl`. -/
theorem ofWeyl_def (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    a.ofWeyl ha = a.ofTau (1 / 2) ha := (rfl)

/-- Defining Fourier-slice integral formula for `(a.ofWeyl ha).coefficient (x, ξ)`. -/
@[grind =] theorem coefficient_ofWeyl (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (x ξ : CoordinateSpace n) : (a.ofWeyl ha).coefficient (x, ξ) =
      ∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun z ↦ a.coefficient (z, ξ + π • θ)) θ := by
  rw [ofWeyl_def, coefficient_ofTau]; ring_nf

/-- `a.ofTau τ ha` satisfies symbol estimates of order `m` uniformly in `x`. -/
@[simp] theorem isUniform_ofTau (a : Symbol n V W m) (τ : ℝ) (ha : a.HasCompactSpatialSupport) :
    (a.ofTau τ ha).IsUniform := by
  rw [show a.ofTau τ ha = ofTauModel a τ ha from Symbol.ext (tauCoeff_eq_ofTauModel a τ ha)]
  unfold ofTauModel ofTauZero; split_ifs
  · exact ha.isUniform
  · exact isUniform_zero
  · exact isUniform_scaleSpatial τ⁻¹ (isUniform_ofRight _)

/-- `a.ofWeyl ha` satisfies symbol estimates of order `m` uniformly in `x`. -/
@[simp] theorem isUniform_ofWeyl (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    (a.ofWeyl ha).IsUniform := a.isUniform_ofTau (1 / 2) ha

/-- Spatial differentiation commutes with `ofTau`. -/
@[simp] theorem spatialDeriv_ofTau (a : Symbol n V W m) (τ : ℝ) (ha : a.HasCompactSpatialSupport)
    (j : Fin n) :
    spatialDeriv j (a.ofTau τ ha) = (spatialDeriv j a).ofTau τ (ha.spatialDeriv j) := by
  have h1 : a.ofTau τ ha = ofTauModel a τ ha := Symbol.ext (tauCoeff_eq_ofTauModel a τ ha)
  have h2 : (spatialDeriv j a).ofTau τ (ha.spatialDeriv j) =
      ofTauModel (spatialDeriv j a) τ (ha.spatialDeriv j) :=
    Symbol.ext (tauCoeff_eq_ofTauModel _ τ _)
  rw [h1, h2]; unfold ofTauModel ofTauZero; split_ifs with hτ hC
  · rfl
  · simp
  · have hsd_sc (c : ℝ) (b : Symbol n V W m) :
        spatialDeriv j (scaleSpatial c b) = (c : ℂ) • scaleSpatial c (spatialDeriv j b) := by
      ext1; funext ⟨x, ξ⟩
      have hg : ContDiff ℝ ∞ fun z ↦ b.coefficient (z, ξ) :=
        b.contDiff_coefficient.comp (contDiff_id.prodMk contDiff_const)
      rw [coefficient_spatialDeriv, coefficient_smul, Pi.smul_apply]
      simpa only [scaleSpatial, coefficient_spatialDeriv, List.length_singleton, pow_one,
        Complex.coe_smul] using coordinateDeriv_comp_smul_eq c [j] hg x
    rw [hsd_sc]
    have hright : (spatialDeriv j (scaleSpatial τ a)).ofRight
        ((hasCompactSpatialSupport_scaleSpatial hτ ha).spatialDeriv j) =
        (τ : ℂ) • (scaleSpatial τ (spatialDeriv j a)).ofRight
          (hasCompactSpatialSupport_scaleSpatial hτ (ha.spatialDeriv j)) := by
      ext1; funext ⟨x, ξ⟩
      simp only [coefficient_ofRight, congrArg Symbol.coefficient (hsd_sc τ a), coefficient_smul,
        Pi.smul_apply, Real.fourier_eq, Circle.smul_def, smul_comm (_ : ℂ) (τ : ℂ), integral_smul]
    rw [spatialDeriv_ofRight, hright]; ext1; funext ⟨x, ξ⟩
    simp only [scaleSpatial, coefficient_smul, Pi.smul_apply, smul_smul]
    rw [show ((τ⁻¹ : ℝ) : ℂ) * (τ : ℂ) = 1 by
      push_cast; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hτ), one_smul]

/-- Frequency differentiation commutes with `ofTau`. -/
@[simp] theorem frequencyDeriv_ofTau (a : Symbol n V W m) (τ : ℝ) (ha : a.HasCompactSpatialSupport)
    (j : Fin n) :
    frequencyDeriv j (a.ofTau τ ha) = (frequencyDeriv j a).ofTau τ (ha.frequencyDeriv j) := by
  have h1 : a.ofTau τ ha = ofTauModel a τ ha := Symbol.ext (tauCoeff_eq_ofTauModel a τ ha)
  have h2 : (frequencyDeriv j a).ofTau τ (ha.frequencyDeriv j) =
      ofTauModel (frequencyDeriv j a) τ (ha.frequencyDeriv j) :=
    Symbol.ext (tauCoeff_eq_ofTauModel _ τ _)
  rw [h1, h2]; unfold ofTauModel ofTauZero; split_ifs with hτ hC
  · rfl
  · simp
  · have hfd_sc (c : ℝ) {μ : ℝ} (b : Symbol n V W μ) :
        frequencyDeriv j (scaleSpatial c b) = scaleSpatial c (frequencyDeriv j b) := by
      ext1; funext ⟨x, ξ⟩; simp [scaleSpatial, coefficient_frequencyDeriv]
    rw [hfd_sc, frequencyDeriv_ofRight]; ext1; funext ⟨x, ξ⟩
    have hright : ((frequencyDeriv j (scaleSpatial τ a)).ofRight
        ((hasCompactSpatialSupport_scaleSpatial hτ ha).frequencyDeriv j)).coefficient =
        ((scaleSpatial τ (frequencyDeriv j a)).ofRight
          (hasCompactSpatialSupport_scaleSpatial hτ (ha.frequencyDeriv j))).coefficient := by
      funext ⟨y, η⟩; simp only [coefficient_ofRight, congrArg Symbol.coefficient (hfd_sc τ a)]
    exact congrFun hright (τ⁻¹ • x, ξ)

/-- At `τ = 0`, `a.ofTau 0 ha` recovers `a` by Fourier inversion on spatial slices. -/
@[simp] theorem ofTau_zero [CompleteSpace W] (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) : a.ofTau 0 ha = a := by
  ext1; funext ⟨x, ξ⟩
  simpa only [coefficient_ofTau, mul_zero, zero_smul, add_zero, Real.fourierInv_eq,
    Circle.smul_def] using congrFun (ha.fourierInv_fourier_slice ξ) x

/-- At `τ = 1`, `a.ofTau 1 ha` coincides with `a.ofRight ha`. -/
@[simp] theorem ofTau_one (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    a.ofTau 1 ha = a.ofRight ha := by
  ext1; funext ⟨x, ξ⟩; simp only [coefficient_ofTau, coefficient_ofRight, mul_one]

/-- **Operator reduction of `τ`-quantization to a left symbol.** For any `a ∈ S^m` with compact
spatial support between complex Banach spaces `V, W`, `Op(a.ofTau τ ha) u = Op_τ(a) u`. -/
theorem quantizeSchwartzValue_ofTau [CompleteSpace V] [CompleteSpace W]
    (a : Symbol n V W m) (τ : ℝ) (ha : a.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.ofTau τ ha).coefficient u x =
      tauQuantizeValue τ a.coefficient u x := by
  rw [tauQuantizeValue_eq_integral]
  by_cases hτ : τ = 0
  · subst hτ; rw [a.ofTau_zero ha, ← quantizeAmplitudeValue_eq_quantizeSchwartzValue,
      quantizeAmplitudeValue_def]
    simp
  · have hmodel : (a.ofTau τ ha).coefficient =
        (scaleSpatial τ⁻¹ ((scaleSpatial τ a).ofRight
          (hasCompactSpatialSupport_scaleSpatial hτ ha))).coefficient :=
      tauCoeff_eq_scaleSpatial_ofRight hτ ha
    set c : CoordinateSpace n := x - τ⁻¹ • x
    let w : 𝓢(CoordinateSpace n, V) :=
      SchwartzMap.compCLMOfAntilipschitz ℂ (by fun_prop : (· + c).HasTemperateGrowth)
        (IsometryEquiv.vaddConst c).isometry.antilipschitzWith u
    have hw_coe (z : CoordinateSpace n) : w z = u (z + c) := by
      change (SchwartzMap.compCLMOfAntilipschitz ℂ _ _ u) z = _
      simp [SchwartzMap.compCLMOfAntilipschitz]
    have hfw (ζ : CoordinateSpace n) : 𝓕 w ζ = (𝐞 ⟪c, ζ⟫ : ℂ) • 𝓕 u ζ := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
      simp_rw [hw_coe, Circle.smul_def, ← integral_add_right_eq_self
        (fun y ↦ (𝐞 (-⟪y, ζ⟫) : ℂ) • u y) c, ← integral_smul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
      rw [← mul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]; ring_nf
    calc quantizeSchwartzValue (a.ofTau τ ha).coefficient u x
        = quantizeSchwartzValue ((scaleSpatial τ a).ofRight
            (hasCompactSpatialSupport_scaleSpatial hτ ha)).coefficient w (τ⁻¹ • x) := by
          rw [hmodel, quantizeSchwartzValue_def, quantizeSchwartzValue_def]
          refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only [scaleSpatial]
          rw [hfw, map_smul, Circle.smul_def, Circle.smul_def, ← mul_smul, ← Circle.coe_mul,
            ← AddChar.map_add_eq_mul]
          congr 3; rw [real_inner_comm ζ c, ← inner_add_right, add_sub_cancel]
      _ = _ := by
          rw [quantizeSchwartzValue_ofRight]; refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
          dsimp only [scaleSpatial]; rw [Real.fourier_eq, Real.fourier_eq]
          simp_rw [hw_coe, Circle.smul_def, ← integral_add_right_eq_self
            (fun y ↦ (𝐞 (-⟪y, ζ⟫) : ℂ) • a.coefficient ((1 - τ) • x + τ • y, (2 * π) • ζ) (u y)) c,
            ← integral_smul]
          refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
          have hz : (1 - τ) • x + τ • (z + c) = τ • z := by
            dsimp only [c]; rw [smul_add, smul_sub, smul_inv_smul₀ hτ]; module
          have hp : ⟪ζ, x⟫ + -⟪z + c, ζ⟫ = ⟪ζ, τ⁻¹ • x⟫ + -⟪z, ζ⟫ := by
            dsimp only [c]
            rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
              real_inner_comm x ζ]
            ring
          rw [hz, ← mul_smul, ← mul_smul, ← Circle.coe_mul, ← Circle.coe_mul,
            ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hp]

/-- **Operator reduction of Weyl quantization to a left symbol.** -/
theorem quantizeSchwartzValue_ofWeyl [CompleteSpace V] [CompleteSpace W]
    (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.ofWeyl ha).coefficient u x = weylQuantizeValue a.coefficient u x :=
  a.quantizeSchwartzValue_ofTau (1 / 2) ha u x

end TauSmooth

end Symbol

end TauCeti

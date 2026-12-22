/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WeightedWienerAlgebra
public import PaperLib.Analysis.Fourier.WienerAlgebra
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import PaperLib.Analysis.Fourier.WienerLogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Wiener Algebra, Gelfand Spectrum, Wiener's $1/f$ Theorem, and Winding-Logarithm Factorization

This module specializes `DiscreteConvolution.WeightedAddLpOneAlgebra` to the unweighted discrete
convolution algebra $\mathcal{W} = \ell^1(\mathbb{Z}, \mathbb{C})$
(`DiscreteConvolution.WienerAlgebra`) with unit weight `WeightedAddLpOneAlgebra.expAbsWeight 1`,
bridges it isometrically via `DiscreteConvolution.wienerAlgEquivAddLpOne` to the canonical carrier
`DiscreteConvolution.AddLpOneAlgebra ℤ`, and transports the Gelfand spectral theory, Wiener's $1/f$
theorem, real-coefficient inversion, and Bohr--Wiener--L\'evy exponential-logarithm factorization
from `DiscreteConvolution.AddLpOneAlgebra ℤ` under standard Lean axioms.

## Main declarations

* `DiscreteConvolution.WienerAlgebra`, `DiscreteConvolution.wienerAlgEquivAddLpOne`: unweighted
  Wiener convolution Banach algebra `WeightedAddLpOneAlgebra ℤ (expAbsWeight 1)` and its
  isometric $\mathbb{C}$-algebra isomorphism onto `DiscreteConvolution.AddLpOneAlgebra ℤ`.
* `DiscreteConvolution.fourierEvalAlgHom`: Fourier series evaluation `WienerAlgebra →ₐ[ℂ] ℂ` at
  angle `θ : ℝ`, factored as `AddLpOneAlgebra.angleCharAlgHom θ ∘ wienerAlgEquivAddLpOne`.
* `DiscreteConvolution.spectrum_eq_range_fourierEval`,
  `DiscreteConvolution.isUnit_iff_fourierEval_ne_zero`,
  `DiscreteConvolution.coeff_im_eq_zero_of_mul_eq_one`,
  `DiscreteConvolution.coeff_unit_inv_im_eq_zero`: Gelfand spectrum, Wiener's $1/f$ theorem, and
  preservation of real Fourier coefficients under inversion.
* `DiscreteConvolution.exists_int_mul_exp_eq_of_fourierEval_ne_zero`,
  `DiscreteConvolution.exists_winding_and_real_log_of_fourierEval_ne_zero`: integer winding-number
  and $\ell^1$ real logarithm decomposition of nonvanishing elements of `WienerAlgebra`.
* `DiscreteConvolution.witness_wiener_isUnit_one_third_two_thirds`,
  `DiscreteConvolution.witness_wiener_not_isUnit_half_half`: positive and negative unit witnesses.

## References

* Alexey Khartov, *Denseness in total variation and the class of rational-infinitely divisible
  distributions*, arXiv:2510.24219 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal ENNReal ComplexConjugate

namespace DiscreteConvolution

open WeightedAddLpOneAlgebra

/-! ### Unweighted Wiener algebra on `ℤ` and canonical `AddLpOneAlgebra ℤ` bridge -/

section WienerCarrier

/-- Canonical `IsSubmultiplicativeWeight` instance for the constant unit weight
`expAbsWeight 1` on `ℤ`. -/
instance instIsSubmultiplicativeWeightExpAbsWeightOne :
    IsSubmultiplicativeWeight (expAbsWeight 1) :=
  isSubmultiplicativeWeight_expAbsWeight le_rfl

/-- The unweighted Wiener convolution Banach algebra $\ell^1(\mathbb{Z}, \mathbb{C})$, realized as
`WeightedAddLpOneAlgebra ℤ (expAbsWeight 1)`. -/
abbrev WienerAlgebra := WeightedAddLpOneAlgebra ℤ (expAbsWeight 1)

/-- The unit exponential weight `expAbsWeight 1` evaluates identically to `1`. -/
@[simp] theorem expAbsWeight_one_apply (k : ℤ) : expAbsWeight 1 k = 1 := by
  simp [expAbsWeight_def]

/-- In `WienerAlgebra`, the norm equals the unweighted $\ell^1$ sum of coefficient norms. -/
theorem norm_wiener_eq_tsum (a : WienerAlgebra) : ‖a‖ = ∑' k : ℤ, ‖a.coeff k‖ := by
  simpa using (tsum_norm_mul_weight a).symm

/-- Every element of `WienerAlgebra` has summable coefficient norms. -/
theorem summable_norm_coeff_wiener (a : WienerAlgebra) : Summable fun k : ℤ ↦ ‖a.coeff k‖ := by
  simpa using summable_norm_mul_weight a

/-- Every element of `WienerAlgebra` has unconditionally summable coefficients. -/
theorem summable_coeff_wiener (a : WienerAlgebra) : Summable fun k : ℤ ↦ a.coeff k :=
  (summable_norm_coeff_wiener a).of_norm

/-- Every Fourier coefficient of `a : WienerAlgebra` is bounded in norm by `‖a‖`. -/
theorem norm_coeff_le_norm_wiener (a : WienerAlgebra) (k : ℤ) : ‖a.coeff k‖ ≤ ‖a‖ := by
  simpa using norm_coeff_mul_weight_le a k

/-- Canonical isometric `ℂ`-algebra equivalence between `WienerAlgebra` and
`AddLpOneAlgebra ℤ`. -/
def wienerAlgEquivAddLpOne : WienerAlgebra ≃ₐ[ℂ] AddLpOneAlgebra ℤ where
  toFun a := AddLpOneAlgebra.toConv a.ofWeightedConv
  invFun b := toWeightedConv b.ofConv
  left_inv a := by ext k; simp
  right_inv b := by ext k; simp
  map_add' a b := by
    ext k
    simp [AddLpOneAlgebra.ofConv_add_apply]
  map_mul' a b := by
    ext k
    rw [AddLpOneAlgebra.ofConv_toConv, AddLpOneAlgebra.ofConv_mul_apply]
    have hc : (a * b).ofWeightedConv k = (a * b).coeff k := by simp [coeff_def]
    rw [hc, coeff_mul_apply]
    exact tsum_congr fun j ↦ by simp [coeff_def]
  map_smul' c a := by
    ext k
    simp

/-- Coordinatewise identification `(wienerAlgEquivAddLpOne a).ofConv k = a.coeff k`. -/
@[simp] theorem ofConv_wienerAlgEquivAddLpOne (a : WienerAlgebra) (k : ℤ) :
    (wienerAlgEquivAddLpOne a).ofConv k = a.coeff k := by
  change (AddLpOneAlgebra.toConv a.ofWeightedConv).ofConv k = a.coeff k
  rw [AddLpOneAlgebra.ofConv_toConv, coeff_def, expAbsWeight_one_apply, Complex.ofReal_one,
    div_one]

/-- Inverse coordinatewise identification `(wienerAlgEquivAddLpOne.symm b).coeff k = b.ofConv k`. -/
@[simp] theorem coeff_wienerAlgEquivAddLpOne_symm (b : AddLpOneAlgebra ℤ) (k : ℤ) :
    (wienerAlgEquivAddLpOne.symm b).coeff k = b.ofConv k := by
  change (toWeightedConv b.ofConv).coeff k = b.ofConv k
  simp [coeff_def]

/-- `wienerAlgEquivAddLpOne` preserves norms. -/
@[simp] theorem norm_wienerAlgEquivAddLpOne (a : WienerAlgebra) :
    ‖wienerAlgEquivAddLpOne a‖ = ‖a‖ := by
  change ‖(AddLpOneAlgebra.toConv a.ofWeightedConv : AddLpOneAlgebra ℤ)‖ = ‖a‖
  rw [AddLpOneAlgebra.norm_toConv, norm_ofWeightedConv]

/-- `wienerAlgEquivAddLpOne.symm` preserves norms. -/
@[simp] theorem norm_wienerAlgEquivAddLpOne_symm (b : AddLpOneAlgebra ℤ) :
    ‖wienerAlgEquivAddLpOne.symm b‖ = ‖b‖ := by
  change ‖(toWeightedConv b.ofConv : WienerAlgebra)‖ = ‖b‖
  rw [norm_toWeightedConv, AddLpOneAlgebra.norm_ofConv]

/-- `wienerAlgEquivAddLpOne` maps point masses `single k c` to `AddLpOneAlgebra.single k c`. -/
@[simp] theorem wienerAlgEquivAddLpOne_single (k : ℤ) (c : ℂ) :
    wienerAlgEquivAddLpOne (single k c) = AddLpOneAlgebra.single k c := by
  ext j
  rw [ofConv_wienerAlgEquivAddLpOne]
  by_cases hj : j = k
  · subst hj; simp
  · rw [coeff_single_of_ne c hj, AddLpOneAlgebra.ofConv_single_of_ne c hj]

/-- `wienerAlgEquivAddLpOne` is continuous (in fact an isometry). -/
theorem continuous_wienerAlgEquivAddLpOne : Continuous wienerAlgEquivAddLpOne := by
  refine Isometry.continuous fun a b ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, norm_wienerAlgEquivAddLpOne]

/-- `wienerAlgEquivAddLpOne.symm` is continuous (in fact an isometry). -/
theorem continuous_wienerAlgEquivAddLpOne_symm : Continuous wienerAlgEquivAddLpOne.symm := by
  refine Isometry.continuous fun a b ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub,
    norm_wienerAlgEquivAddLpOne_symm]

/-- `wienerAlgEquivAddLpOne` intertwines `NormedSpace.exp`. -/
@[simp] theorem wienerAlgEquivAddLpOne_exp (a : WienerAlgebra) :
    wienerAlgEquivAddLpOne (NormedSpace.exp a) =
      NormedSpace.exp (wienerAlgEquivAddLpOne a) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) wienerAlgEquivAddLpOne.toAlgHom
    continuous_wienerAlgEquivAddLpOne a
    ((NormedSpace.expSeries_radius_eq_top ℂ WienerAlgebra).symm ▸ edist_lt_top _ _)

end WienerCarrier

/-! ### Fourier series evaluation algebra homomorphism -/

section FourierEval

/-- Pointwise Fourier series evaluation `a ↦ ∑' k : ℤ, a.coeff k * exp (I * k * θ)` as a unital
`ℂ`-algebra homomorphism on `WienerAlgebra`, factored through `AddLpOneAlgebra.angleCharAlgHom`. -/
def fourierEvalAlgHom (θ : ℝ) : WienerAlgebra →ₐ[ℂ] ℂ :=
  (AddLpOneAlgebra.angleCharAlgHom θ).comp wienerAlgEquivAddLpOne.toAlgHom

/-- Pointwise evaluation formula for `fourierEvalAlgHom θ a`. -/
@[grind =] theorem fourierEvalAlgHom_apply (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom θ a =
      ∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  change AddLpOneAlgebra.angleCharAlgHom θ (wienerAlgEquivAddLpOne a) = _
  rw [AddLpOneAlgebra.angleCharAlgHom_apply]
  exact tsum_congr fun k ↦ by rw [ofConv_wienerAlgEquivAddLpOne]

/-- Unapplied definitional equation for `fourierEvalAlgHom`. -/
theorem fourierEvalAlgHom_def (θ : ℝ) :
    (fourierEvalAlgHom θ : WienerAlgebra → ℂ) =
      fun a ↦ ∑' k : ℤ, a.coeff k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) :=
  funext fun a ↦ fourierEvalAlgHom_apply θ a

/-- Uniform bound `‖fourierEvalAlgHom θ a‖ ≤ ‖a‖` by the $\ell^1$ norm. -/
theorem norm_fourierEvalAlgHom_le (θ : ℝ) (a : WienerAlgebra) :
    ‖fourierEvalAlgHom θ a‖ ≤ ‖a‖ :=
  (AddLpOneAlgebra.norm_angleCharAlgHom_le θ (wienerAlgEquivAddLpOne a)).trans_eq
    (norm_wienerAlgEquivAddLpOne a)

/-- For each fixed angle `θ : ℝ`, `fourierEvalAlgHom θ` is continuous on `WienerAlgebra`. -/
theorem continuous_fourierEvalAlgHom (θ : ℝ) : Continuous (fourierEvalAlgHom θ) :=
  (AddLpOneAlgebra.continuous_angleCharAlgHom θ).comp continuous_wienerAlgEquivAddLpOne

/-- For each `a : WienerAlgebra`, `θ ↦ fourierEvalAlgHom θ a` is a continuous function on `ℝ`. -/
theorem continuous_fourierEvalAlgHom_left (a : WienerAlgebra) :
    Continuous fun θ : ℝ ↦ fourierEvalAlgHom θ a :=
  AddLpOneAlgebra.continuous_angleCharAlgHom_left (wienerAlgEquivAddLpOne a)

/-- `fourierEvalAlgHom` is `2π`-periodic in the angle variable `θ`. -/
@[simp] theorem fourierEvalAlgHom_add_two_pi (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom (θ + 2 * Real.pi) a = fourierEvalAlgHom θ a :=
  AddLpOneAlgebra.angleCharAlgHom_add_two_pi θ (wienerAlgEquivAddLpOne a)

/-- Periodicity predicate `Function.Periodic (fourierEvalAlgHom · a) (2 * π)`. -/
theorem periodic_fourierEvalAlgHom (a : WienerAlgebra) :
    Function.Periodic (fun θ : ℝ ↦ fourierEvalAlgHom θ a) (2 * Real.pi) :=
  fun θ ↦ fourierEvalAlgHom_add_two_pi θ a

/-- At `θ = 0`, `fourierEvalAlgHom 0 a` is the sum of all Fourier coefficients of `a`. -/
theorem fourierEvalAlgHom_zero_apply (a : WienerAlgebra) :
    fourierEvalAlgHom 0 a = ∑' k : ℤ, a.coeff k := by
  change AddLpOneAlgebra.angleCharAlgHom 0 (wienerAlgEquivAddLpOne a) = _
  rw [AddLpOneAlgebra.angleCharAlgHom_zero_apply]
  exact tsum_congr fun k ↦ ofConv_wienerAlgEquivAddLpOne a k

/-- Evaluation of `fourierEvalAlgHom θ` on a point mass `single k c`. -/
@[simp, grind =] theorem fourierEvalAlgHom_single (θ : ℝ) (k : ℤ) (c : ℂ) :
    fourierEvalAlgHom θ (single k c) = c * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  change AddLpOneAlgebra.angleCharAlgHom θ (wienerAlgEquivAddLpOne (single k c)) = _
  rw [wienerAlgEquivAddLpOne_single, AddLpOneAlgebra.angleCharAlgHom_single]

/-- `fourierEvalAlgHom θ` intertwines `NormedSpace.exp` on `WienerAlgebra` with `Complex.exp`. -/
@[simp] theorem fourierEvalAlgHom_exp (θ : ℝ) (a : WienerAlgebra) :
    fourierEvalAlgHom θ (NormedSpace.exp a) = Complex.exp (fourierEvalAlgHom θ a) := by
  change AddLpOneAlgebra.angleCharAlgHom θ (wienerAlgEquivAddLpOne (NormedSpace.exp a)) = _
  rw [wienerAlgEquivAddLpOne_exp, AddLpOneAlgebra.angleCharAlgHom_exp]; rfl

end FourierEval

/-! ### Gelfand spectrum, Wiener's $1/f$ theorem, and real-coefficient inverses -/

section SpectrumAndUnits

/-- The Gelfand spectrum of any `a : WienerAlgebra` over `ℂ` coincides with the range of its
Fourier series `θ ↦ fourierEvalAlgHom θ a` on `ℝ`. -/
theorem spectrum_eq_range_fourierEval (a : WienerAlgebra) :
    spectrum ℂ a = Set.range (fun θ : ℝ ↦ fourierEvalAlgHom θ a) := by
  rw [← AlgEquiv.spectrum_eq wienerAlgEquivAddLpOne a,
    AddLpOneAlgebra.spectrum_eq_range_angleChar]; rfl

/-- **Wiener's $1/f$ theorem**: an element `a : WienerAlgebra` is invertible in `WienerAlgebra` if
and only if its Fourier series `fourierEvalAlgHom θ a` vanishes nowhere on `ℝ`. -/
theorem isUnit_iff_fourierEval_ne_zero (a : WienerAlgebra) :
    IsUnit a ↔ ∀ θ : ℝ, fourierEvalAlgHom θ a ≠ 0 := by
  refine ⟨fun h θ ↦ (AddLpOneAlgebra.isUnit_iff_angleChar_ne_zero
      (wienerAlgEquivAddLpOne a)).mp (h.map wienerAlgEquivAddLpOne) θ, fun h ↦ ?_⟩
  have h' : IsUnit (wienerAlgEquivAddLpOne a) :=
    (AddLpOneAlgebra.isUnit_iff_angleChar_ne_zero (wienerAlgEquivAddLpOne a)).mpr h
  simpa only [AlgEquiv.symm_apply_apply] using h'.map wienerAlgEquivAddLpOne.symm

/-- If `a : WienerAlgebra` has real Fourier coefficients and `a * b = 1`, then `b` also has real
Fourier coefficients. -/
theorem coeff_im_eq_zero_of_mul_eq_one {a b : WienerAlgebra}
    (hre : ∀ k : ℤ, (a.coeff k).im = 0) (hab : a * b = 1) (k : ℤ) :
    (b.coeff k).im = 0 := by
  rw [← ofConv_wienerAlgEquivAddLpOne]
  exact AddLpOneAlgebra.ofConv_im_eq_zero_of_mul_eq_one
    (fun j ↦ by rw [ofConv_wienerAlgEquivAddLpOne]; exact hre j)
    (by rw [← map_mul, hab, map_one]) k

/-- If `a : WienerAlgebra` has real Fourier coefficients and is a unit, its inverse in
`WienerAlgebra` also has real Fourier coefficients. -/
theorem coeff_unit_inv_im_eq_zero {a : WienerAlgebra}
    (hre : ∀ k : ℤ, (a.coeff k).im = 0) (ha : IsUnit a) (k : ℤ) :
    ((↑ha.unit⁻¹ : WienerAlgebra).coeff k).im = 0 :=
  coeff_im_eq_zero_of_mul_eq_one hre ha.mul_val_inv k

end SpectrumAndUnits

/-! ### Bohr--Wiener--L\'evy winding-logarithm factorization -/

section WindingAndLog

/-- **Bohr--Wiener--L\'evy factorization**: every `a : WienerAlgebra` whose Fourier series
`fourierEvalAlgHom θ a` is everywhere nonzero on `ℝ` factors in `WienerAlgebra` as
`single m 1 * NormedSpace.exp w` for an integer winding number `m : ℤ` and an element
`w : WienerAlgebra`. -/
theorem exists_int_mul_exp_eq_of_fourierEval_ne_zero {a : WienerAlgebra}
    (hne : ∀ θ : ℝ, fourierEvalAlgHom θ a ≠ 0) :
    ∃ (m : ℤ) (w : WienerAlgebra), a = single m 1 * NormedSpace.exp w := by
  obtain ⟨m, w', hw'⟩ := AddLpOneAlgebra.exists_int_mul_exp_eq_of_angleChar_ne_zero
    (a := wienerAlgEquivAddLpOne a) fun θ ↦ hne θ
  refine ⟨m, wienerAlgEquivAddLpOne.symm w', wienerAlgEquivAddLpOne.injective ?_⟩
  rw [hw', map_mul, wienerAlgEquivAddLpOne_single, wienerAlgEquivAddLpOne_exp,
    AlgEquiv.apply_symm_apply]

/-- **Real winding-logarithm representation**: if `a : WienerAlgebra` has real Fourier coefficients,
satisfies `fourierEvalAlgHom 0 a = 1`, and vanishes nowhere on `ℝ`, then there exist an integer
winding number `m : ℤ` and an $\ell^1$ real sequence `b : ℤ → ℝ` with `b 0 = 0` such that
`fourierEvalAlgHom θ a = exp (I * m * θ + ∑' k : ℤ, b k * (exp (I * k * θ) - 1))` for all
`θ : ℝ`. -/
theorem exists_winding_and_real_log_of_fourierEval_ne_zero {a : WienerAlgebra}
    (hre : ∀ k : ℤ, (a.coeff k).im = 0) (h0 : fourierEvalAlgHom 0 a = 1)
    (hne : ∀ θ : ℝ, fourierEvalAlgHom θ a ≠ 0) :
    ∃ (m : ℤ) (b : ℤ → ℝ), b 0 = 0 ∧ Summable (fun k : ℤ ↦ |b k|) ∧
      ∀ θ : ℝ, fourierEvalAlgHom θ a =
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ) +
          ∑' k : ℤ, (b k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1)) :=
  AddLpOneAlgebra.exists_winding_and_real_log_of_angleChar_ne_zero
    (a := wienerAlgEquivAddLpOne a) (fun k ↦ by simpa using hre k) h0 hne

end WindingAndLog

/-! ### Concrete unit and non-unit witnesses in `WienerAlgebra` -/

section Witnesses

/-- Positive witness: `a = (1/3) • single 0 1 + (2/3) • single 1 1` in `WienerAlgebra` has real
Fourier coefficients, satisfies `fourierEvalAlgHom 0 a = 1`, and is a unit in `WienerAlgebra`. -/
theorem witness_wiener_isUnit_one_third_two_thirds :
    let a : WienerAlgebra := (1 / 3 : ℂ) • single 0 1 + (2 / 3 : ℂ) • single 1 1
    (∀ k : ℤ, (a.coeff k).im = 0) ∧ fourierEvalAlgHom 0 a = 1 ∧ IsUnit a := by
  intro a
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · simp only [a, coeff_add, coeff_smul]
    by_cases hk0 : k = 0
    · subst hk0; rw [coeff_single_self, coeff_single_of_ne 1 (by decide)]; norm_num
    · by_cases hk1 : k = 1
      · subst hk1; rw [coeff_single_of_ne 1 (by decide), coeff_single_self]; norm_num
      · rw [coeff_single_of_ne 1 hk0, coeff_single_of_ne 1 hk1]; simp
  · simp only [a, map_add, map_smul, fourierEvalAlgHom_single, smul_eq_mul]; norm_num
  · rw [isUnit_iff_fourierEval_ne_zero]
    intro θ hzero
    have heval : fourierEvalAlgHom θ a =
        (1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      simp [a]
    rw [heval] at hzero
    have heq : (2 / 3 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = -(1 / 3 : ℂ) := by
      linear_combination hzero
    have hnorm := congrArg norm heq
    have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by simp
    rw [norm_mul, hexp, mul_one, norm_neg] at hnorm
    norm_num at hnorm

/-- Negative witness: `a = (1/2) • single 0 1 + (1/2) • single 1 1` vanishes at `θ = π` and is
therefore not a unit in `WienerAlgebra`. -/
theorem witness_wiener_not_isUnit_half_half :
    let a : WienerAlgebra := (1 / 2 : ℂ) • single 0 1 + (1 / 2 : ℂ) • single 1 1
    fourierEvalAlgHom Real.pi a = 0 ∧ ¬ IsUnit a := by
  intro a
  have hpi : fourierEvalAlgHom Real.pi a = 0 := by
    simp only [a, map_add, map_smul, fourierEvalAlgHom_single, smul_eq_mul, Int.cast_zero,
      Int.cast_one, mul_zero, zero_mul, Complex.exp_zero, mul_one, one_mul]
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
  exact ⟨hpi, fun hu ↦ (isUnit_iff_fourierEval_ne_zero a).mp hu Real.pi hpi⟩

end Witnesses

end DiscreteConvolution

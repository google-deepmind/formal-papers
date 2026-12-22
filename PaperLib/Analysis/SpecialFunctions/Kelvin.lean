module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kelvin Functions (`ber`, `bei`) and Skin-Effect Analysis

Real and complex analytic theory of the Kelvin functions $\mathrm{ber}_\nu$ and $\mathrm{bei}_\nu$
defined as the real and imaginary parts of the rotated Bessel function
$\mathrm{kelvinComplex}(\nu, x) = J_\nu(x e^{3\pi i / 4})$, together with their order-$0$ power
series, smoothness and derivative relations, coupled order-$0$ Kelvin differential equations,
energy-Wronskian integral identity, positivity, and small-argument skin-effect impedance limit.

## Main declarations

* `Real.kelvinComplex`, `Real.kelvinBer`, `Real.kelvinBei`, `Real.kelvinComplex_def`,
  `Real.kelvinBer_def`, `Real.kelvinBei_def`, `Real.kelvinBer_eq_re`, `Real.kelvinBei_eq_im`,
  `Real.kelvinComplex_re`, `Real.kelvinComplex_im`, `Real.kelvinBer_add_I_mul_kelvinBei`:
  definitions and real-imaginary projections of the Kelvin functions.
* `Real.kelvinComplex_zero`, `Real.kelvinBer_zero`, `Real.kelvinBei_zero`,
  `Real.kelvinBer_zero_zero`, `Real.kelvinBei_zero_zero`, `Real.kelvinBer_natCast_zero`,
  `Real.kelvinBei_natCast_zero`, `Real.kelvinComplex_int_neg`, `Real.kelvinComplex_neg_int`,
  `Real.kelvinBer_int_neg`, `Real.kelvinBei_int_neg`, `Real.kelvinBer_neg_int`,
  `Real.kelvinBei_neg_int`, `Real.even_kelvinBer_zero`, `Real.even_kelvinBei_zero`:
  origin values and integer-order parity and reflection identities.
* `Real.hasSum_kelvinBer_zero`, `Real.hasSum_kelvinBei_zero`: alternating order-$0$ power-series
  expansions of `kelvinBer 0` and `kelvinBei 0`.
* `Real.contDiff_kelvinComplex_int`, `Real.contDiff_kelvinBer_int`,
  `Real.contDiff_kelvinBei_int`, `Real.continuous_kelvinComplex_int`,
  `Real.continuous_kelvinBer_int`, `Real.continuous_kelvinBei_int`,
  `Real.hasDerivAt_kelvinComplex_int`, `Real.deriv_kelvinComplex_int`,
  `Real.hasDerivAt_kelvinComplex_zero`, `Real.hasDerivAt_kelvinBer_zero`,
  `Real.hasDerivAt_kelvinBei_zero`, `Real.deriv_kelvinBer_zero`, `Real.deriv_kelvinBei_zero`,
  `Real.deriv_kelvinBer_zero_at_zero`, `Real.deriv_kelvinBei_zero_at_zero`,
  `Real.hasDerivAt_deriv_kelvinBer_zero_at_zero`,
  `Real.hasDerivAt_deriv_kelvinBei_zero_at_zero`:
  global $C^\infty$ regularity and first- and second-order derivatives.
* `Real.sq_mul_deriv_deriv_kelvinComplex_zero_add`,
  `Real.sq_mul_deriv_deriv_kelvinBer_add`, `Real.sq_mul_deriv_deriv_kelvinBei_add`,
  `Real.hasDerivAt_mul_deriv_kelvinBer_zero`, `Real.hasDerivAt_mul_deriv_kelvinBei_zero`:
  coupled order-$0$ Kelvin differential equations and self-adjoint derivative identities.
* `Real.mul_kelvinBer_deriv_kelvinBei_sub`, `Real.kelvinBer_mul_deriv_kelvinBei_sub_pos`,
  `Real.deriv_kelvinBer_sq_add_deriv_kelvinBei_sq_pos`, `Real.kelvinSkinFactor`,
  `Real.kelvinSkinFactor_def`, `Real.kelvinSkinFactor_pos`,
  `Real.tendsto_kelvinSkinFactor_nhdsGT_zero`:
  energy-Wronskian integral identity, strict positivity on $(0, \infty)$, and the small-argument
  skin-effect factor limit `1` as `x → 0⁺`.

## References

* Taha El Hajji, Lars Sjöberg, *Electromagnetic Characterization of Magnetic Ring: Case of
  Circular Cross-Section Shape*, arXiv:2606.18270 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

namespace Real

/-! ### Definitions, projections, origin values, and integer-order symmetries -/

private def kelvinTheta : ℂ :=
  Complex.exp (3 * π * Complex.I / 4)

private lemma kelvinTheta_sq : kelvinTheta ^ 2 = -Complex.I := by
  rw [kelvinTheta, ← Complex.exp_natCast_mul]
  have harg : (2 : ℕ) * (3 * (π : ℂ) * Complex.I / 4) =
      (((3 * π / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have h32 : 3 * π / 2 = π / 2 + π := by ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h32,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma sqrt_two_div_two_eq_inv : sqrt 2 / 2 = (sqrt 2)⁻¹ := by
  have hs : sqrt 2 ≠ 0 := sqrt_ne_zero'.mpr (by norm_num)
  rw [inv_eq_one_div, div_eq_div_iff two_ne_zero hs, one_mul, ← sq, sq_sqrt (by norm_num)]

private lemma kelvinTheta_re : kelvinTheta.re = -(sqrt 2)⁻¹ := by
  have harg : 3 * (π : ℂ) * Complex.I / 4 = (((3 * π / 4 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [kelvinTheta, harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hpi : 3 * π / 4 = π - π / 4 := by ring
  rw [hpi, cos_pi_sub, cos_pi_div_four, sqrt_two_div_two_eq_inv]

private lemma kelvinTheta_im : kelvinTheta.im = (sqrt 2)⁻¹ := by
  have harg : 3 * (π : ℂ) * Complex.I / 4 = (((3 * π / 4 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [kelvinTheta, harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hpi : 3 * π / 4 = π - π / 4 := by ring
  rw [hpi, sin_pi_sub, sin_pi_div_four, sqrt_two_div_two_eq_inv]

/-- Complex Kelvin function `J_ν(x exp(3 π i / 4))` of real order `ν` and real argument `x`. -/
@[pp_nodot]
def kelvinComplex (ν x : ℝ) : ℂ :=
  Complex.besselJ (ν : ℂ) ((x : ℂ) * Complex.exp (3 * π * Complex.I / 4))

/-- Kelvin function `ber_ν(x) = Re(J_ν(x exp(3 π i / 4)))` of real order `ν` and real argument
`x`. -/
@[pp_nodot]
def kelvinBer (ν x : ℝ) : ℝ :=
  (kelvinComplex ν x).re

/-- Kelvin function `bei_ν(x) = Im(J_ν(x exp(3 π i / 4)))` of real order `ν` and real argument
`x`. -/
@[pp_nodot]
def kelvinBei (ν x : ℝ) : ℝ :=
  (kelvinComplex ν x).im

/-- Unfolds `Real.kelvinComplex` to its defining complex Bessel value. -/
theorem kelvinComplex_def (ν x : ℝ) :
    kelvinComplex ν x =
      Complex.besselJ (ν : ℂ) ((x : ℂ) * Complex.exp (3 * π * Complex.I / 4)) := by rfl

/-- Unfolds `Real.kelvinBer` to the real part of its defining complex Bessel value. -/
theorem kelvinBer_def (ν x : ℝ) :
    kelvinBer ν x =
      (Complex.besselJ (ν : ℂ) ((x : ℂ) * Complex.exp (3 * π * Complex.I / 4))).re := by rfl

/-- Unfolds `Real.kelvinBei` to the imaginary part of its defining complex Bessel value. -/
theorem kelvinBei_def (ν x : ℝ) :
    kelvinBei ν x =
      (Complex.besselJ (ν : ℂ) ((x : ℂ) * Complex.exp (3 * π * Complex.I / 4))).im := by rfl

/-- Expresses `Real.kelvinBer ν x` as `(Real.kelvinComplex ν x).re`. -/
theorem kelvinBer_eq_re (ν x : ℝ) : kelvinBer ν x = (kelvinComplex ν x).re := by rfl

/-- Expresses `Real.kelvinBei ν x` as `(Real.kelvinComplex ν x).im`. -/
theorem kelvinBei_eq_im (ν x : ℝ) : kelvinBei ν x = (kelvinComplex ν x).im := by rfl

/-- Real part `(Real.kelvinComplex ν x).re = Real.kelvinBer ν x`. -/
@[simp, grind =]
theorem kelvinComplex_re (ν x : ℝ) : (kelvinComplex ν x).re = kelvinBer ν x := by rfl

/-- Imaginary part `(Real.kelvinComplex ν x).im = Real.kelvinBei ν x`. -/
@[simp, grind =]
theorem kelvinComplex_im (ν x : ℝ) : (kelvinComplex ν x).im = kelvinBei ν x := by rfl

/-- Cartesian decomposition `(ber_ν(x) : ℂ) + i * bei_ν(x) = kelvinComplex ν x`. -/
@[simp]
theorem kelvinBer_add_I_mul_kelvinBei (ν x : ℝ) :
    (kelvinBer ν x : ℂ) + Complex.I * (kelvinBei ν x : ℂ) = kelvinComplex ν x := by
  rw [kelvinBer_eq_re, kelvinBei_eq_im, mul_comm Complex.I _, Complex.re_add_im]

/-- Value of `Real.kelvinComplex ν 0`: `1` when `ν = 0` and `0` otherwise. For non-integer
`ν < 0`, the value `0` reflects Lean's `0 ^ w = 0` totalization convention inherited from
`Complex.besselJ_zero`. -/
@[simp, grind =]
theorem kelvinComplex_zero (ν : ℝ) : kelvinComplex ν 0 = if ν = 0 then 1 else 0 := by
  rw [kelvinComplex_def, Complex.ofReal_zero, zero_mul, Complex.besselJ_zero]
  simp

/-- Value of `Real.kelvinBer ν 0`: `1` when `ν = 0` and `0` otherwise. For non-integer `ν < 0`,
the value `0` reflects Lean's `0 ^ w = 0` totalization convention inherited from
`Complex.besselJ_zero`. -/
@[simp, grind =]
theorem kelvinBer_zero (ν : ℝ) : kelvinBer ν 0 = if ν = 0 then 1 else 0 := by
  rw [kelvinBer_eq_re, kelvinComplex_zero]
  split_ifs <;> simp

/-- Value of `Real.kelvinBei ν 0`: `0` for every real order `ν`. For non-integer `ν < 0`, the
value `0` reflects Lean's `0 ^ w = 0` totalization convention inherited from
`Complex.besselJ_zero`. -/
@[simp, grind =]
theorem kelvinBei_zero (ν : ℝ) : kelvinBei ν 0 = 0 := by
  rw [kelvinBei_eq_im, kelvinComplex_zero]
  split_ifs <;> simp

/-- Origin value `ber_0(0) = 1`. -/
@[grind =]
theorem kelvinBer_zero_zero : kelvinBer 0 0 = 1 := by simp

/-- Origin value `bei_0(0) = 0`. -/
@[grind =]
theorem kelvinBei_zero_zero : kelvinBei 0 0 = 0 := by simp

/-- Origin value `ber_n(0) = if n = 0 then 1 else 0` for `n : ℕ`. -/
theorem kelvinBer_natCast_zero (n : ℕ) : kelvinBer n 0 = if n = 0 then 1 else 0 := by
  simp

/-- Origin value `bei_n(0) = 0` for `n : ℕ`. -/
theorem kelvinBei_natCast_zero (n : ℕ) : kelvinBei n 0 = 0 := by
  simp

/-- Argument parity `kelvinComplex n (-x) = (-1)^n * kelvinComplex n x` for `n : ℤ`. -/
@[simp, grind =]
theorem kelvinComplex_int_neg (n : ℤ) (x : ℝ) :
    kelvinComplex n (-x) = (-1 : ℂ) ^ n * kelvinComplex n x := by
  rw [kelvinComplex_def, kelvinComplex_def, Complex.ofReal_neg, neg_mul, Complex.ofReal_intCast,
    Complex.besselJ_int_neg]

/-- Order reflection `kelvinComplex (-n) x = (-1)^n * kelvinComplex n x` for `n : ℤ`. -/
@[simp, grind =]
theorem kelvinComplex_neg_int (n : ℤ) (x : ℝ) :
    kelvinComplex (-(n : ℝ)) x = (-1 : ℂ) ^ n * kelvinComplex n x := by
  rw [kelvinComplex_def, kelvinComplex_def, Complex.ofReal_neg, Complex.ofReal_intCast,
    Complex.besselJ_neg_int]

/-- Argument parity `ber_n(-x) = (-1)^n * ber_n(x)` for `n : ℤ`. -/
@[simp, grind =]
theorem kelvinBer_int_neg (n : ℤ) (x : ℝ) :
    kelvinBer n (-x) = (-1 : ℝ) ^ n * kelvinBer n x := by
  rw [kelvinBer_eq_re, kelvinComplex_int_neg,
    show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, kelvinComplex_re]

/-- Argument parity `bei_n(-x) = (-1)^n * bei_n(x)` for `n : ℤ`. -/
@[simp, grind =]
theorem kelvinBei_int_neg (n : ℤ) (x : ℝ) :
    kelvinBei n (-x) = (-1 : ℝ) ^ n * kelvinBei n x := by
  rw [kelvinBei_eq_im, kelvinComplex_int_neg,
    show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    Complex.im_ofReal_mul, kelvinComplex_im]

/-- Order reflection `ber_{-n}(x) = (-1)^n * ber_n(x)` for `n : ℤ`. -/
@[simp, grind =]
theorem kelvinBer_neg_int (n : ℤ) (x : ℝ) :
    kelvinBer (-(n : ℝ)) x = (-1 : ℝ) ^ n * kelvinBer n x := by
  rw [kelvinBer_eq_re, kelvinComplex_neg_int,
    show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, kelvinComplex_re]

/-- Order reflection `bei_{-n}(x) = (-1)^n * bei_n(x)` for `n : ℤ`. -/
@[simp, grind =]
theorem kelvinBei_neg_int (n : ℤ) (x : ℝ) :
    kelvinBei (-(n : ℝ)) x = (-1 : ℝ) ^ n * kelvinBei n x := by
  rw [kelvinBei_eq_im, kelvinComplex_neg_int,
    show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    Complex.im_ofReal_mul, kelvinComplex_im]

/-- Evenness of `Real.kelvinBer 0` on `ℝ`. -/
theorem even_kelvinBer_zero : Function.Even (kelvinBer 0) := fun x ↦ by
  simpa using kelvinBer_int_neg 0 x

/-- Evenness of `Real.kelvinBei 0` on `ℝ`. -/
theorem even_kelvinBei_zero : Function.Even (kelvinBei 0) := fun x ↦ by
  simpa using kelvinBei_int_neg 0 x

/-! ### Order-0 power-series expansions -/

private lemma hasSum_kelvinComplex_zero (x : ℝ) :
    HasSum (fun j : ℕ ↦ Complex.I ^ j *
      (((x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) : ℝ) : ℂ)) (kelvinComplex 0 x) := by
  have hJ := Complex.hasSum_besselJ_natCast 0 ((x : ℂ) * kelvinTheta)
  rw [Nat.cast_zero, show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl] at hJ
  have htarget : Complex.besselJ ((0 : ℝ) : ℂ) ((x : ℂ) * kelvinTheta) = kelvinComplex 0 x := by
    rw [kelvinComplex_def, kelvinTheta]
  rw [htarget] at hJ
  refine hJ.congr_fun fun j ↦ ?_
  have hpow : (((x : ℂ) * kelvinTheta) / 2) ^ (2 * j + 0) =
      (((x / 2) ^ (2 * j) : ℝ) : ℂ) * (-Complex.I) ^ j := by
    rw [add_zero, show ((x : ℂ) * kelvinTheta) / 2 = ((x / 2 : ℝ) : ℂ) * kelvinTheta by
        push_cast; ring,
      mul_pow, pow_mul kelvinTheta 2 j, kelvinTheta_sq, ← Complex.ofReal_pow]
  rw [hpow, add_zero, show (-1 : ℂ) ^ j * ((((x / 2) ^ (2 * j) : ℝ) : ℂ) * (-Complex.I) ^ j) =
      ((-1 : ℂ) * (-Complex.I)) ^ j * (((x / 2) ^ (2 * j) : ℝ) : ℂ) by rw [mul_pow]; ring,
    neg_one_mul, neg_neg]
  push_cast
  ring

/-- Alternating power-series expansion of `Real.kelvinBer 0 x`:
`∑_{k=0}^∞ (-1)^k (x/2)^{4k} / ((2k)!)^2 = ber_0(x)`. -/
theorem hasSum_kelvinBer_zero (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (x / 2) ^ (4 * k) / (((2 * k).factorial : ℝ) ^ 2))
      (kelvinBer 0 x) := by
  have hre := Complex.hasSum_re (hasSum_kelvinComplex_zero x)
  rw [kelvinComplex_re] at hre
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  have hoff : ∀ j : ℕ, j ∉ Set.range (fun k : ℕ ↦ 2 * k) →
      (Complex.I ^ j * (((x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) : ℝ) : ℂ)).re = 0 := by
    intro j hj
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact absurd ⟨k, by dsimp; ring⟩ hj
    · have hpow : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
        rw [pow_add Complex.I (2 * k) 1, pow_one, pow_mul Complex.I 2 k, Complex.I_sq]
        push_cast; rfl
      rw [hpow, mul_assoc, mul_comm Complex.I _, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hsub := (hinj.hasSum_iff hoff).mpr hre
  refine hsub.congr_fun fun k ↦ ?_
  dsimp [Function.comp_def]
  have hpow : Complex.I ^ (2 * k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [pow_mul Complex.I 2 k, Complex.I_sq]
    push_cast; rfl
  rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_re, show 2 * (2 * k) = 4 * k by omega]
  ring

/-- Alternating power-series expansion of `Real.kelvinBei 0 x`:
`∑_{k=0}^∞ (-1)^k (x/2)^{4k+2} / ((2k+1)!)^2 = bei_0(x)`. -/
theorem hasSum_kelvinBei_zero (x : ℝ) :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ k * (x / 2) ^ (4 * k + 2) / (((2 * k + 1).factorial : ℝ) ^ 2))
      (kelvinBei 0 x) := by
  have him := Complex.hasSum_im (hasSum_kelvinComplex_zero x)
  rw [kelvinComplex_im] at him
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
    dsimp at h; omega
  have hoff : ∀ j : ℕ, j ∉ Set.range (fun k : ℕ ↦ 2 * k + 1) →
      (Complex.I ^ j * (((x / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) : ℝ) : ℂ)).im = 0 := by
    intro j hj
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow : Complex.I ^ (k + k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
        rw [← two_mul, pow_mul Complex.I 2 k, Complex.I_sq]
        push_cast; rfl
      rw [hpow, ← Complex.ofReal_mul, Complex.ofReal_im]
    · exact absurd ⟨k, rfl⟩ hj
  have hsub := (hinj.hasSum_iff hoff).mpr him
  refine hsub.congr_fun fun k ↦ ?_
  dsimp [Function.comp_def]
  have hpow : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
    rw [pow_add Complex.I (2 * k) 1, pow_one, pow_mul Complex.I 2 k, Complex.I_sq]
    push_cast; rfl
  rw [hpow, mul_assoc, mul_comm Complex.I _, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_I_im, Complex.ofReal_re, show 2 * (2 * k + 1) = 4 * k + 2 by omega]
  ring

/-! ### Smoothness, derivatives, and coupled order-0 Kelvin differential equations -/

/-- For `n : ℤ`, `Real.kelvinComplex n` is `C^∞`-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_kelvinComplex_int (n : ℤ) : ContDiff ℝ ∞ (kelvinComplex n) := by
  have heq : kelvinComplex n = fun x : ℝ ↦
      Complex.besselJ (n : ℂ) (Complex.ofRealCLM x * kelvinTheta) :=
    funext fun x ↦ by rw [kelvinComplex_def, kelvinTheta]; rfl
  rw [heq]
  exact ((Complex.analyticOnNhd_besselJ_int n).contDiff.restrict_scalars ℝ).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- For `n : ℤ`, `Real.kelvinBer n` is `C^∞`-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_kelvinBer_int (n : ℤ) : ContDiff ℝ ∞ (kelvinBer n) := by
  have heq : kelvinBer n = fun x : ℝ ↦ Complex.reCLM (kelvinComplex n x) :=
    funext fun x ↦ kelvinBer_eq_re n x
  rw [heq]
  exact Complex.reCLM.contDiff.comp (contDiff_kelvinComplex_int n)

/-- For `n : ℤ`, `Real.kelvinBei n` is `C^∞`-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_kelvinBei_int (n : ℤ) : ContDiff ℝ ∞ (kelvinBei n) := by
  have heq : kelvinBei n = fun x : ℝ ↦ Complex.imCLM (kelvinComplex n x) :=
    funext fun x ↦ kelvinBei_eq_im n x
  rw [heq]
  exact Complex.imCLM.contDiff.comp (contDiff_kelvinComplex_int n)

/-- For `n : ℤ`, `Real.kelvinComplex n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_kelvinComplex_int (n : ℤ) : Continuous (kelvinComplex n) :=
  (contDiff_kelvinComplex_int n).continuous

/-- For `n : ℤ`, `Real.kelvinBer n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_kelvinBer_int (n : ℤ) : Continuous (kelvinBer n) :=
  (contDiff_kelvinBer_int n).continuous

/-- For `n : ℤ`, `Real.kelvinBei n` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_kelvinBei_int (n : ℤ) : Continuous (kelvinBei n) :=
  (contDiff_kelvinBei_int n).continuous

@[fun_prop]
private lemma continuous_kelvinBer_zero : Continuous (kelvinBer 0) := by
  simpa using continuous_kelvinBer_int 0

@[fun_prop]
private lemma continuous_kelvinBei_zero : Continuous (kelvinBei 0) := by
  simpa using continuous_kelvinBei_int 0

private lemma hasDerivAt_kelvinArg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) * kelvinTheta) kelvinTheta x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const kelvinTheta

/-- Derivative of `Real.kelvinComplex n` for integer order `n : ℤ` at every `x : ℝ`. -/
theorem hasDerivAt_kelvinComplex_int (n : ℤ) (x : ℝ) :
    HasDerivAt (kelvinComplex n)
      (Complex.exp (3 * π * Complex.I / 4) *
        ((kelvinComplex ((n : ℝ) - 1) x - kelvinComplex ((n : ℝ) + 1) x) / 2)) x := by
  have hB := Complex.hasDerivAt_besselJ_int n ((x : ℂ) * kelvinTheta)
  have hc := hB.scomp x (hasDerivAt_kelvinArg x)
  have heq : Complex.besselJ (n : ℂ) ∘ (fun y : ℝ ↦ (y : ℂ) * kelvinTheta) = kelvinComplex n := by
    ext y; rw [Function.comp_apply, kelvinComplex_def, kelvinTheta, Complex.ofReal_intCast]
  rw [heq] at hc
  refine hc.congr_deriv ?_
  dsimp only [smul_eq_mul]
  rw [kelvinTheta, kelvinComplex_def, kelvinComplex_def]
  push_cast
  rfl

/-- Pointwise derivative of `Real.kelvinComplex n` for `n : ℤ`. -/
theorem deriv_kelvinComplex_int (n : ℤ) (x : ℝ) :
    deriv (kelvinComplex n) x =
      Complex.exp (3 * π * Complex.I / 4) *
        ((kelvinComplex ((n : ℝ) - 1) x - kelvinComplex ((n : ℝ) + 1) x) / 2) :=
  (hasDerivAt_kelvinComplex_int n x).deriv

/-- Derivative of `Real.kelvinComplex 0` at every `x : ℝ`:
`kelvinComplex 0` has derivative `-exp(3 π i / 4) * kelvinComplex 1 x`. -/
theorem hasDerivAt_kelvinComplex_zero (x : ℝ) :
    HasDerivAt (kelvinComplex 0)
      (-Complex.exp (3 * π * Complex.I / 4) * kelvinComplex 1 x) x := by
  have h0 := hasDerivAt_kelvinComplex_int 0 x
  have hm1 : kelvinComplex ((0 : ℤ) - 1 : ℝ) x = -kelvinComplex 1 x := by
    simpa using kelvinComplex_neg_int 1 x
  simp only [Int.cast_zero, zero_sub, zero_add] at h0 hm1 ⊢
  rw [hm1] at h0
  refine h0.congr_deriv ?_
  ring

/-- Derivative of `Real.kelvinBer 0` at every `x : ℝ`:
`ber_0'(x) = (ber_1(x) + bei_1(x)) / √2`. -/
theorem hasDerivAt_kelvinBer_zero (x : ℝ) :
    HasDerivAt (kelvinBer 0) ((kelvinBer 1 x + kelvinBei 1 x) / sqrt 2) x := by
  have hc := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_kelvinComplex_zero x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (kelvinBer_eq_re 0 t).symm)
  refine hc.congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  change (-kelvinTheta * kelvinComplex 1 x).re = _
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, kelvinTheta_re, kelvinTheta_im,
    kelvinComplex_re, kelvinComplex_im]
  ring

/-- Derivative of `Real.kelvinBei 0` at every `x : ℝ`:
`bei_0'(x) = (bei_1(x) - ber_1(x)) / √2`. -/
theorem hasDerivAt_kelvinBei_zero (x : ℝ) :
    HasDerivAt (kelvinBei 0) ((kelvinBei 1 x - kelvinBer 1 x) / sqrt 2) x := by
  have hc := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_kelvinComplex_zero x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (kelvinBei_eq_im 0 t).symm)
  refine hc.congr_deriv ?_
  dsimp only [Complex.imCLM_apply]
  change (-kelvinTheta * kelvinComplex 1 x).im = _
  rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, kelvinTheta_re, kelvinTheta_im,
    kelvinComplex_re, kelvinComplex_im]
  ring

/-- Pointwise derivative `deriv (Real.kelvinBer 0) x = (ber_1(x) + bei_1(x)) / √2`. -/
theorem deriv_kelvinBer_zero (x : ℝ) :
    deriv (kelvinBer 0) x = (kelvinBer 1 x + kelvinBei 1 x) / sqrt 2 :=
  (hasDerivAt_kelvinBer_zero x).deriv

/-- Pointwise derivative `deriv (Real.kelvinBei 0) x = (bei_1(x) - ber_1(x)) / √2`. -/
theorem deriv_kelvinBei_zero (x : ℝ) :
    deriv (kelvinBei 0) x = (kelvinBei 1 x - kelvinBer 1 x) / sqrt 2 :=
  (hasDerivAt_kelvinBei_zero x).deriv

/-- Origin derivative `deriv (Real.kelvinBer 0) 0 = 0`. -/
@[simp]
theorem deriv_kelvinBer_zero_at_zero : deriv (kelvinBer 0) 0 = 0 := by
  rw [deriv_kelvinBer_zero, kelvinBer_zero, kelvinBei_zero]
  simp

/-- Origin derivative `deriv (Real.kelvinBei 0) 0 = 0`. -/
@[simp]
theorem deriv_kelvinBei_zero_at_zero : deriv (kelvinBei 0) 0 = 0 := by
  rw [deriv_kelvinBei_zero, kelvinBer_zero, kelvinBei_zero]
  simp

private lemma hasDerivAt_deriv_kelvinComplex_zero_at_zero :
    HasDerivAt (deriv (kelvinComplex 0)) (Complex.I / 2) 0 := by
  have hfun : deriv (kelvinComplex 0) = fun y : ℝ ↦ -kelvinTheta * kelvinComplex 1 y := by
    ext y
    simpa [kelvinTheta] using (hasDerivAt_kelvinComplex_zero y).deriv
  have h1 := hasDerivAt_kelvinComplex_int 1 0
  simp only [Int.cast_one, sub_self, kelvinComplex_zero, ↓reduceIte] at h1
  have h1' : HasDerivAt (kelvinComplex 1) (kelvinTheta * (1 / 2)) 0 := by
    simpa [kelvinTheta] using h1
  have hd := h1'.const_mul (-kelvinTheta)
  rw [hfun]
  refine hd.congr_deriv ?_
  calc -kelvinTheta * (kelvinTheta * (1 / 2))
      = -(kelvinTheta ^ 2) / 2 := by ring
    _ = Complex.I / 2 := by rw [kelvinTheta_sq]; ring

private lemma deriv_kelvinBer_zero_eq_re (y : ℝ) :
    deriv (kelvinBer 0) y = (deriv (kelvinComplex 0) y).re := by
  have heq : kelvinBer 0 = Complex.reCLM ∘ kelvinComplex 0 := funext fun t ↦ kelvinBer_eq_re 0 t
  rw [heq, (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_kelvinComplex_zero y)).deriv, (hasDerivAt_kelvinComplex_zero y).deriv]
  rfl

private lemma deriv_kelvinBei_zero_eq_im (y : ℝ) :
    deriv (kelvinBei 0) y = (deriv (kelvinComplex 0) y).im := by
  have heq : kelvinBei 0 = Complex.imCLM ∘ kelvinComplex 0 := funext fun t ↦ kelvinBei_eq_im 0 t
  rw [heq, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_kelvinComplex_zero y)).deriv, (hasDerivAt_kelvinComplex_zero y).deriv]
  rfl

/-- Second-order origin derivative `HasDerivAt (deriv (Real.kelvinBer 0)) 0 0`. -/
theorem hasDerivAt_deriv_kelvinBer_zero_at_zero :
    HasDerivAt (deriv (kelvinBer 0)) 0 0 := by
  have hfun : deriv (kelvinBer 0) = Complex.reCLM ∘ deriv (kelvinComplex 0) :=
    funext deriv_kelvinBer_zero_eq_re
  rw [hfun]
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    hasDerivAt_deriv_kelvinComplex_zero_at_zero
  refine hc.congr_deriv ?_
  simp

/-- Second-order origin derivative `HasDerivAt (deriv (Real.kelvinBei 0)) (1 / 2) 0`. -/
theorem hasDerivAt_deriv_kelvinBei_zero_at_zero :
    HasDerivAt (deriv (kelvinBei 0)) (1 / 2) 0 := by
  have hfun : deriv (kelvinBei 0) = Complex.imCLM ∘ deriv (kelvinComplex 0) :=
    funext deriv_kelvinBei_zero_eq_im
  rw [hfun]
  have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    hasDerivAt_deriv_kelvinComplex_zero_at_zero
  refine hc.congr_deriv ?_
  simp

/-- Complex order-`0` Kelvin differential equation on `ℝ`:
`x^2 (kelvinComplex 0)''(x) + x (kelvinComplex 0)'(x) - i x^2 kelvinComplex 0 x = 0`. -/
theorem sq_mul_deriv_deriv_kelvinComplex_zero_add (x : ℝ) :
    (x : ℂ) ^ 2 * deriv (deriv (kelvinComplex 0)) x +
      (x : ℂ) * deriv (kelvinComplex 0) x -
      Complex.I * (x : ℂ) ^ 2 * kelvinComplex 0 x = 0 := by
  let g : ℂ → ℂ := Complex.besselJ (0 : ℤ)
  have hcomp : kelvinComplex 0 = g ∘ (fun t : ℝ ↦ (t : ℂ) * kelvinTheta) := by
    ext t; simp [g, kelvinComplex_def, kelvinTheta]
  have hfun1 : deriv (kelvinComplex 0) =
      fun y : ℝ ↦ kelvinTheta * deriv g ((y : ℂ) * kelvinTheta) := by
    ext y
    have hg : HasDerivAt g (deriv g ((y : ℂ) * kelvinTheta)) ((y : ℂ) * kelvinTheta) :=
      (Complex.analyticAt_besselJ_int 0 _).differentiableAt.hasDerivAt
    rw [hcomp, (hg.scomp y (hasDerivAt_kelvinArg y)).deriv]
    simp [smul_eq_mul]
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) ((x : ℂ) * kelvinTheta))
      ((x : ℂ) * kelvinTheta) :=
    (Complex.analyticAt_besselJ_int 0 _).deriv.differentiableAt.hasDerivAt
  have hd2 : deriv (deriv (kelvinComplex 0)) x =
      kelvinTheta ^ 2 * deriv (deriv g) ((x : ℂ) * kelvinTheta) := by
    rw [hfun1]
    have hc := ((hg2.scomp x (hasDerivAt_kelvinArg x)).const_mul kelvinTheta).deriv
    simpa [smul_eq_mul, sq, mul_assoc] using hc
  have hode := Complex.sq_mul_deriv_deriv_besselJ_int_add 0 ((x : ℂ) * kelvinTheta)
  have hF0 : Complex.besselJ ((0 : ℤ) : ℂ) ((x : ℂ) * kelvinTheta) = kelvinComplex 0 x := by
    simp [kelvinComplex_def, kelvinTheta]
  rw [hF0] at hode
  have hode' : ((x : ℂ) * kelvinTheta) ^ 2 * deriv (deriv g) ((x : ℂ) * kelvinTheta) +
      ((x : ℂ) * kelvinTheta) * deriv g ((x : ℂ) * kelvinTheta) +
      ((x : ℂ) * kelvinTheta) ^ 2 * kelvinComplex 0 x = 0 := by
    simpa only [g, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] using hode
  have hd1 : deriv (kelvinComplex 0) x = kelvinTheta * deriv g ((x : ℂ) * kelvinTheta) := by
    rw [hfun1]
  rw [hd2, hd1]
  calc (x : ℂ) ^ 2 * (kelvinTheta ^ 2 * deriv (deriv g) ((x : ℂ) * kelvinTheta)) +
        (x : ℂ) * (kelvinTheta * deriv g ((x : ℂ) * kelvinTheta)) -
        Complex.I * (x : ℂ) ^ 2 * kelvinComplex 0 x
      = ((x : ℂ) * kelvinTheta) ^ 2 * deriv (deriv g) ((x : ℂ) * kelvinTheta) +
          ((x : ℂ) * kelvinTheta) * deriv g ((x : ℂ) * kelvinTheta) +
          ((x : ℂ) * kelvinTheta) ^ 2 * kelvinComplex 0 x := by
        rw [mul_pow, kelvinTheta_sq]; ring
    _ = 0 := hode'

private lemma differentiable_deriv_kelvinComplex_zero :
    Differentiable ℝ (deriv (kelvinComplex 0)) := by
  have hfun : deriv (kelvinComplex 0) = fun y : ℝ ↦ -kelvinTheta * kelvinComplex 1 y := by
    ext y
    simpa [kelvinTheta] using (hasDerivAt_kelvinComplex_zero y).deriv
  rw [hfun]
  have hd1 : ContDiff ℝ ∞ (kelvinComplex 1) := by simpa using contDiff_kelvinComplex_int 1
  exact (hd1.differentiable (by simp)).const_mul (-kelvinTheta)

/-- Coupled order-`0` Kelvin differential equation for `Real.kelvinBer 0`:
`x^2 ber_0''(x) + x ber_0'(x) + x^2 bei_0(x) = 0` for all `x : ℝ`. -/
theorem sq_mul_deriv_deriv_kelvinBer_add (x : ℝ) :
    x ^ 2 * deriv (deriv (kelvinBer 0)) x + x * deriv (kelvinBer 0) x +
      x ^ 2 * kelvinBei 0 x = 0 := by
  have hd1 : deriv (kelvinBer 0) = Complex.reCLM ∘ deriv (kelvinComplex 0) :=
    funext deriv_kelvinBer_zero_eq_re
  have hd2 : deriv (deriv (kelvinBer 0)) x = (deriv (deriv (kelvinComplex 0)) x).re := by
    rw [hd1]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (differentiable_deriv_kelvinComplex_zero x).hasDerivAt).deriv
  have hd1x : deriv (kelvinBer 0) x = (deriv (kelvinComplex 0) x).re :=
    deriv_kelvinBer_zero_eq_re x
  have hre := congrArg Complex.re (sq_mul_deriv_deriv_kelvinComplex_zero_add x)
  rw [Complex.sub_re, Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, mul_assoc Complex.I _ _, Complex.I_mul_re, Complex.im_ofReal_mul,
    kelvinComplex_im, Complex.zero_re] at hre
  rw [hd2, hd1x]
  linarith

/-- Coupled order-`0` Kelvin differential equation for `Real.kelvinBei 0`:
`x^2 bei_0''(x) + x bei_0'(x) - x^2 ber_0(x) = 0` for all `x : ℝ`. -/
theorem sq_mul_deriv_deriv_kelvinBei_add (x : ℝ) :
    x ^ 2 * deriv (deriv (kelvinBei 0)) x + x * deriv (kelvinBei 0) x -
      x ^ 2 * kelvinBer 0 x = 0 := by
  have hd1 : deriv (kelvinBei 0) = Complex.imCLM ∘ deriv (kelvinComplex 0) :=
    funext deriv_kelvinBei_zero_eq_im
  have hd2 : deriv (deriv (kelvinBei 0)) x = (deriv (deriv (kelvinComplex 0)) x).im := by
    rw [hd1]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      (differentiable_deriv_kelvinComplex_zero x).hasDerivAt).deriv
  have hd1x : deriv (kelvinBei 0) x = (deriv (kelvinComplex 0) x).im :=
    deriv_kelvinBei_zero_eq_im x
  have him := congrArg Complex.im (sq_mul_deriv_deriv_kelvinComplex_zero_add x)
  rw [Complex.sub_im, Complex.add_im, ← Complex.ofReal_pow, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul, mul_assoc Complex.I _ _, Complex.I_mul_im, Complex.re_ofReal_mul,
    kelvinComplex_re, Complex.zero_im] at him
  rw [hd2, hd1x]
  linarith

/-- Self-adjoint derivative identity `(x ber_0'(x))' = -x bei_0(x)` for all `x : ℝ`. -/
theorem hasDerivAt_mul_deriv_kelvinBer_zero (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * deriv (kelvinBer 0) t) (-x * kelvinBei 0 x) x := by
  have hfun : deriv (kelvinBer 0) = fun t : ℝ ↦ (kelvinBer 1 t + kelvinBei 1 t) / sqrt 2 :=
    funext deriv_kelvinBer_zero
  have hd_ber1 : Differentiable ℝ (kelvinBer 1) :=
    (by simpa using contDiff_kelvinBer_int 1 : ContDiff ℝ ∞ (kelvinBer 1)).differentiable
      (by simp)
  have hd_bei1 : Differentiable ℝ (kelvinBei 1) :=
    (by simpa using contDiff_kelvinBei_int 1 : ContDiff ℝ ∞ (kelvinBei 1)).differentiable
      (by simp)
  have hdiff1 : Differentiable ℝ (deriv (kelvinBer 0)) := by
    rw [hfun]
    exact (hd_ber1.add hd_bei1).div_const (sqrt 2)
  have hprod := (hasDerivAt_id' x).mul (hdiff1 x).hasDerivAt
  refine hprod.congr_deriv ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hode := sq_mul_deriv_deriv_kelvinBer_add x
    apply mul_left_cancel₀ hx
    linear_combination hode

/-- Self-adjoint derivative identity `(x bei_0'(x))' = x ber_0(x)` for all `x : ℝ`. -/
theorem hasDerivAt_mul_deriv_kelvinBei_zero (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * deriv (kelvinBei 0) t) (x * kelvinBer 0 x) x := by
  have hfun : deriv (kelvinBei 0) = fun t : ℝ ↦ (kelvinBei 1 t - kelvinBer 1 t) / sqrt 2 :=
    funext deriv_kelvinBei_zero
  have hd_ber1 : Differentiable ℝ (kelvinBer 1) :=
    (by simpa using contDiff_kelvinBer_int 1 : ContDiff ℝ ∞ (kelvinBer 1)).differentiable
      (by simp)
  have hd_bei1 : Differentiable ℝ (kelvinBei 1) :=
    (by simpa using contDiff_kelvinBei_int 1 : ContDiff ℝ ∞ (kelvinBei 1)).differentiable
      (by simp)
  have hdiff1 : Differentiable ℝ (deriv (kelvinBei 0)) := by
    rw [hfun]
    exact (hd_bei1.sub hd_ber1).div_const (sqrt 2)
  have hprod := (hasDerivAt_id' x).mul (hdiff1 x).hasDerivAt
  refine hprod.congr_deriv ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hode := sq_mul_deriv_deriv_kelvinBei_add x
    apply mul_left_cancel₀ hx
    linear_combination hode

/-! ### Energy-Wronskian integral identity, positivity, and skin-effect limit -/

/-- Energy-Wronskian integral identity for order-`0` Kelvin functions:
`x * (ber_0(x) bei_0'(x) - bei_0(x) ber_0'(x)) = ∫_0^x t (ber_0(t)^2 + bei_0(t)^2) dt`. -/
theorem mul_kelvinBer_deriv_kelvinBei_sub (x : ℝ) :
    x * (kelvinBer 0 x * deriv (kelvinBei 0) x - kelvinBei 0 x * deriv (kelvinBer 0) x) =
      ∫ t in (0 : ℝ)..x, t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2) := by
  let W : ℝ → ℝ := fun t ↦
    kelvinBer 0 t * (t * deriv (kelvinBei 0) t) - kelvinBei 0 t * (t * deriv (kelvinBer 0) t)
  have hW (t : ℝ) : HasDerivAt W (t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2)) t := by
    have h1 := ((hasDerivAt_kelvinBer_zero t).congr_deriv (deriv_kelvinBer_zero t).symm).mul
      (hasDerivAt_mul_deriv_kelvinBei_zero t)
    have h2 := ((hasDerivAt_kelvinBei_zero t).congr_deriv (deriv_kelvinBei_zero t).symm).mul
      (hasDerivAt_mul_deriv_kelvinBer_zero t)
    exact (h1.sub h2).congr_deriv (by ring)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2)) volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦
      t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2)).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW t) hint
  have hW0 : W 0 = 0 := by simp [W]
  have hWx : W x =
      x * (kelvinBer 0 x * deriv (kelvinBei 0) x - kelvinBei 0 x * deriv (kelvinBer 0) x) := by
    dsimp [W]; ring
  rw [hftc, hW0, sub_zero, hWx]

/-- Strict positivity of the cross-Wronskian `ber_0(x) bei_0'(x) - bei_0(x) ber_0'(x)` for
`x > 0`. -/
theorem kelvinBer_mul_deriv_kelvinBei_sub_pos {x : ℝ} (hx : 0 < x) :
    0 < kelvinBer 0 x * deriv (kelvinBei 0) x - kelvinBei 0 x * deriv (kelvinBer 0) x := by
  have hint_pos : 0 < ∫ t in (0 : ℝ)..x, t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2) := by
    have hcont : Continuous fun t : ℝ ↦ t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2) := by
      fun_prop
    have hne : ∀ᶠ t in 𝓝[>] 0, kelvinBer 0 t ≠ 0 :=
      (continuous_kelvinBer_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
        (by rw [kelvinBer_zero_zero]; exact one_ne_zero)
    obtain ⟨c, hcne, hcIoo⟩ := (hne.and (Ioo_mem_nhdsGT hx)).exists
    refine intervalIntegral.integral_pos hx hcont.continuousOn
      (fun t ht ↦ mul_nonneg ht.1.le (by positivity)) ⟨c, Ioo_subset_Icc_self hcIoo, ?_⟩
    exact mul_pos hcIoo.1 (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hcne) (sq_nonneg _))
  rw [← mul_kelvinBer_deriv_kelvinBei_sub x] at hint_pos
  exact pos_of_mul_pos_right hint_pos hx.le

/-- Strict positivity `0 < (ber_0'(x))^2 + (bei_0'(x))^2` for `x > 0`. -/
theorem deriv_kelvinBer_sq_add_deriv_kelvinBei_sq_pos {x : ℝ} (hx : 0 < x) :
    0 < deriv (kelvinBer 0) x ^ 2 + deriv (kelvinBei 0) x ^ 2 := by
  have hnn : 0 ≤ deriv (kelvinBer 0) x ^ 2 + deriv (kelvinBei 0) x ^ 2 := by positivity
  refine lt_of_le_of_ne hnn ?_
  intro heq
  have hsum := heq.symm
  have hber : deriv (kelvinBer 0) x = 0 := by nlinarith [sq_nonneg (deriv (kelvinBei 0) x)]
  have hbei : deriv (kelvinBei 0) x = 0 := by nlinarith [sq_nonneg (deriv (kelvinBer 0) x)]
  have hpos := kelvinBer_mul_deriv_kelvinBei_sub_pos hx
  rw [hber, hbei, mul_zero, mul_zero, sub_self] at hpos
  exact hpos.false

/-- Skin-effect AC resistance ratio (impedance factor)
`(x / 2) * (ber_0(x) bei_0'(x) - bei_0(x) ber_0'(x)) / ((ber_0'(x))^2 + (bei_0'(x))^2)`. -/
def kelvinSkinFactor (x : ℝ) : ℝ :=
  (x / 2) * (kelvinBer 0 x * deriv (kelvinBei 0) x - kelvinBei 0 x * deriv (kelvinBer 0) x) /
    (deriv (kelvinBer 0) x ^ 2 + deriv (kelvinBei 0) x ^ 2)

/-- Unfolds `Real.kelvinSkinFactor` to its defining ratio. -/
theorem kelvinSkinFactor_def (x : ℝ) :
    kelvinSkinFactor x =
      (x / 2) * (kelvinBer 0 x * deriv (kelvinBei 0) x - kelvinBei 0 x * deriv (kelvinBer 0) x) /
        (deriv (kelvinBer 0) x ^ 2 + deriv (kelvinBei 0) x ^ 2) := by rfl

/-- Strict positivity `0 < Real.kelvinSkinFactor x` for `x > 0`. -/
theorem kelvinSkinFactor_pos {x : ℝ} (hx : 0 < x) : 0 < kelvinSkinFactor x := by
  rw [kelvinSkinFactor_def]
  exact div_pos
    (mul_pos (half_pos hx) (kelvinBer_mul_deriv_kelvinBei_sub_pos hx))
    (deriv_kelvinBer_sq_add_deriv_kelvinBei_sq_pos hx)

/-- Small-argument skin-effect limit: `Real.kelvinSkinFactor x → 1` as `x → 0⁺`. -/
theorem tendsto_kelvinSkinFactor_nhdsGT_zero :
    Tendsto kelvinSkinFactor (𝓝[>] 0) (𝓝 1) := by
  let I : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2)
  have hcont : Continuous fun t : ℝ ↦ t * (kelvinBer 0 t ^ 2 + kelvinBei 0 t ^ 2) := by
    fun_prop
  have hI_deriv (x : ℝ) : HasDerivAt I (x * (kelvinBer 0 x ^ 2 + kelvinBei 0 x ^ 2)) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x) (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
      hcont.continuousAt
  have hI_lim : Tendsto (fun x : ℝ ↦ I x / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT
      (Eventually.of_forall hI_deriv)
      (Eventually.of_forall fun x ↦ (hasDerivAt_pow 2 x).congr_deriv (by ring))
      (eventually_mem_nhdsWithin.mono fun x hx ↦ mul_ne_zero two_ne_zero (ne_of_gt hx))
      ?_ ?_ ?_
    · have hI0 : I 0 = 0 := intervalIntegral.integral_same
      simpa [hI0] using (hI_deriv 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · have hcont2 : Continuous fun x : ℝ ↦ (kelvinBer 0 x ^ 2 + kelvinBei 0 x ^ 2) / 2 := by
        fun_prop
      have hcont_rat : Tendsto (fun x : ℝ ↦ (kelvinBer 0 x ^ 2 + kelvinBei 0 x ^ 2) / 2)
          (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
        simpa [kelvinBer_zero_zero, kelvinBei_zero_zero] using
          (hcont2.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine hcont_rat.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
      field_simp [hx.ne']
  have hber_lim : Tendsto (fun x : ℝ ↦ deriv (kelvinBer 0) x / x) (𝓝[>] 0) (𝓝 0) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_deriv_kelvinBer_zero_at_zero
    have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hx ↦ ne_of_gt hx
    refine (hslope.mono_left (nhdsWithin_mono 0 hsub)).congr'
      (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    simp [slope_def_field, deriv_kelvinBer_zero_at_zero, div_eq_inv_mul]
  have hbei_lim : Tendsto (fun x : ℝ ↦ deriv (kelvinBei 0) x / x) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_deriv_kelvinBei_zero_at_zero
    have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hx ↦ ne_of_gt hx
    refine (hslope.mono_left (nhdsWithin_mono 0 hsub)).congr'
      (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    simp [slope_def_field, deriv_kelvinBei_zero_at_zero, div_eq_inv_mul]
  have hnum : Tendsto (fun x : ℝ ↦ I x / (2 * x ^ 2)) (𝓝[>] 0) (𝓝 (1 / 4 : ℝ)) := by
    have h := (hI_lim.div_const 2).congr
      (fun x ↦ by ring : ∀ x, I x / x ^ 2 / 2 = I x / (2 * x ^ 2))
    rwa [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] at h
  have hden : Tendsto (fun x : ℝ ↦
      (deriv (kelvinBer 0) x / x) ^ 2 + (deriv (kelvinBei 0) x / x) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 4 : ℝ)) := by
    have h := (hber_lim.pow 2).add (hbei_lim.pow 2)
    rwa [show (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h
  have hquo := hnum.div hden (by norm_num)
  rw [div_self (by norm_num)] at hquo
  refine hquo.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  simp only [Pi.div_apply]
  rw [kelvinSkinFactor_def]
  have hW : I x = x * (kelvinBer 0 x * deriv (kelvinBei 0) x -
      kelvinBei 0 x * deriv (kelvinBer 0) x) :=
    (mul_kelvinBer_deriv_kelvinBei_sub x).symm
  rw [hW]
  have hx0 : x ≠ 0 := hx.ne'
  field_simp [hx0]

end Real

end

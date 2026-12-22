module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter

/-!
# Bessel Functions of the First Kind, Integrals, and Jacobi–Anger Series

Complex and real analytic theory of Bessel functions of the first kind, extending Mathlib's
`Complex.besselJ` and `PaperLib.Analysis.RadonTransform.BesselZero` (`Real.besselJ` and
`Real.besselJZero`) with unconditional complex power-series expansions, real-complex compatibility
on `[0, ∞)` and integer orders, integer-order symmetries and `C^∞` smoothness, termwise derivatives
and Bessel's differential equation on `Complex.slitPlane` (and globally on `ℂ` and `ℝ` for integer
orders), spherical half-integer closed forms, Poisson's beta-weighted cosine integral and Gamma
bound, and the Laurent generating series, Jacobi–Anger expansion, Bessel's integral, uniform bound
`|J_n(x)| ≤ 1`, and Neumann's identity.

## Main declarations

* `Real.besselJ_eq_re`, `Real.ofReal_besselJ_of_nonneg`, `Real.ofReal_besselJ_of_pos`,
  `Real.ofReal_besselJ_intCast`, `Real.besselJ_neg_int`, `Real.besselJ_int_neg`,
  `Real.contDiff_besselJ_int`: real-part bridge `J_ν(x) = (Complex.besselJ ν x).re`, real-complex
  compatibility, integer-order reflection and parity, and global `C^∞` smoothness.
* `Complex.hasSum_besselJ`, `Complex.hasSum_besselJ_natCast`: power-series expansions of
  `Complex.besselJ` (complementing `Real.hasSum_besselJ` and `Real.hasSum_besselJ_natCast`).
* `Complex.hasDerivAt_cpow_neg_mul_besselJ`, `Complex.hasDerivAt_besselJ`,
  `Complex.deriv_besselJ_eq_sub_div`, `Complex.deriv_besselJ`, `Complex.hasDerivAt_besselJ_int`,
  `Real.hasDerivAt_besselJ`, `Real.deriv_besselJ_eq_sub_div`, `Real.deriv_besselJ`: derivatives and
  contiguous recurrences.
* `Complex.sq_mul_deriv_deriv_besselJ_add`, `Complex.sq_mul_deriv_deriv_besselJ_int_add`,
  `Real.sq_mul_deriv_deriv_besselJ_add`, `Real.sq_mul_deriv_deriv_besselJ_int_add`: Bessel's
  differential equation on `Complex.slitPlane`, `ℂ`, `(0, ∞)`, and `ℝ`.
* `Real.besselJ_neg_one_half`, `Real.besselJ_one_half`: spherical half-integer closed forms.
* `Real.besselJ_eq_poisson_integral`, `Real.abs_besselJ_le_div_Gamma`: Poisson's integral
  representation and Gamma upper bound.
* `Complex.hasSum_besselJ_mul_zpow`, `Complex.hasSum_jacobiAnger`,
  `Complex.summable_besselJ_int_norm`, `Complex.besselJ_int_eq_integral`,
  `Real.besselJ_int_eq_integral`, `Real.abs_besselJ_int_le_one`,
  `Complex.hasSum_besselJ_sq`, `Real.hasSum_besselJ_sq`: Laurent generating function, Jacobi–Anger
  series, absolute summability, Bessel's integral, uniform bound, and Neumann's identity.

## References

* R. B. Paris, *On some F\'ejer-type trigonometric sums*, arXiv:2012.01423 (2020) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

/-! ### Complex power series and termwise derivatives for `Complex.besselJ` -/

namespace Complex

/-- Power-series representation of `Complex.besselJ ν z`. -/
theorem hasSum_besselJ (ν z : ℂ) :
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * (z / 2) ^ (2 * (j : ℂ) + ν) /
      (j.factorial * Gamma (j + ν + 1))) (besselJ ν z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [besselJ_zero]
    split_ifs with hν
    · subst hν
      convert hasSum_ite_eq 0 (1 : ℂ) using 1
      ext j; rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; simp [hj.ne']]
    · refine hasSum_zero.congr_fun fun j ↦ ?_
      rw [zero_div]
      by_cases h : 2 * (j : ℂ) + ν = 0
      · have hj : (j : ℂ) + ν + 1 = -((j - 1 : ℕ) : ℂ) := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd (by simpa using h) hν
          · have hj1 : 1 ≤ j := hj; push_cast [hj1]; linear_combination h
        rw [hj, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      · rw [zero_cpow h, mul_zero, zero_div]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [besselJ_def]
  refine ((hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) (-(z / 2) ^ 2)).mul_left
    ((z / 2) ^ ν)).congr_fun fun j ↦ ?_
  have hcast : 2 * (j : ℂ) + ν = ν + ((2 * j : ℕ) : ℂ) := by push_cast; ring
  rw [hcast, cpow_add _ _ hz2, cpow_natCast, pow_mul,
    show (-(z / 2) ^ 2) ^ j = (-1 : ℂ) ^ j * ((z / 2) ^ 2) ^ j by
      rw [show -(z / 2) ^ 2 = (-1 : ℂ) * (z / 2) ^ 2 by ring, mul_pow],
    regularizedHGFunCoeff_zero_singleton, show (j : ℂ) + ν + 1 = ν + 1 + j by ring]
  ring

/-- Factorial power-series representation of `Complex.besselJ n z` for `n : ℕ`. -/
theorem hasSum_besselJ_natCast (n : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * (z / 2) ^ (2 * j + n) /
      (j.factorial * (j + n).factorial)) (besselJ n z) := by
  refine (hasSum_besselJ (n : ℂ) z).congr_fun fun j ↦ ?_
  have hcast : ((2 * j + n : ℕ) : ℂ) = 2 * (j : ℂ) + n := by push_cast; ring
  have hgam : Gamma ((j : ℂ) + n + 1) = ((j + n).factorial : ℂ) := by
    rw [show (j : ℂ) + n + 1 = ((j + n : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  rw [← hcast, cpow_natCast, hgam]

/-- Derivative of `(z / 2)^(-ν) J_ν(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_cpow_neg_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ (w / 2) ^ (-ν) * besselJ ν w)
      (-(z / 2) ^ (-ν) * besselJ (ν + 1) z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hq : HasDerivAt (fun w : ℂ ↦ -(w / 2) ^ 2) (-(z / 2)) z :=
    (((hasDerivAt_id' z).div_const 2).pow 2).neg.congr_deriv (by ring)
  have hF := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (-(z / 2) ^ 2)).comp z hq
  have hev : (regularizedHGFun 0 {ν + 1} ∘ fun w : ℂ ↦ -(w / 2) ^ 2) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (w / 2) ^ (-ν) * besselJ ν w := by
    filter_upwards [eventually_ne_nhds hz0] with w hw
    have hw2 : w / 2 ≠ 0 := div_ne_zero hw two_ne_zero
    dsimp only [Function.comp_apply]
    rw [besselJ_def, ← mul_assoc, ← cpow_add _ _ hw2, neg_add_cancel, cpow_zero, one_mul]
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [besselJ_def, show -(z / 2) ^ (-ν) * ((z / 2) ^ (ν + 1) *
      regularizedHGFun 0 {ν + 1 + 1} (-(z / 2) ^ 2)) =
    -((z / 2) ^ (-ν) * (z / 2) ^ (ν + 1)) * regularizedHGFun 0 {ν + 1 + 1} (-(z / 2) ^ 2) by ring,
    ← cpow_add _ _ hz2, show -ν + (ν + 1) = 1 by ring, cpow_one]
  ring

/-- Derivative `J_ν'(z) = (ν / z) J_ν(z) - J_{ν + 1}(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (ν / z * besselJ ν z - besselJ (ν + 1) z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hpow := ((hasDerivAt_id' z).div_const (2 : ℂ)).cpow_const (c := ν)
    (by simpa [slitPlane] using hz)
  have hq : HasDerivAt (fun w : ℂ ↦ -(w / 2) ^ 2) (-(z / 2)) z :=
    (((hasDerivAt_id' z).div_const 2).pow 2).neg.congr_deriv (by ring)
  have hF := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (-(z / 2) ^ 2)).comp z hq
  refine ((hpow.mul hF).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [besselJ_def])).congr_deriv ?_
  have hp1 : (z / 2) ^ (ν - 1) * (1 / 2) = z⁻¹ * (z / 2) ^ ν := by
    have h1 : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by ring, cpow_add _ _ hz2, cpow_one]
    rw [h1]; field_simp [hz0]
  have hp2 : (z / 2) ^ ν * (z / 2) = (z / 2) ^ (ν + 1) := by rw [cpow_add _ _ hz2, cpow_one]
  simp only [Function.comp_apply, one_div] at hp1 ⊢
  rw [besselJ_def]; dsimp only
  linear_combination ν * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) * hp1 -
    regularizedHGFun 0 {ν + 1 + 1} (-(z / 2) ^ 2) * hp2

/-- Symmetric derivative `J_ν'(z) = (J_{ν - 1}(z) - J_{ν + 1}(z)) / 2` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselJ_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) ((besselJ (ν - 1) z - besselJ (ν + 1) z) / 2) z := by
  refine (hasDerivAt_besselJ ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]; linear_combination two_mul_self_mul_besselJ ν z

/-- Formula `deriv (Complex.besselJ ν) z = ν / z * J_ν(z) - J_{ν + 1}(z)` on `Complex.slitPlane`. -/
theorem deriv_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = ν / z * besselJ ν z - besselJ (ν + 1) z :=
  (hasDerivAt_besselJ ν hz).deriv

/-- Formula `deriv (Complex.besselJ ν) z = (J_{ν - 1}(z) - J_{ν + 1}(z)) / 2` on `slitPlane`. -/
theorem deriv_besselJ_eq_sub_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = (besselJ (ν - 1) z - besselJ (ν + 1) z) / 2 :=
  (hasDerivAt_besselJ_div ν hz).deriv

/-- For `n : ℤ`, `Complex.besselJ n` has derivative `(J_{n - 1}(z) - J_{n + 1}(z)) / 2` on `ℂ`. -/
theorem hasDerivAt_besselJ_int (n : ℤ) (z : ℂ) :
    HasDerivAt (besselJ n) ((besselJ ((n : ℂ) - 1) z - besselJ ((n : ℂ) + 1) z) / 2) z := by
  refine (analyticAt_besselJ_int n z).differentiableAt.hasDerivAt.congr_deriv ?_
  rw [← two_mul_deriv_besselJ_int n z]; ring

/-- Symmetric derivative formula for `Complex.besselJ n` (`n : ℤ`) at every `z : ℂ`. -/
theorem deriv_besselJ_int_eq_sub_div (n : ℤ) (z : ℂ) :
    deriv (besselJ n) z = (besselJ ((n : ℂ) - 1) z - besselJ ((n : ℂ) + 1) z) / 2 :=
  (hasDerivAt_besselJ_int n z).deriv

/-- Order-raising derivative formula for `Complex.besselJ n` (`n : ℤ`) at `z ≠ 0`. -/
theorem deriv_besselJ_int (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    deriv (besselJ n) z = n / z * besselJ n z - besselJ ((n : ℂ) + 1) z := by
  rw [deriv_besselJ_int_eq_sub_div]
  field_simp [hz]; linear_combination -two_mul_self_mul_besselJ (n : ℂ) z

/-- **Bessel's differential equation** for `Complex.besselJ ν` on `Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_besselJ_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselJ ν)) z + z * deriv (besselJ ν) z +
      (z ^ 2 - ν ^ 2) * besselJ ν z = 0 := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 z] fun w ↦ (besselJ (ν - 1) w - besselJ (ν + 1) w) / 2 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using deriv_besselJ_eq_sub_div ν hw
  have hd2 := (((hasDerivAt_besselJ_div (ν - 1) hz).sub
    (hasDerivAt_besselJ_div (ν + 1) hz)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_besselJ ν z
  have hm := two_mul_self_mul_besselJ (ν - 1) z
  have hp := two_mul_self_mul_besselJ (ν + 1) z
  rw [hd2.deriv, deriv_besselJ_eq_sub_div ν hz]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -z / 4 * hm - z / 4 * hp - ν / 2 * h0

/-- **Bessel's differential equation** for integer order `n : ℤ` at every `z : ℂ`. -/
theorem sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) (z : ℂ) :
    z ^ 2 * deriv (deriv (besselJ n)) z + z * deriv (besselJ n) z +
      (z ^ 2 - (n : ℂ) ^ 2) * besselJ n z = 0 := by
  have hm_cast : (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) := by push_cast; ring
  have hp_cast : (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) := by push_cast; ring
  have hfun : deriv (besselJ n) = fun w ↦
      (besselJ ((n - 1 : ℤ) : ℂ) w - besselJ ((n + 1 : ℤ) : ℂ) w) / 2 := by
    ext w; rw [deriv_besselJ_int_eq_sub_div, hm_cast, hp_cast]
  have hd2 : HasDerivAt (deriv (besselJ n))
      (((besselJ (((n - 1 : ℤ) : ℂ) - 1) z - besselJ (((n - 1 : ℤ) : ℂ) + 1) z) / 2 -
        (besselJ (((n + 1 : ℤ) : ℂ) - 1) z - besselJ (((n + 1 : ℤ) : ℂ) + 1) z) / 2) / 2) z := by
    rw [hfun]
    exact ((hasDerivAt_besselJ_int (n - 1) z).sub (hasDerivAt_besselJ_int (n + 1) z)).div_const 2
  have h0 := two_mul_self_mul_besselJ (n : ℂ) z
  have hm := two_mul_self_mul_besselJ ((n : ℂ) - 1) z
  have hp := two_mul_self_mul_besselJ ((n : ℂ) + 1) z
  rw [hd2.deriv, deriv_besselJ_int_eq_sub_div n z, ← hm_cast, ← hp_cast]
  rw [show (n : ℂ) - 1 + 1 = n by ring] at hm ⊢
  rw [show (n : ℂ) + 1 - 1 = n by ring] at hp ⊢
  linear_combination -z / 4 * hm - z / 4 * hp - (n : ℂ) / 2 * h0

end Complex

/-! ### Real Bessel function `Real.besselJ`, series, symmetries, derivatives, and ODE -/

namespace Real

/-- Real-part bridge `J_ν(x) = (Complex.besselJ ν x).re`. -/
theorem besselJ_eq_re (ν x : ℝ) : besselJ ν x = (Complex.besselJ ν x).re := by
  rw [besselJ_def, Complex.besselJ_def]

/-- For `0 ≤ x`, `(Real.besselJ ν x : ℂ) = Complex.besselJ ν x`. -/
theorem ofReal_besselJ_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (besselJ ν x : ℂ) = Complex.besselJ ν x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · by_cases h : ν = 0 <;> simp [h, Complex.besselJ_zero]
  have hx2 : 0 ≤ x / 2 := by positivity
  have hF_im := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) (-(x / 2) ^ 2)
  rw [besselJ_eq_rpow_mul, Complex.besselJ_def, Complex.ofReal_mul, Complex.ofReal_cpow hx2]
  push_cast at hF_im ⊢; congr 1; exact Complex.ext rfl hF_im.symm

/-- For `0 < x`, `(Real.besselJ ν x : ℂ) = Complex.besselJ ν x`. -/
theorem ofReal_besselJ_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (besselJ ν x : ℂ) = Complex.besselJ ν x :=
  ofReal_besselJ_of_nonneg ν hx.le

/-- For `n : ℤ` and every `x : ℝ`, `(Real.besselJ n x : ℂ) = Complex.besselJ n x`. -/
theorem ofReal_besselJ_intCast (n : ℤ) (x : ℝ) :
    (besselJ n x : ℂ) = Complex.besselJ n x := by
  have hF_im := Complex.regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) + 1) (-(x / 2) ^ 2)
  have him : (Complex.besselJ (n : ℂ) (x : ℂ)).im = 0 := by
    rw [Complex.besselJ_def]; dsimp only; rw [Complex.cpow_intCast]
    have hzpow : (((x : ℂ) / 2) ^ n).im = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_zpow]
      exact Complex.ofReal_im _
    push_cast at hF_im; rw [Complex.mul_im, hF_im, hzpow, mul_zero, zero_mul, add_zero]
  exact Complex.ext (by simp [besselJ_eq_re]) him.symm

/-- Integer-order reflection `J_{-n}(x) = (-1)^n J_n(x)` for `n : ℤ` and `x : ℝ`. -/
theorem besselJ_neg_int (n : ℤ) (x : ℝ) :
    besselJ (-n : ℤ) x = (-1 : ℝ) ^ n * besselJ n x := by
  have h := congrArg Complex.re (Complex.besselJ_neg_int n (x : ℂ))
  rw [← ofReal_besselJ_intCast, show (-1 : ℂ) ^ n * (besselJ n x : ℂ) =
    (((-1 : ℝ) ^ n * besselJ n x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h
  simpa [besselJ_eq_re] using h

/-- Integer-order parity `J_n(-x) = (-1)^n J_n(x)` for `n : ℤ` and `x : ℝ`. -/
theorem besselJ_int_neg (n : ℤ) (x : ℝ) :
    besselJ n (-x) = (-1 : ℝ) ^ n * besselJ n x := by
  have h := congrArg Complex.re (Complex.besselJ_int_neg n (x : ℂ))
  rw [← ofReal_besselJ_intCast, show (-1 : ℂ) ^ n * (besselJ n x : ℂ) =
    (((-1 : ℝ) ^ n * besselJ n x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h
  simpa [besselJ_eq_re] using h

/-- For `n : ℤ`, `Real.besselJ n` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_besselJ_int (n : ℤ) : ContDiff ℝ ∞ (besselJ n) := by
  have heq : besselJ n = fun x : ℝ ↦
      Complex.reCLM (Complex.besselJ (n : ℂ) (Complex.ofRealCLM x)) :=
    funext fun x ↦ by simp [besselJ_eq_re]
  rw [heq]
  exact Complex.reCLM.contDiff.comp
    (((Complex.analyticOnNhd_besselJ_int n).contDiff.restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)

/-- For `n : ℤ`, `Real.besselJ n` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_besselJ_int (n : ℤ) : Continuous (besselJ n) :=
  (contDiff_besselJ_int n).continuous

/-- Contiguous recurrence `2 ν J_ν(x) = x J_{ν - 1}(x) + x J_{ν + 1}(x)` for `ν, x : ℝ`. -/
theorem two_mul_self_mul_besselJ (ν x : ℝ) :
    2 * ν * besselJ ν x = x * besselJ (ν - 1) x + x * besselJ (ν + 1) x := by
  have h := congrArg Complex.re (Complex.two_mul_self_mul_besselJ (ν : ℂ) (x : ℂ))
  have hsub : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; ring
  have hadd : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, hadd, show (2 : ℂ) * (ν : ℂ) = ((2 * ν : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  rwa [← besselJ_eq_re, ← besselJ_eq_re, ← besselJ_eq_re] at h

/-- Symmetric derivative `J_ν'(x) = (J_{ν - 1}(x) - J_{ν + 1}(x)) / 2` for `0 < x`. -/
theorem hasDerivAt_besselJ_div (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ ν) ((besselJ (ν - 1) x - besselJ (ν + 1) x) / 2) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_besselJ_div (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal
  have hsub : (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) := by push_cast; ring
  have hadd : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; ring
  refine (hc.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (besselJ_eq_re ν y).symm)).congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  rw [hsub, hadd, Complex.div_ofNat_re, Complex.sub_re, ← besselJ_eq_re, ← besselJ_eq_re]

/-- Order-raising derivative `J_ν'(x) = (ν / x) J_ν(x) - J_{ν + 1}(x)` for `0 < x`. -/
theorem hasDerivAt_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ ν) (ν / x * besselJ ν x - besselJ (ν + 1) x) x := by
  refine (hasDerivAt_besselJ_div ν hx).congr_deriv ?_
  field_simp [hx.ne']; linear_combination -two_mul_self_mul_besselJ ν x

/-- Derivative of `(x / 2)^(-ν) J_ν(x)` on `(0, ∞)`. -/
theorem hasDerivAt_rpow_neg_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ (y / 2) ^ (-ν) * besselJ ν y)
      (-(x / 2) ^ (-ν) * besselJ (ν + 1) x) x := by
  have hx2 : x / 2 ≠ 0 := (half_pos hx).ne'
  convert (((hasDerivAt_id' x).div_const 2).rpow_const (p := -ν) (Or.inl hx2)).mul
    (hasDerivAt_besselJ ν hx) using 1
  rw [rpow_sub_one hx2]; field_simp [hx.ne', hx2]; ring

/-- Formula `deriv (Real.besselJ ν) x = (J_{ν - 1}(x) - J_{ν + 1}(x)) / 2` for `0 < x`. -/
theorem deriv_besselJ_eq_sub_div (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselJ ν) x = (besselJ (ν - 1) x - besselJ (ν + 1) x) / 2 :=
  (hasDerivAt_besselJ_div ν hx).deriv

/-- Formula `deriv (Real.besselJ ν) x = (ν / x) J_ν(x) - J_{ν + 1}(x)` for `0 < x`. -/
theorem deriv_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselJ ν) x = ν / x * besselJ ν x - besselJ (ν + 1) x :=
  (hasDerivAt_besselJ ν hx).deriv

/-- For `n : ℤ` and `x : ℝ`, `Real.besselJ n` has derivative `(J_{n - 1}(x) - J_{n + 1}(x)) / 2`. -/
theorem hasDerivAt_besselJ_int (n : ℤ) (x : ℝ) :
    HasDerivAt (besselJ n) ((besselJ ((n : ℝ) - 1) x - besselJ ((n : ℝ) + 1) x) / 2) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_besselJ_int n (x : ℂ)).comp_ofReal
  have hsub : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hadd : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  refine (hc.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [besselJ_eq_re])).congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  rw [hsub, hadd, Complex.div_ofNat_re, Complex.sub_re, ← besselJ_eq_re, ← besselJ_eq_re]

/-- Symmetric derivative formula for `Real.besselJ n` (`n : ℤ`) at every `x : ℝ`. -/
theorem deriv_besselJ_int_eq_sub_div (n : ℤ) (x : ℝ) :
    deriv (besselJ n) x = (besselJ ((n : ℝ) - 1) x - besselJ ((n : ℝ) + 1) x) / 2 :=
  (hasDerivAt_besselJ_int n x).deriv

/-- Order-raising derivative formula for `Real.besselJ n` (`n : ℤ`) at `x ≠ 0`. -/
theorem deriv_besselJ_int (n : ℤ) {x : ℝ} (hx : x ≠ 0) :
    deriv (besselJ n) x = n / x * besselJ n x - besselJ ((n : ℝ) + 1) x := by
  rw [deriv_besselJ_int_eq_sub_div]
  field_simp [hx]; linear_combination -two_mul_self_mul_besselJ (n : ℝ) x

/-- **Bessel's differential equation** for `Real.besselJ ν` on `(0, ∞)`. -/
theorem sq_mul_deriv_deriv_besselJ_add (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselJ ν)) x + x * deriv (besselJ ν) x +
      (x ^ 2 - ν ^ 2) * besselJ ν x = 0 := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 x] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselJ_eq_sub_div ν hy
  have hd2 := (((hasDerivAt_besselJ_div (ν - 1) hx).sub
    (hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_besselJ ν x
  have hm := two_mul_self_mul_besselJ (ν - 1) x
  have hp := two_mul_self_mul_besselJ (ν + 1) x
  rw [hd2.deriv, deriv_besselJ_eq_sub_div ν hx]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -x / 4 * hm - x / 4 * hp - ν / 2 * h0

/-- **Bessel's differential equation** for integer order `n : ℤ` at every `x : ℝ`. -/
theorem sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) (x : ℝ) :
    x ^ 2 * deriv (deriv (besselJ n)) x + x * deriv (besselJ n) x +
      (x ^ 2 - (n : ℝ) ^ 2) * besselJ n x = 0 := by
  have hm_cast : (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) := by push_cast; ring
  have hp_cast : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
  have hfun : deriv (besselJ n) = fun y ↦
      (besselJ ((n - 1 : ℤ) : ℝ) y - besselJ ((n + 1 : ℤ) : ℝ) y) / 2 := by
    ext y; rw [deriv_besselJ_int_eq_sub_div, hm_cast, hp_cast]
  have hd2 : HasDerivAt (deriv (besselJ n))
      (((besselJ (((n - 1 : ℤ) : ℝ) - 1) x - besselJ (((n - 1 : ℤ) : ℝ) + 1) x) / 2 -
        (besselJ (((n + 1 : ℤ) : ℝ) - 1) x - besselJ (((n + 1 : ℤ) : ℝ) + 1) x) / 2) / 2) x := by
    rw [hfun]
    exact ((hasDerivAt_besselJ_int (n - 1) x).sub (hasDerivAt_besselJ_int (n + 1) x)).div_const 2
  have h0 := two_mul_self_mul_besselJ (n : ℝ) x
  have hm := two_mul_self_mul_besselJ ((n : ℝ) - 1) x
  have hp := two_mul_self_mul_besselJ ((n : ℝ) + 1) x
  rw [hd2.deriv, deriv_besselJ_int_eq_sub_div n x, ← hm_cast, ← hp_cast]
  rw [show (n : ℝ) - 1 + 1 = n by ring] at hm ⊢
  rw [show (n : ℝ) + 1 - 1 = n by ring] at hp ⊢
  linear_combination -x / 4 * hm - x / 4 * hp - (n : ℝ) / 2 * h0

/-! ### Spherical half-integer closed forms -/

/-- Spherical closed form `J_{-1/2}(x) = √(2 / (π x)) cos x` for `0 < x`. -/
theorem besselJ_neg_one_half {x : ℝ} (hx : 0 < x) :
    besselJ (-1 / 2) x = sqrt (2 / (π * x)) * cos x := by
  have hx2 : 0 < x / 2 := half_pos hx
  refine (hasSum_besselJ (-1 / 2) x).unique ?_
  refine ((hasSum_cos x).mul_left (sqrt (2 / (π * x)))).congr_fun fun j ↦ ?_
  have hpow : (x / 2) ^ (2 * (j : ℝ) + -1 / 2) = sqrt (2 / x) * (x ^ (2 * j) / 4 ^ j) := by
    have hcast : 2 * (j : ℝ) + -1 / 2 = (-1 / 2 : ℝ) + ((2 * j : ℕ) : ℝ) := by push_cast; ring
    have hbase : (x / 2) ^ (-1 / 2 : ℝ) = sqrt (2 / x) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg hx2.le, ← sqrt_eq_rpow,
        ← sqrt_inv, inv_div]
    rw [hcast, rpow_add hx2, rpow_natCast, hbase, div_pow, pow_mul 2,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hsqrt : sqrt (2 / (π * x)) = sqrt (2 / x) / sqrt π := by
    rw [show 2 / (π * x) = (2 / x) / π by ring, sqrt_div (by positivity)]
  rw [hpow, show (j : ℝ) + -1 / 2 + 1 = (j : ℝ) + 1 / 2 by ring, hsqrt,
    Gamma_nat_add_half_eq_factorial j]
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  have h2jf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hjf, h4, h2jf]

/-- Spherical closed form `J_{1/2}(x) = √(2 / (π x)) sin x` for `0 < x`. -/
theorem besselJ_one_half {x : ℝ} (hx : 0 < x) :
    besselJ (1 / 2) x = sqrt (2 / (π * x)) * sin x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ (1 / 2 : ℝ) * besselJ (-1 / 2) y)
      (-(x / 2) ^ (1 / 2 : ℝ) * besselJ (1 / 2) x) x := by
    have h := hasDerivAt_rpow_neg_mul_besselJ (-1 / 2) hx
    rwa [show -(-1 / 2 : ℝ) = 1 / 2 by ring, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h
  have hd2 : HasDerivAt (fun y : ℝ ↦ (sqrt π)⁻¹ * cos y) ((sqrt π)⁻¹ * (-sin x)) x :=
    (hasDerivAt_cos x).const_mul (sqrt π)⁻¹
  have hev : (fun y : ℝ ↦ (sqrt π)⁻¹ * cos y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (y / 2) ^ (1 / 2 : ℝ) * besselJ (-1 / 2) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [besselJ_neg_one_half hy, ← sqrt_eq_rpow, ← mul_assoc,
      ← sqrt_mul (by positivity : 0 ≤ y / 2),
      show y / 2 * (2 / (π * y)) = π⁻¹ by field_simp [hy.ne'], sqrt_inv]
  have heq := (hd2.congr_of_eventuallyEq hev.symm).unique hd1
  have hxpos : 0 < sqrt (x / 2) := sqrt_pos.mpr (half_pos hx)
  rw [← sqrt_eq_rpow] at heq
  refine mul_left_cancel₀ hxpos.ne' ?_
  have hrhs : sqrt (x / 2) * (sqrt (2 / (π * x)) * sin x) = (sqrt π)⁻¹ * sin x := by
    rw [← mul_assoc, ← sqrt_mul (by positivity : 0 ≤ x / 2),
      show x / 2 * (2 / (π * x)) = π⁻¹ by field_simp [hx.ne'], sqrt_inv]
  linarith

/-! ### Poisson's integral representation and Gamma upper bound -/

private lemma integrableOn_one_sub_sq_rpow {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1 / 2) (by linarith)
  rwa [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at h

private lemma integral_pow_even_mul_one_sub_sq_rpow (j : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    ∫ t in (-1 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2) =
      Gamma ((j : ℝ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma ((j : ℝ) + ν + 1) := by
  have ha : 0 < (j : ℝ) + 1 / 2 := by positivity
  have hb : 0 < ν + 1 / 2 := by linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨sqrt u, ⟨sqrt_pos.mpr hu0, ?_⟩, sq_sqrt hu0.le⟩⟩
    rw [← sqrt_one]; exact sqrt_lt_sqrt hu0.le hu1
  have hsq_inj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hsq_inj
    (fun u : ℝ ↦ u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (ν + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1)) fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow : t * (t ^ 2) ^ ((j : ℝ) - 1 / 2) = t ^ (2 * j) := by
      rw [← rpow_two, ← rpow_mul ht0.le]
      nth_rw 1 [← rpow_one t]
      rw [← rpow_add ht0, show 1 + 2 * ((j : ℝ) - 1 / 2) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
        rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring,
      show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    linear_combination 2 * (1 - t ^ 2) ^ (ν - 1 / 2) * hpow
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 / 2 - 1) =
      ProbabilityTheory.beta ((j : ℝ) + 1 / 2) (ν + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [hbeta, hcongr] at hsub
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2)
  have hw := integrableOn_one_sub_sq_rpow hν
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 ?_
    refine hw.mono' ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (2 * j)).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1t]
    exact mul_le_of_le_one_left h1t (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have hIL : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hIR : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul, ← hsub,
    ProbabilityTheory.beta, show (j : ℝ) + 1 / 2 + (ν + 1 / 2) = (j : ℝ) + ν + 1 by ring]

/-- Interval integrability of the Poisson integrand on `[-1, 1]` for `-1 / 2 < ν`. -/
theorem intervalIntegrable_poissonBesselJ {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t)) volume (-1) 1 :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (integrableOn_one_sub_sq_rpow hν)).mul_continuousOn (by fun_prop)

/-- **Poisson's integral representation** for `-1 / 2 < ν` and `0 < x`:
`J_ν(x) = (x / 2)^ν / (√π Γ(ν + 1/2)) ∫_{-1}^1 (1 - t^2)^(ν - 1/2) cos(x t) dt`. -/
theorem besselJ_eq_poisson_integral {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    besselJ ν x = (x / 2) ^ ν / (sqrt π * Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t) := by
  have hw_ioc : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) (Ioc (-1) 1) :=
    (integrableOn_one_sub_sq_rpow hν).congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → ℝ := fun j t ↦
    ((-1 : ℝ) ^ j * (x * t) ^ (2 * j) / (2 * j).factorial) * (1 - t ^ 2) ^ (ν - 1 / 2)
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    (x ^ (2 * j) / (2 * j).factorial) * (1 - t ^ 2) ^ (ν - 1 / 2)
  have hsum_x : Summable (fun j : ℕ ↦ x ^ (2 * j) / (2 * j).factorial) :=
    (summable_pow_div_factorial x).comp_injective (mul_right_injective₀ two_ne_zero)
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      (-1 : ℝ) ^ j * (x * t) ^ (2 * j) / (2 * j).factorial).aestronglyMeasurable).mul
      hw_ioc.aestronglyMeasurable
  have hF_le (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F j t‖ ≤ bound j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have hxt : (|x| * |t|) ^ (2 * j) ≤ x ^ (2 * j) := by
      rw [mul_pow, abs_of_pos hx]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2⟩))
    simp only [F, bound, norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast, abs_of_nonneg h1t]
    gcongr
  have hbound_int : Integrable (fun t ↦ ∑' j, bound j t) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [show (fun t ↦ ∑' j, bound j t) =
      fun t ↦ (∑' j : ℕ, x ^ (2 * j) / (2 * j).factorial) * (1 - t ^ 2) ^ (ν - 1 / 2) from
      funext fun _ ↦ tsum_mul_right]
    exact hw_ioc.const_mul _
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun j ↦ F j t) ((1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t)) :=
    Eventually.of_forall fun t ↦ by
      simpa [F, mul_comm] using (hasSum_cos (x * t)).mul_left ((1 - t ^ 2) ^ (ν - 1 / 2))
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun t ↦ hsum_x.mul_right _) hbound_int hlim).mul_left
    ((x / 2) ^ ν / (sqrt π * Gamma (ν + 1 / 2)))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  refine (hasSum_besselJ ν x).unique (hdom.congr_fun fun j ↦ ?_)
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hFj : F j = fun t : ℝ ↦ ((-1 : ℝ) ^ j * x ^ (2 * j) / (2 * j).factorial) *
      (t ^ (2 * j) * (1 - t ^ 2) ^ (ν - 1 / 2)) := by ext t; dsimp [F]; rw [mul_pow]; ring
  rw [hFj, intervalIntegral.integral_const_mul, integral_pow_even_mul_one_sub_sq_rpow j hν]
  have hpow : (x / 2) ^ (2 * (j : ℝ) + ν) = (x / 2) ^ ν * (x ^ (2 * j) / 4 ^ j) := by
    rw [show 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      rpow_add (half_pos hx), rpow_natCast, div_pow, pow_mul 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [hpow, Gamma_nat_add_half_eq_factorial j]
  set Gν := Gamma (ν + 1 / 2)
  set Gjν := Gamma ((j : ℝ) + ν + 1)
  have hGν : Gν ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hGjν : Gjν ≠ 0 := (Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2jf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hpi, hGν, hGjν, hjf, h2jf, h4]

/-- Gamma upper bound `|J_ν(x)| ≤ (x / 2)^ν / Γ(ν + 1)` for `-1 / 2 < ν` and `0 < x`. -/
theorem abs_besselJ_le_div_Gamma {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    |besselJ ν x| ≤ (x / 2) ^ ν / Gamma (ν + 1) := by
  have hw : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (integrableOn_one_sub_sq_rpow hν)
  have hpref : 0 ≤ (x / 2) ^ ν / (sqrt π * Gamma (ν + 1 / 2)) :=
    div_nonneg (rpow_nonneg (half_pos hx).le ν)
      (mul_nonneg (sqrt_nonneg π) (Gamma_pos_of_pos (by linarith)).le)
  have hint_le : |∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t)| ≤
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) :=
    (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_poissonBesselJ hν x).abs hw fun t ht ↦ by
          have h1t : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
          rw [abs_mul, abs_of_nonneg h1t]
          exact mul_le_of_le_one_right h1t (abs_cos_le_one (x * t)))
  have hval := integral_pow_even_mul_one_sub_sq_rpow 0 hν
  simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add, Gamma_one_half_eq] at hval
  set Gν := Gamma (ν + 1 / 2)
  have hGν : Gν ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  rw [besselJ_eq_poisson_integral hν hx, abs_mul, abs_of_nonneg hpref]
  calc (x / 2) ^ ν / (sqrt π * Gν) *
        |∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * cos (x * t)|
      ≤ (x / 2) ^ ν / (sqrt π * Gν) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := by gcongr
    _ = (x / 2) ^ ν / Gamma (ν + 1) := by rw [hval]; field_simp [hpi, hGν]

end Real

/-! ### Laurent generating function, Jacobi–Anger series, Bessel's integral, and Neumann's sum -/

namespace Complex

private lemma laurent_term_eq (z : ℂ) {t : ℂ} (ht : t ≠ 0) (k j : ℕ) :
    ((z * t / 2) ^ k / k.factorial) * ((-z / (2 * t)) ^ j / j.factorial) =
      ((-1 : ℂ) ^ j * (z / 2) ^ (k + j) / (k.factorial * j.factorial)) * t ^ ((k : ℤ) - j) := by
  have hpow : (z * t / 2) ^ k * (-z / (2 * t)) ^ j =
      (-1 : ℂ) ^ j * (z / 2) ^ (k + j) * t ^ ((k : ℤ) - j) := by
    rw [show z * t / 2 = (z / 2) * t by ring,
      show -z / (2 * t) = (-1 : ℂ) * (z / 2) * t⁻¹ by field_simp [ht],
      mul_pow, mul_pow, mul_pow, inv_pow, zpow_sub₀ ht, zpow_natCast, zpow_natCast, pow_add,
      div_eq_mul_inv]
    ring
  rw [div_mul_div_comm, hpow, mul_div_right_comm]

/-- **Laurent generating function**: for `z : ℂ` and `t ≠ 0`,
`∑_{n ∈ ℤ} J_n(z) t^n = exp(z / 2 * (t - t⁻¹))`. -/
theorem hasSum_besselJ_mul_zpow (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℤ ↦ besselJ n z * t ^ n) (exp (z / 2 * (t - t⁻¹))) := by
  let a : ℕ → ℂ := fun k ↦ (z * t / 2) ^ k / k.factorial
  let b : ℕ → ℂ := fun j ↦ (-z / (2 * t)) ^ j / j.factorial
  have ha : HasSum a (exp (z * t / 2)) := by
    simpa [a, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * t / 2)
  have hb : HasSum b (exp (-z / (2 * t))) := by
    simpa [b, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-z / (2 * t))
  have ha_norm : Summable fun k ↦ ‖a k‖ :=
    (Real.summable_pow_div_factorial ‖z * t / 2‖).congr fun k ↦ by simp [a, norm_pow]
  have hb_norm : Summable fun j ↦ ‖b j‖ :=
    (Real.summable_pow_div_factorial ‖-z / (2 * t)‖).congr fun j ↦ by simp [b, norm_pow]
  have hprod : HasSum (fun p : ℕ × ℕ ↦ a p.1 * b p.2) (exp (z / 2 * (t - t⁻¹))) := by
    convert ha.mul hb (summable_mul_of_summable_norm ha_norm hb_norm) using 1
    rw [← exp_add]; congr 1; field_simp [ht]; ring
  let fib : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - p.2
  have hsigma := ((Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hprod)
  refine hsigma.sigma fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg n
  rcases hm with rfl | rfl
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = (m : ℤ)} :=
      { toFun := fun j ↦ ⟨(j + m, j), by dsimp [fib]; omega⟩
        invFun := fun p ↦ p.val.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨k, j⟩, hkj⟩ ↦ Subtype.ext <| Prod.ext
          (by have hk : (k : ℤ) - j = m := hkj; dsimp; omega) rfl }
    rw [← e.hasSum_iff]
    refine ((hasSum_besselJ_natCast m z).mul_right (t ^ (m : ℤ))).congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    dsimp [e, a, b]
    rw [laurent_term_eq z ht, show j + m + j = 2 * j + m by omega,
      show ((j + m : ℕ) : ℤ) - j = m by omega, mul_comm ((j + m).factorial : ℂ)]
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = -(m : ℤ)} :=
      { toFun := fun j ↦ ⟨(j, j + m), by dsimp [fib]; omega⟩
        invFun := fun p ↦ p.val.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨k, j⟩, hkj⟩ ↦ Subtype.ext <| Prod.ext rfl
          (by have hk : (k : ℤ) - j = -m := hkj; dsimp; omega) }
    rw [← e.hasSum_iff, Int.cast_neg, besselJ_neg_int]
    refine (((hasSum_besselJ_natCast m z).mul_left ((-1 : ℂ) ^ (m : ℤ))).mul_right
      (t ^ (-(m : ℤ)))).congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    dsimp [e, a, b]
    rw [laurent_term_eq z ht]
    have hsign : (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (j + m) := by
      rw [zpow_natCast, ← pow_add, add_comm]
    rw [show j + (j + m) = 2 * j + m by omega, show (j : ℤ) - (j + m : ℕ) = -(m : ℤ) by omega,
      ← mul_div_assoc, ← mul_assoc ((-1 : ℂ) ^ (m : ℤ)), hsign]

/-- **Jacobi–Anger expansion**: `∑_{n ∈ ℤ} J_n(z) exp(i n θ) = exp(i z sin θ)`. -/
theorem hasSum_jacobiAnger (z : ℂ) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ besselJ n z * exp (I * n * θ)) (exp (I * z * Real.sin θ)) := by
  have h := hasSum_besselJ_mul_zpow z (exp_ne_zero (I * θ))
  have hexp : z / 2 * (exp (I * θ) - (exp (I * θ))⁻¹) = I * z * Real.sin θ := by
    rw [← exp_neg, ofReal_sin, Complex.sin, show -(I * (θ : ℂ)) = -(θ : ℂ) * I by ring,
      show I * (θ : ℂ) = (θ : ℂ) * I by ring, show -(θ : ℂ) * I = -((θ : ℂ) * I) by ring]
    linear_combination z * (exp ((θ : ℂ) * I) - exp (-((θ : ℂ) * I))) / 2 * I_sq
  rw [hexp] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← exp_intCast_mul]; congr 2; ring

/-- Absolute summability of integer-order complex Bessel functions `∑_{n ∈ ℤ} ‖J_n(z)‖`. -/
theorem summable_besselJ_int_norm (z : ℂ) :
    Summable fun n : ℤ ↦ ‖besselJ n z‖ := by
  have hnat : Summable fun m : ℕ ↦ ‖besselJ (m : ℂ) z‖ := by
    set C : ℝ := Real.exp ((‖z‖ / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial (‖z‖ / 2)).mul_left C)
    have hterm_le (j : ℕ) :
        ‖(-1 : ℂ) ^ j * (z / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)‖ ≤
          (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
        Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
      have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
      calc ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
          ≤ ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
        _ = (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by ring
    have hsum_dom : HasSum (fun j : ℕ ↦
        (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial))
        (C * ((‖z‖ / 2) ^ m / m.factorial)) := by
      have hexp : HasSum (fun j : ℕ ↦ ((‖z‖ / 2) ^ 2) ^ j / j.factorial) C := by
        simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((‖z‖ / 2) ^ 2)
      exact hexp.mul_right _
    have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← (hasSum_besselJ_natCast m z).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsub_sum).trans
      ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Int.cast_neg, besselJ_neg_int, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Int.cast_natCast]

/-- **Bessel's integral representation (complex form)** on `[-π, π]`. -/
theorem besselJ_int_eq_integral (n : ℤ) (z : ℂ) :
    besselJ n z = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, exp (I * (z * Real.sin θ - n * θ)) := by
  have hdom : HasSum (fun m : ℤ ↦ ∫ θ in (-Real.pi)..Real.pi,
        besselJ m z * exp (((m - n : ℤ) : ℂ) * θ * I))
      (∫ θ in (-Real.pi)..Real.pi, exp (I * (z * Real.sin θ - n * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ ‖besselJ m z‖) (fun m ↦ by fun_prop)
      (fun m ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ summable_besselJ_int_norm z)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · rw [norm_mul, show ((m - n : ℤ) : ℂ) * θ * I = (((m - n : ℤ) * θ : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
    · convert (hasSum_jacobiAnger z θ).mul_right (exp (-I * n * θ)) using 1
      · ext m; symm; rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
      · rw [← exp_add]; congr 1; ring
  have heval (m : ℤ) : (∫ θ in (-Real.pi)..Real.pi,
      besselJ m z * exp (((m - n : ℤ) : ℂ) * θ * I)) =
      if m = n then 2 * (Real.pi : ℂ) * besselJ n z else 0 := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
    by_cases hmn : m = n
    · subst hmn; simp; ring
    · simp [hmn, sub_ne_zero.mpr hmn]
  simp_rw [heval] at hdom
  have hsingle := (hasSum_ite_eq n (2 * (Real.pi : ℂ) * besselJ n z)).unique hdom
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← hsingle, inv_mul_cancel_left₀ hpi]

/-- **Neumann's quadratic addition identity (complex form)**: `∑_{n ∈ ℤ} J_n(z)^2 = 1`. -/
theorem hasSum_besselJ_sq (z : ℂ) :
    HasSum (fun n : ℤ ↦ (besselJ n z) ^ 2) 1 := by
  have hsn := summable_besselJ_int_norm z
  have hsn2 : Summable fun p : ℤ × ℤ ↦ ‖besselJ p.1 z‖ * ‖besselJ p.2 z‖ :=
    Summable.mul_of_nonneg hsn hsn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hdom : HasSum (fun p : ℤ × ℤ ↦ ∫ θ in (-Real.pi)..Real.pi,
        (besselJ p.1 z * besselJ p.2 z) * exp (((p.1 - p.2 : ℤ) : ℂ) * θ * I))
      (∫ θ in (-Real.pi)..Real.pi, (1 : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ ↦ ‖besselJ p.1 z‖ * ‖besselJ p.2 z‖) (fun p ↦ by fun_prop)
      (fun p ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hsn2)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · rw [norm_mul, norm_mul, show ((p.1 - p.2 : ℤ) : ℂ) * θ * I =
        (((p.1 - p.2 : ℤ) * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
    · have h1 := hasSum_jacobiAnger z θ
      have h2 := hasSum_jacobiAnger z (-θ)
      have hexp_neg : exp (I * z * (Real.sin (-θ) : ℂ)) = (exp (I * z * Real.sin θ))⁻¹ := by
        rw [Real.sin_neg, Complex.ofReal_neg, mul_neg, exp_neg]
      rw [hexp_neg] at h2
      have hnorm1 : Summable fun m : ℤ ↦ ‖besselJ m z * exp (I * m * θ)‖ :=
        hsn.congr fun m ↦ by
          rw [norm_mul, show I * (m : ℂ) * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one]
      have hnorm2 : Summable fun k : ℤ ↦ ‖besselJ k z * exp (I * k * ((-θ : ℝ) : ℂ))‖ :=
        hsn.congr fun k ↦ by
          rw [norm_mul, show I * (k : ℂ) * ((-θ : ℝ) : ℂ) = ((k * -θ : ℝ) : ℂ) * I by
            push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
      convert h1.mul h2 (summable_mul_of_summable_norm hnorm1 hnorm2) using 1
      · ext ⟨m, k⟩
        have hexp : exp (I * m * θ) * exp (I * k * ((-θ : ℝ) : ℂ)) =
            exp (((m - k : ℤ) : ℂ) * θ * I) := by rw [← exp_add]; congr 1; push_cast; ring
        calc (besselJ m z * besselJ k z) * exp (((m - k : ℤ) : ℂ) * θ * I)
            = (besselJ m z * besselJ k z) * (exp (I * m * θ) * exp (I * k * ((-θ : ℝ) : ℂ))) := by
                rw [← hexp]
          _ = (besselJ m z * exp (I * m * θ)) * (besselJ k z * exp (I * k * ((-θ : ℝ) : ℂ))) := by
                ring
      · rw [mul_inv_cancel₀ (exp_ne_zero _)]
  rw [show (∫ θ in (-Real.pi)..Real.pi, (1 : ℂ)) = 2 * (Real.pi : ℂ) by
    simp [sub_neg_eq_add, real_smul]; ring] at hdom
  have hinj : Function.Injective (fun n : ℤ ↦ (n, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hz_off : ∀ p : ℤ × ℤ, p ∉ range (fun n : ℤ ↦ (n, n)) →
      (∫ θ in (-Real.pi)..Real.pi,
        (besselJ p.1 z * besselJ p.2 z) * exp (((p.1 - p.2 : ℤ) : ℂ) * θ * I)) = 0 := by
    rintro ⟨m, k⟩ hmk
    have hne : m - k ≠ 0 := by
      intro h; exact hmk ⟨m, Prod.ext rfl (sub_eq_zero.mp h)⟩
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_right hne, mul_zero]
  rw [← hinj.hasSum_iff hz_off] at hdom
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  convert hdom.mul_left (2 * (Real.pi : ℂ))⁻¹ using 1
  · ext n
    dsimp [Function.comp_def]
    rw [sub_self, intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I,
      ite_eq_left rfl, ← sq]
    field_simp [hpi]
  · rw [inv_mul_cancel₀ hpi]

end Complex

namespace Real

/-- **Bessel's integral representation**: `J_n(x) = π⁻¹ ∫_0^π cos(x sin θ - n θ) dθ`. -/
theorem besselJ_int_eq_integral (n : ℤ) (x : ℝ) :
    besselJ n x = π⁻¹ * ∫ θ in (0 : ℝ)..π, cos (x * sin θ - n * θ) := by
  have hc := congrArg Complex.re (Complex.besselJ_int_eq_integral n (x : ℂ))
  have hre_lhs : (Complex.besselJ (n : ℂ) (x : ℂ)).re = besselJ n x := by simp [besselJ_eq_re]
  have hre_rhs : ((2 * (π : ℂ))⁻¹ *
      ∫ θ in (-π)..π, Complex.exp (Complex.I * ((x : ℂ) * sin θ - n * θ))).re =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, cos (x * sin θ - n * θ) := by
    have hinv : ((2 * (π : ℂ))⁻¹ : ℂ) = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      ← intervalIntegral.intervalIntegral_re
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp (Complex.I * ((x : ℂ) * sin θ - n * θ))).intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have harg : Complex.I * ((x : ℂ) * sin θ - n * θ) =
        ((x * sin θ - n * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [RCLike.re_to_complex, harg, Complex.exp_ofReal_mul_I_re]
  rw [hre_lhs, hre_rhs] at hc
  let g : ℝ → ℝ := fun θ ↦ cos (x * sin θ - n * θ)
  have hsym : (∫ θ in (-π)..0, g θ) = ∫ θ in (0 : ℝ)..π, g θ := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) g).symm
    rw [neg_zero] at h; rw [h]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]; rw [sin_neg, show x * -sin θ - (n : ℝ) * -θ = -(x * sin θ - n * θ) by ring, cos_neg]
  have hg_int (a b : ℝ) : IntervalIntegrable g volume a b :=
    (by fun_prop : Continuous g).intervalIntegrable a b
  have hsplit : (∫ θ in (-π)..π, g θ) = 2 * ∫ θ in (0 : ℝ)..π, g θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-π) 0) (hg_int 0 π), hsym,
      two_mul]
  change _ = π⁻¹ * ∫ θ in (0 : ℝ)..π, g θ
  rw [hc, hsplit]; field_simp [pi_ne_zero]

/-- Uniform bound `|J_n(x)| ≤ 1` for every `n : ℤ` and `x : ℝ`. -/
theorem abs_besselJ_int_le_one (n : ℤ) (x : ℝ) : |besselJ n x| ≤ 1 := by
  rw [besselJ_int_eq_integral, abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
  have hint_le : |∫ θ in (0 : ℝ)..π, cos (x * sin θ - n * θ)| ≤ ∫ _ in (0 : ℝ)..π, (1 : ℝ) :=
    (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans
      (intervalIntegral.integral_mono_on pi_pos.le
        ((by fun_prop : Continuous fun θ : ℝ ↦ cos (x * sin θ - n * θ)).intervalIntegrable 0 π).abs
        intervalIntegrable_const fun θ _ ↦ abs_cos_le_one _)
  calc π⁻¹ * |∫ θ in (0 : ℝ)..π, cos (x * sin θ - n * θ)|
      ≤ π⁻¹ * ∫ _ in (0 : ℝ)..π, (1 : ℝ) := by gcongr
    _ = 1 := by simp [pi_ne_zero]

/-- **Neumann's quadratic addition identity**: `∑_{n ∈ ℤ} J_n(x)^2 = 1` for every `x : ℝ`. -/
theorem hasSum_besselJ_sq (x : ℝ) :
    HasSum (fun n : ℤ ↦ (besselJ n x) ^ 2) 1 := by
  have hc := Complex.hasSum_re (Complex.hasSum_besselJ_sq (x : ℂ))
  simpa only [← ofReal_besselJ_intCast, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.one_re] using hc

end Real

end

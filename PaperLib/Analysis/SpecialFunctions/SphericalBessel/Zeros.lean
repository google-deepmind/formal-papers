/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums

/-!
# Positive Zeros, Derivative Bounds, and Lommel Radial Integrals for Spherical Bessel Functions

Real spherical Bessel functions `Real.sphericalBesselJ`, the exact bridge on `(0, ∞)` to
half-integer Bessel functions `J_{n + 1/2}(x) = √(2x / π) * j_n(x)`, positive zeros
`Real.sphericalBesselJZero` with strict monotonicity, interlacing, and `ξ_{n, 1} > n + 1`,
Bessel derivative first-zero lower bounds `ξ'_{ν, 1} > √(ν(ν + 2))`, sign comparison zeros
`ξ^-_{ν, 1}, ξ^+_{ν, 1}` of `J_ν ∓ J_{ν + 1}`, the chiral spectral inequality
`x * (J_ν(x)/J_{ν+1}(x) + J_{ν+1}(x)/J_ν(x)) > 2(ν + 1)` on `(0, j_{ν, 1})`, and exact
Lommel radial integrals on `[0, R]`.

## Main declarations

* `Real.sphericalBesselJ`, `Real.sphericalBesselJ_def`, `Real.ofReal_sphericalBesselJ`,
  `Real.besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ`,
  `Real.sphericalBesselJ_eq_sqrt_mul_besselJ_nat_add_half`.
* `Real.sphericalBesselJZero`, `Real.sphericalBesselJZero_def`, `Real.sphericalBesselJZero_zero`,
  `Real.strictMono_sphericalBesselJZero`, `Real.sphericalBesselJZero_pos`,
  `Real.sphericalBesselJ_sphericalBesselJZero`,
  `Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero`,
  `Real.sphericalBesselJZero_lt_succ_lt_succ`,
  `Real.sphericalBesselJ_succ_ne_zero_of_eq_zero`.
* `Real.besselJ_pos_and_deriv_pos_of_le_sqrt`, `Real.besselJ_pos_and_ratio_lt_of_le_add_one`,
  `Real.add_one_lt_besselJOrderZero_one`, `Real.add_one_lt_sphericalBesselJZero_one`,
  `Real.besselJDerivFirstZero`, `Real.sqrt_mul_add_two_lt_besselJDerivFirstZero`,
  `Real.besselJDiffFirstZero`, `Real.besselJDerivFirstZero_lt_besselJDiffFirstZero`,
  `Real.besselJSumFirstZero`, `Real.besselJDerivFirstZero_succ_lt_besselJSumFirstZero`,
  `Real.two_mul_add_one_lt_mul_besselJ_div_add`.
* `Real.integral_sq_mul_sphericalBesselJ_add_sq_succ`,
  `Real.integral_sq_mul_sphericalBesselJ_sub_sq_succ`,
  `Real.integral_sq_mul_sphericalBesselJ_mul`,
  `Real.integral_sq_mul_sphericalBesselJ_succ_mul`.

## References

* Zheng Zhang, Chao Shi, Xiaofeng Luo, Hong-Shi Zong, *Rotating fermions inside a spherical
  boundary*, arXiv:2006.00677 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Real

/-! ### Real spherical Bessel functions and half-integer Bessel bridge -/

/-- The real spherical Bessel function of the first kind `j_n(x)` for `n : ℕ` and `x : ℝ`. -/
def sphericalBesselJ (n : ℕ) (x : ℝ) : ℝ :=
  (Complex.sphericalBesselJ n (x : ℂ)).re

/-- Unfolding formula for `Real.sphericalBesselJ`. -/
lemma sphericalBesselJ_def (n : ℕ) (x : ℝ) :
    sphericalBesselJ n x = (Complex.sphericalBesselJ n (x : ℂ)).re := rfl

/-- Complex coercion `(Real.sphericalBesselJ n x : ℂ) = Complex.sphericalBesselJ n (x : ℂ)`. -/
@[simp, grind =]
theorem ofReal_sphericalBesselJ (n : ℕ) (x : ℝ) :
    (sphericalBesselJ n x : ℂ) = Complex.sphericalBesselJ n (x : ℂ) :=
  Complex.ext rfl (Complex.sphericalBesselJ_ofReal_im_eq_zero n x).symm

/-- Value at the origin: `j_0(0) = 1`. -/
@[simp, grind =]
theorem sphericalBesselJ_zero_arg : sphericalBesselJ 0 0 = 1 := by
  simp [sphericalBesselJ_def]

/-- Value at the origin for positive degree: `j_{n+1}(0) = 0`. -/
@[simp, grind =]
theorem sphericalBesselJ_succ_zero_arg (n : ℕ) : sphericalBesselJ (n + 1) 0 = 0 := by
  simp [sphericalBesselJ_def]

/-- Closed form `j_0(x) = sin x / x` for `x ≠ 0`. -/
theorem sphericalBesselJ_zero_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJ 0 x = sin x / x := by
  apply Complex.ofReal_injective
  rw [ofReal_sphericalBesselJ, Complex.sphericalBesselJ_zero_eq (Complex.ofReal_ne_zero.mpr hx)]
  simp

/-- Closed form `j_1(x) = sin x / x^2 - cos x / x` for `x ≠ 0`. -/
theorem sphericalBesselJ_one_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJ 1 x = sin x / x ^ 2 - cos x / x := by
  apply Complex.ofReal_injective
  rw [ofReal_sphericalBesselJ, Complex.sphericalBesselJ_one_eq (Complex.ofReal_ne_zero.mpr hx)]
  simp

/-- Continuity of `Real.sphericalBesselJ n` on `ℝ`. -/
@[fun_prop]
theorem continuous_sphericalBesselJ (n : ℕ) : Continuous (sphericalBesselJ n) :=
  Complex.continuous_re.comp
    ((Complex.continuous_sphericalBesselJ n).comp Complex.continuous_ofReal)

/-- Global three-term recurrence for `Real.sphericalBesselJ`. -/
theorem mul_sphericalBesselJ_add_two (n : ℕ) (x : ℝ) :
    x * sphericalBesselJ (n + 2) x + x * sphericalBesselJ n x =
      (2 * (n : ℝ) + 3) * sphericalBesselJ (n + 1) x := by
  apply Complex.ofReal_injective
  simpa [ofReal_sphericalBesselJ] using Complex.mul_sphericalBesselJ_add_two n (x : ℂ)

/-- Three-term recurrence `j_{n+2}(x) = (2n + 3) / x * j_{n+1}(x) - j_n(x)` for `x ≠ 0`. -/
theorem sphericalBesselJ_add_two (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sphericalBesselJ (n + 2) x =
      (2 * (n : ℝ) + 3) / x * sphericalBesselJ (n + 1) x - sphericalBesselJ n x :=
  mul_left_cancel₀ hx (by have h := mul_sphericalBesselJ_add_two n x; field_simp [hx]; linarith)

/-- Lowering derivative `j_n'(x) = (n / x) * j_n(x) - j_{n+1}(x)` for `x ≠ 0`. -/
theorem hasDerivAt_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalBesselJ n)
      ((n : ℝ) / x * sphericalBesselJ n x - sphericalBesselJ (n + 1) x) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_sphericalBesselJ n (Complex.ofReal_ne_zero.mpr hx)).comp_ofReal
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  have hrew : ((n : ℂ) / (x : ℂ) * Complex.sphericalBesselJ n (x : ℂ) -
      Complex.sphericalBesselJ (n + 1) (x : ℂ)) =
      ((((n : ℝ) / x * sphericalBesselJ n x - sphericalBesselJ (n + 1) x : ℝ)) : ℂ) := by
    simp [ofReal_sphericalBesselJ]
  rw [hrew, Complex.ofReal_re]

/-- Derivative `deriv (Real.sphericalBesselJ n) x = n / x * j_n(x) - j_{n+1}(x)` for `x ≠ 0`. -/
theorem deriv_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (sphericalBesselJ n) x =
      (n : ℝ) / x * sphericalBesselJ n x - sphericalBesselJ (n + 1) x :=
  (hasDerivAt_sphericalBesselJ n hx).deriv

/-- Raising derivative `j_{n+1}'(x) = j_n(x) - ((n + 2) / x) * j_{n+1}(x)` for `x ≠ 0`. -/
theorem hasDerivAt_sphericalBesselJ_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphericalBesselJ (n + 1))
      (sphericalBesselJ n x - ((n : ℝ) + 2) / x * sphericalBesselJ (n + 1) x) x := by
  refine (hasDerivAt_sphericalBesselJ (n + 1) hx).congr_deriv ?_
  rw [sphericalBesselJ_add_two n hx]; push_cast; field_simp [hx]; ring

/-- Derivative `deriv (Real.sphericalBesselJ (n + 1)) x = j_n(x) - (n + 2) / x * j_{n+1}(x)`
for `x ≠ 0`. -/
theorem deriv_sphericalBesselJ_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (sphericalBesselJ (n + 1)) x =
      sphericalBesselJ n x - ((n : ℝ) + 2) / x * sphericalBesselJ (n + 1) x :=
  (hasDerivAt_sphericalBesselJ_succ n hx).deriv

/-- Derivative of `r ↦ r * j_n(r)` at `x ≠ 0`: `(n + 1) * j_n(x) - x * j_{n+1}(x)`. -/
theorem hasDerivAt_mul_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ r * sphericalBesselJ n r)
      (((n : ℝ) + 1) * sphericalBesselJ n x - x * sphericalBesselJ (n + 1) x) x := by
  refine ((hasDerivAt_id' x).mul (hasDerivAt_sphericalBesselJ n hx)).congr_deriv ?_
  field_simp [hx]; ring

/-- Derivative of `r ↦ r * j_{n+1}(r)` at `x ≠ 0`: `x * j_n(x) - (n + 1) * j_{n+1}(x)`. -/
theorem hasDerivAt_mul_sphericalBesselJ_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ r * sphericalBesselJ (n + 1) r)
      (x * sphericalBesselJ n x - ((n : ℝ) + 1) * sphericalBesselJ (n + 1) x) x := by
  refine ((hasDerivAt_id' x).mul (hasDerivAt_sphericalBesselJ_succ n hx)).congr_deriv ?_
  field_simp [hx]; ring

private lemma even_factorial_eq_pow_doubleFactorial (m : ℕ) :
    (2 * m).factorial = 2 ^ m * m.factorial * (2 * m - 1)‼ := by
  rcases m with _ | k
  · simp
  · have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_eq_mul_doubleFactorial, ← h1, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Exact bridge between half-integer Bessel functions and spherical Bessel functions on `(0, ∞)`:
`J_{n + 1/2}(x) = √(2 x / π) * j_n(x)`. -/
theorem besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    besselJ ((n : ℝ) + 1 / 2) x = sqrt (2 * x / π) * sphericalBesselJ n x := by
  apply Complex.ofReal_injective
  rw [ofReal_besselJ_of_pos _ hx, Complex.ofReal_mul, ofReal_sphericalBesselJ]
  have hsum_j := (Complex.hasSum_sphericalBesselJ n (x : ℂ)).mul_left ((sqrt (2 * x / π) : ℝ) : ℂ)
  have hsum_J := Complex.hasSum_besselJ (((n : ℝ) + 1 / 2 : ℝ) : ℂ) (x : ℂ)
  refine hsum_J.unique (hsum_j.congr_fun fun k ↦ ?_)
  have hx2 : 0 < x / 2 := half_pos hx
  have hpowC : ((x : ℂ) / 2) ^ (2 * (k : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ)) =
      (((x / 2) ^ (2 * (k : ℝ) + ((n : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_cpow hx2.le]
    congr 1; push_cast; ring
  have hpowR : (x / 2) ^ (2 * (k : ℝ) + ((n : ℝ) + 1 / 2)) =
      sqrt x * x ^ (n + 2 * k) / (sqrt 2 * 2 ^ (n + 2 * k)) := by
    rw [show 2 * (k : ℝ) + ((n : ℝ) + 1 / 2) = (1 / 2 : ℝ) + ((n + 2 * k : ℕ) : ℝ) by
        push_cast; ring,
      rpow_add hx2, rpow_natCast, ← sqrt_eq_rpow, sqrt_div hx.le, div_pow]
    field_simp [(sqrt_pos.mpr zero_lt_two).ne', (by positivity : (2 : ℝ) ^ (n + 2 * k) ≠ 0)]
  have hgam : Complex.Gamma ((k : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) + 1) =
      (((((2 * (n + k) + 1)‼ : ℕ) : ℝ) * sqrt π / (2 : ℝ) ^ (n + k + 1) : ℝ) : ℂ) := by
    have hidx : (k : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) + 1 =
        ((((n + k + 1 : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hidx, Complex.Gamma_ofReal]; congr 1
    rw [Gamma_nat_add_half_eq_factorial (n + k + 1),
      even_factorial_eq_pow_doubleFactorial (n + k + 1),
      show 2 * (n + k + 1) - 1 = 2 * (n + k) + 1 by omega]
    have h4 : (4 : ℝ) ^ (n + k + 1) = 2 ^ (n + k + 1) * 2 ^ (n + k + 1) := by
      rw [← mul_pow]; norm_num
    have hfac : ((n + k + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2pow : (2 : ℝ) ^ (n + k + 1) ≠ 0 := by positivity
    push_cast; rw [h4]; field_simp [hfac, h2pow]
  have hsqrt : sqrt (2 * x / π) = sqrt 2 * sqrt x / sqrt π := by
    rw [sqrt_div (by positivity), sqrt_mul (by positivity)]
  rw [Complex.sphericalBesselJTerm_def, hpowC, hpowR, hgam, hsqrt]
  have hpi : (sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
  have hs2 : (sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr zero_lt_two).ne'
  have hs2sq : (sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have h2powk : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h2pown : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hkf : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdf : (((2 * (n + k) + 1)‼ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hpowsplit : ((2 : ℝ) ^ (n + 2 * k) : ℂ) = ((2 : ℂ) ^ n * (2 : ℂ) ^ k) * (2 : ℂ) ^ k := by
    push_cast; rw [← pow_add, ← pow_add, show n + k + k = n + 2 * k by omega]
  have hpowsplit2 : ((2 : ℝ) ^ (n + k + 1) : ℂ) = 2 * (2 : ℂ) ^ n * (2 : ℂ) ^ k := by
    push_cast; rw [pow_add, pow_add, pow_one]; ring
  push_cast at hpi hs2 hpowsplit hpowsplit2 ⊢
  rw [hpowsplit, hpowsplit2]
  field_simp [hpi, hs2, h2powk, hkf, hdf, h2pown]
  rw [hs2sq]

/-- Inverse bridge on `(0, ∞)`: `j_n(x) = √(π / (2 x)) * J_{n + 1/2}(x)`. -/
theorem sphericalBesselJ_eq_sqrt_mul_besselJ_nat_add_half (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphericalBesselJ n x = sqrt (π / (2 * x)) * besselJ ((n : ℝ) + 1 / 2) x := by
  rw [besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ n hx, ← mul_assoc,
    ← sqrt_mul (by positivity : 0 ≤ π / (2 * x)),
    show π / (2 * x) * (2 * x / π) = 1 by field_simp [hx.ne', pi_ne_zero], sqrt_one, one_mul]

/-- Ratio invariance on `(0, ∞)`: `j_{n+1}(x) / j_n(x) = J_{n + 3/2}(x) / J_{n + 1/2}(x)`. -/
theorem sphericalBesselJ_succ_div_eq_besselJ_div (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphericalBesselJ (n + 1) x / sphericalBesselJ n x =
      besselJ ((n : ℝ) + 1 / 2 + 1) x / besselJ ((n : ℝ) + 1 / 2) x := by
  have h1 := besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ (n + 1) hx
  have h0 := besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ n hx
  have hs : sqrt (2 * x / π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [show (n : ℝ) + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring, h1, h0]
  field_simp [hs]

/-! ### Positive zeros of spherical Bessel functions `j_n` -/

/-- Increasing enumeration `ξ_{n, m}` of positive zeros of `j_n`, anchored at `ξ_{n, 0} = 0`. -/
def sphericalBesselJZero (n m : ℕ) : ℝ :=
  besselJOrderZero ((n : ℝ) + 1 / 2) m

/-- Unfolding formula for `Real.sphericalBesselJZero`. -/
lemma sphericalBesselJZero_def (n m : ℕ) :
    sphericalBesselJZero n m = besselJOrderZero ((n : ℝ) + 1 / 2) m := rfl

/-- Anchor value `sphericalBesselJZero n 0 = 0`. -/
@[simp, grind =]
theorem sphericalBesselJZero_zero (n : ℕ) : sphericalBesselJZero n 0 = 0 :=
  besselJOrderZero_zero _

/-- Strict monotonicity of `m ↦ sphericalBesselJZero n m`. -/
theorem strictMono_sphericalBesselJZero (n : ℕ) : StrictMono (sphericalBesselJZero n) :=
  strictMono_besselJOrderZero (by linarith [n.cast_nonneg (α := ℝ)])

/-- Strict positivity `0 < sphericalBesselJZero n m` for `m ≥ 1`. -/
theorem sphericalBesselJZero_pos (n : ℕ) {m : ℕ} (hm : 1 ≤ m) : 0 < sphericalBesselJZero n m :=
  besselJOrderZero_pos (by linarith [n.cast_nonneg (α := ℝ)]) hm

/-- Every `sphericalBesselJZero n m` (`m ≥ 1`) is a root of `Real.sphericalBesselJ n`. -/
@[simp, grind =]
theorem sphericalBesselJ_sphericalBesselJZero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sphericalBesselJ n (sphericalBesselJZero n m) = 0 := by
  have hx := sphericalBesselJZero_pos n hm
  have hb := besselJ_besselJOrderZero (ν := (n : ℝ) + 1 / 2)
    (by linarith [n.cast_nonneg (α := ℝ)]) hm
  rw [← sphericalBesselJZero_def, besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ n hx,
    mul_eq_zero] at hb
  exact hb.resolve_left (sqrt_pos.mpr (by positivity)).ne'

/-- Complex form: `Complex.sphericalBesselJ n (sphericalBesselJZero n m : ℂ) = 0` for `m ≥ 1`. -/
@[simp, grind =]
theorem complex_sphericalBesselJ_sphericalBesselJZero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Complex.sphericalBesselJ n (sphericalBesselJZero n m : ℂ) = 0 := by
  rw [← ofReal_sphericalBesselJ, sphericalBesselJ_sphericalBesselJZero n hm, Complex.ofReal_zero]

/-- Divergence `lim_{m → ∞} ξ_{n, m} = ∞`. -/
theorem tendsto_sphericalBesselJZero_atTop (n : ℕ) :
    Tendsto (sphericalBesselJZero n) atTop atTop :=
  tendsto_besselJOrderZero_atTop (by linarith [n.cast_nonneg (α := ℝ)])

/-- Positive zeros of `Real.sphericalBesselJ n` are precisely
`sphericalBesselJZero n m` (`m ≥ 1`). -/
theorem sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphericalBesselJ n x = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ x = sphericalBesselJZero n m := by
  have hs : sqrt (2 * x / π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hbridge := besselJ_eq_zero_iff_exists_besselJOrderZero (ν := (n : ℝ) + 1 / 2)
    (by linarith [n.cast_nonneg (α := ℝ)]) hx
  rw [besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ n hx, mul_eq_zero, or_iff_right hs]
    at hbridge
  exact hbridge

/-- Complex positive-zero characterization for `Complex.sphericalBesselJ n`. -/
theorem complex_sphericalBesselJ_ofReal_eq_zero_iff (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Complex.sphericalBesselJ n (x : ℂ) = 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ x = sphericalBesselJZero n m := by
  rw [← ofReal_sphericalBesselJ, Complex.ofReal_eq_zero,
    sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero n hx]

/-- Strict interlacing of consecutive spherical Bessel zeros:
`ξ_{n, m} < ξ_{n+1, m} < ξ_{n, m+1}` for all `n : ℕ` and `m ≥ 1`. -/
theorem sphericalBesselJZero_lt_succ_lt_succ (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sphericalBesselJZero n m < sphericalBesselJZero (n + 1) m ∧
      sphericalBesselJZero (n + 1) m < sphericalBesselJZero n (m + 1) := by
  have h := besselJOrderZero_lt_add_one_lt_succ (ν := (n : ℝ) + 1 / 2)
    (by linarith [n.cast_nonneg (α := ℝ)]) hm
  simpa [sphericalBesselJZero_def, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm]
    using h

/-- Non-coincidence of consecutive positive spherical Bessel zeros: if `0 < x` and `j_n(x) = 0`,
then `j_{n+1}(x) ≠ 0`. -/
theorem sphericalBesselJ_succ_ne_zero_of_eq_zero (n : ℕ) {x : ℝ} (hx : 0 < x)
    (h0 : sphericalBesselJ n x = 0) : sphericalBesselJ (n + 1) x ≠ 0 := by
  have h := deriv_sphericalBesselJ n hx.ne'
  rw [h0, mul_zero, zero_sub] at h
  intro h1; rw [h1, neg_zero] at h
  have hJ0 : besselJ ((n : ℝ) + 1 / 2) x = 0 := by
    rw [besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ n hx, h0, mul_zero]
  have hdJ : deriv (besselJ ((n : ℝ) + 1 / 2)) x ≠ 0 :=
    deriv_besselJ_ne_zero_of_eq_zero (by linarith [n.cast_nonneg (α := ℝ)]) hx hJ0
  have hd_eq : HasDerivAt (fun r : ℝ ↦ sqrt (2 * r / π) * sphericalBesselJ n r)
      (sqrt (2 * x / π) * deriv (sphericalBesselJ n) x) x := by
    have hs := (((hasDerivAt_id' x).const_mul 2).div_const π).sqrt (by positivity)
    refine (hs.mul (hasDerivAt_sphericalBesselJ n hx.ne')).congr_deriv ?_
    rw [deriv_sphericalBesselJ n hx.ne', h0]; ring
  have hev : (fun r : ℝ ↦ besselJ ((n : ℝ) + 1 / 2) r) =ᶠ[𝓝 x]
      fun r : ℝ ↦ sqrt (2 * r / π) * sphericalBesselJ n r := by
    filter_upwards [eventually_gt_nhds hx] with r hr
    exact besselJ_nat_add_half_eq_sqrt_mul_sphericalBesselJ n hr
  have hd2 := (hd_eq.congr_of_eventuallyEq hev).deriv
  rw [hd2, h, mul_zero] at hdJ
  exact hdJ rfl

/-- Symmetric form: if `0 < x` and `j_{n+1}(x) = 0`, then `j_n(x) ≠ 0`. -/
theorem sphericalBesselJ_ne_zero_of_succ_eq_zero (n : ℕ) {x : ℝ} (hx : 0 < x)
    (h1 : sphericalBesselJ (n + 1) x = 0) : sphericalBesselJ n x ≠ 0 :=
  fun h0 ↦ sphericalBesselJ_succ_ne_zero_of_eq_zero n hx h0 h1

/-! ### Bessel derivative lower bounds, sign-crossing zeros, and chiral inequality -/

private lemma hasDerivAt_besselJOrderReduced (μ w : ℝ) :
    HasDerivAt (besselJOrderReduced μ) (-besselJOrderReduced (μ + 1) w / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using ((hasDerivAt_id' w).neg.div_const 4)
  have h0 := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (μ + 1) (-w / 4)).comp
    w hq
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp [besselJOrderReduced_def]
  · simp only [besselJOrderReduced_def]
    have h2 : ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 := by push_cast; ring
    rw [h2]; ring

private lemma continuousOn_deriv_besselJ (ν : ℝ) :
    ContinuousOn (deriv (besselJ ν)) (Ioi 0) := by
  have heq : EqOn (deriv (besselJ ν))
      (fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2) (Ioi 0) :=
    fun _ hy ↦ deriv_besselJ_eq_sub_div ν hy
  exact ((((contDiffOn_besselJ (ν - 1)).continuousOn.sub
    (contDiffOn_besselJ (ν + 1)).continuousOn).div_const 2).congr heq)

private lemma hasDerivAt_deriv_besselJ_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) x) x := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 x] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselJ_eq_sub_div ν hy
  exact ((((hasDerivAt_besselJ_div (ν - 1) hx).sub
    (hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq
    hev).differentiableAt.hasDerivAt

private lemma besselJ_pos_and_deriv_pos_small {ν : ℝ} (hν : 0 < ν) :
    ∃ δ ∈ Ioo 0 (sqrt (ν * (ν + 2))), ∀ y ∈ Ioc 0 δ,
      0 < besselJ ν y ∧ 0 < y * deriv (besselJ ν) y - (ν - y ^ 2 / (ν + 2)) * besselJ ν y := by
  set B : ℝ := sqrt (ν * (ν + 2))
  have hB_pos : 0 < B := sqrt_pos.mpr (by positivity)
  let ψ : ℝ → ℝ := fun w ↦ besselJOrderReduced ν w / (ν + 2) - besselJOrderReduced (ν + 1) w / 2
  have hψ0 : 0 < ψ 0 := by
    have hG1 : Gamma (ν + 1 + 1) = (ν + 1) * Gamma (ν + 1) := Gamma_add_one (by positivity)
    dsimp only [ψ]; rw [besselJOrderReduced_zero, besselJOrderReduced_zero, hG1]
    have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
    rw [show (Gamma (ν + 1))⁻¹ / (ν + 2) - ((ν + 1) * Gamma (ν + 1))⁻¹ / 2 =
        (Gamma (ν + 1))⁻¹ * (ν / (2 * (ν + 1) * (ν + 2))) by field_simp [hG.ne']; ring]
    positivity
  have hφ0 : 0 < besselJOrderReduced ν 0 := by
    rw [besselJOrderReduced_zero]; exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hcont_ψ : Continuous fun y : ℝ ↦ ψ (y ^ 2) :=
    (((contDiff_besselJOrderReduced ν).continuous.div_const _).sub
      ((contDiff_besselJOrderReduced (ν + 1)).continuous.div_const _)).comp (continuous_pow 2)
  have hcont_φ : Continuous fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2) :=
    (contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)
  obtain ⟨δ₁, hδ₁, hball_ψ⟩ := Metric.continuousAt_iff.mp hcont_ψ.continuousAt (ψ 0 / 2)
    (half_pos hψ0)
  obtain ⟨δ₂, hδ₂, hball_φ⟩ := Metric.continuousAt_iff.mp hcont_φ.continuousAt
    (besselJOrderReduced ν 0 / 2) (half_pos hφ0)
  set δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (B / 2)
  refine ⟨δ, ⟨lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (half_pos hB_pos),
    (min_le_right _ _).trans_lt (half_lt_self hB_pos)⟩, fun y hy ↦ ?_⟩
  have hyδ₁ : dist y 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact lt_of_le_of_lt (hy.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (half_lt_self hδ₁)
  have hyδ₂ : dist y 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact lt_of_le_of_lt (hy.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (half_lt_self hδ₂)
  have hψ_pos : 0 < ψ (y ^ 2) := by
    have h1 := (abs_lt.mp (by simpa [dist_eq_norm] using hball_ψ hyδ₁)).1; linarith
  have hφ_pos : 0 < besselJOrderReduced ν (y ^ 2) := by
    have h1 := (abs_lt.mp (by simpa [dist_eq_norm] using hball_φ hyδ₂)).1
    rw [besselJOrderReduced_zero] at hφ0; linarith
  have hJy : 0 < besselJ ν y := by
    rw [besselJ_eq_rpow_mul_besselJOrderReduced]
    exact mul_pos (rpow_pos_of_pos (half_pos hy.1) ν) hφ_pos
  have hgy : y * deriv (besselJ ν) y - (ν - y ^ 2 / (ν + 2)) * besselJ ν y =
      (y / 2) ^ ν * y ^ 2 * ψ (y ^ 2) := by
    dsimp only [ψ]
    rw [deriv_besselJ ν hy.1, besselJ_eq_rpow_mul_besselJOrderReduced,
      besselJ_eq_rpow_mul_besselJOrderReduced,
      show (y / 2) ^ (ν + 1) = (y / 2) ^ ν * (y / 2) by exact rpow_add_one (half_pos hy.1).ne' ν]
    field_simp [hy.1.ne']; ring
  exact ⟨hJy, hgy ▸ mul_pos (mul_pos (rpow_pos_of_pos (half_pos hy.1) ν) (sq_pos_of_pos hy.1))
    hψ_pos⟩

/-- For every `ν > 0` and `0 < x ≤ √(ν(ν + 2))`, both `J_ν(x) > 0` and `J_ν'(x) > 0`.
This gives `ξ'_{ν, 1} > √(ν(ν + 2))` for the first positive zero of `J_ν'`. -/
theorem besselJ_pos_and_deriv_pos_of_le_sqrt {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx : x ≤ sqrt (ν * (ν + 2))) :
    0 < besselJ ν x ∧ 0 < deriv (besselJ ν) x := by
  set B : ℝ := sqrt (ν * (ν + 2))
  have hB_sq : B ^ 2 = ν * (ν + 2) := sq_sqrt (by positivity)
  let h : ℝ → ℝ := fun y ↦ ν - y ^ 2 / (ν + 2)
  let g : ℝ → ℝ := fun y ↦ y * deriv (besselJ ν) y - h y * besselJ ν y
  have h_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ B) : 0 ≤ h y := by
    have hy2 : y ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hy0 hy 2
    dsimp only [h]; rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith [hB_sq]
  obtain ⟨δ, hδ_mem, hδ_prop⟩ := besselJ_pos_and_deriv_pos_small hν
  suffices h_all : ∀ y ∈ Icc δ B, 0 < besselJ ν y ∧ 0 < deriv (besselJ ν) y by
    rcases le_or_gt x δ with hxδ | hxδ
    · obtain ⟨hJy, hgy⟩ := hδ_prop x ⟨hx0, hxδ⟩
      have hh : 0 ≤ h x := h_nonneg hx0.le hx
      have hmul : 0 < x * deriv (besselJ ν) x := by linarith [mul_nonneg hh hJy.le]
      exact ⟨hJy, (mul_pos_iff.mp hmul).elim (fun ⟨_, h2⟩ ↦ h2) fun ⟨h1, _⟩ ↦ absurd h1 hx0.not_gt⟩
    · exact h_all x ⟨hxδ.le, hx⟩
  by_contra! hfail
  let S : Set ℝ := {y ∈ Icc δ B | besselJ ν y ≤ 0 ∨ deriv (besselJ ν) y ≤ 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy1, hy2⟩ := hfail
    refine ⟨y, hy1, ?_⟩
    by_cases hJ : besselJ ν y ≤ 0
    · exact Or.inl hJ
    · exact Or.inr (hy2 (lt_of_not_ge hJ))
  set x₀ : ℝ := sInf S
  have hS_clos : x₀ ∈ S := by
    have hsub : S = (Icc δ B ∩ {y | besselJ ν y ≤ 0}) ∪
        (Icc δ B ∩ {y | deriv (besselJ ν) y ≤ 0}) := by
      ext y; simp only [S, mem_inter_iff, mem_union, mem_ofPred_eq]; tauto
    have hc1 : IsClosed (Icc δ B ∩ besselJ ν ⁻¹' Iic 0) :=
      ((contDiffOn_besselJ ν).continuousOn.mono
        fun _ (hy : _ ∈ Icc δ B) ↦ hδ_mem.1.trans_le hy.1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hc2 : IsClosed (Icc δ B ∩ deriv (besselJ ν) ⁻¹' Iic 0) :=
      ((continuousOn_deriv_besselJ ν).mono
        fun _ (hy : _ ∈ Icc δ B) ↦ hδ_mem.1.trans_le hy.1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    exact (by rw [hsub]; exact hc1.union hc2 : IsClosed S).csInf_mem hS_ne
      ⟨δ, fun _ hy ↦ hy.1.1⟩
  have hx₀_pos : δ < x₀ := by
    refine lt_of_le_of_ne hS_clos.1.1 fun heq ↦ ?_
    obtain ⟨hJδ, hgδ⟩ := hδ_prop δ ⟨hδ_mem.1, le_rfl⟩
    have hmul : 0 < δ * deriv (besselJ ν) δ := by
      linarith [mul_nonneg (h_nonneg hδ_mem.1.le hδ_mem.2.le) hJδ.le]
    have hdδ := (mul_pos_iff.mp hmul).elim (fun ⟨_, h2⟩ ↦ h2) fun ⟨h1, _⟩ ↦
      absurd h1 hδ_mem.1.not_gt
    rcases (heq ▸ hS_clos.2) with h1 | h2 <;> linarith
  have hx₀_lt : ∀ y ∈ Ico δ x₀, 0 < besselJ ν y ∧ 0 < deriv (besselJ ν) y := fun y hy ↦ by
    by_contra! hnot
    have hyS : y ∈ S := ⟨⟨hy.1, hy.2.le.trans hS_clos.1.2⟩, by
      by_cases hJ : besselJ ν y ≤ 0
      · exact Or.inl hJ
      · exact Or.inr (hnot (lt_of_not_ge hJ))⟩
    exact hy.2.not_ge (csInf_le ⟨δ, fun _ hz ↦ hz.1.1⟩ hyS)
  have hmonoJ : StrictMonoOn (besselJ ν) (Icc δ x₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc δ x₀)
      ((contDiffOn_besselJ ν).continuousOn.mono fun _ hy ↦ hδ_mem.1.trans_le hy.1)
      fun y hy ↦ by rw [interior_Icc] at hy; exact (hx₀_lt y ⟨hy.1.le, hy.2⟩).2
  have hJx₀ : 0 < besselJ ν x₀ :=
    (hδ_prop δ ⟨hδ_mem.1, le_rfl⟩).1.trans
      (hmonoJ ⟨le_rfl, hx₀_pos.le⟩ ⟨hx₀_pos.le, le_rfl⟩ hx₀_pos)
  have hdx₀_le : deriv (besselJ ν) x₀ ≤ 0 := hS_clos.2.resolve_left hJx₀.not_ge
  let M : ℝ → ℝ := fun y ↦ y ^ ν * exp (-y ^ 2 / (2 * (ν + 2)))
  let F : ℝ → ℝ := fun y ↦ M y * g y
  have hF_deriv : ∀ y ∈ Ico δ x₀, HasDerivAt F
      (M y * (y * (ν * (ν + 2) - y ^ 2) / (ν + 2) ^ 2) * besselJ ν y) y := fun y hy ↦ by
    have hy0 : 0 < y := hδ_mem.1.trans_le hy.1
    have hM_deriv : HasDerivAt M (h y / y * M y) y := by
      have hp := hasDerivAt_rpow_const (p := ν) (Or.inl hy0.ne')
      have he : HasDerivAt (fun t : ℝ ↦ exp (-t ^ 2 / (2 * (ν + 2))))
          ((-y / (ν + 2)) * exp (-y ^ 2 / (2 * (ν + 2)))) y := by
        have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * (ν + 2))) (-y / (ν + 2)) y := by
          refine (((hasDerivAt_pow 2 y).neg).div_const (2 * (ν + 2))).congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          field_simp [(by positivity : ν + 2 ≠ 0)]
        exact harg.exp.congr_deriv (by ring)
      refine (hp.mul he).congr_deriv ?_
      have hpow : y ^ ν = y * y ^ (ν - 1) := by
        calc y ^ ν = y ^ (ν - 1 + 1) := by rw [sub_add_cancel]
          _ = y ^ (ν - 1) * y := rpow_add_one hy0.ne' (ν - 1)
          _ = y * y ^ (ν - 1) := mul_comm _ _
      dsimp only [M, h]; field_simp [hy0.ne', (by positivity : ν + 2 ≠ 0)]; rw [hpow]; ring
    have hdJ := (hasDerivAt_besselJ ν hy0).differentiableAt.hasDerivAt
    have hddJ := hasDerivAt_deriv_besselJ_pos ν hy0
    have hh_deriv : HasDerivAt h (-2 * y / (ν + 2)) y := by
      refine ((hasDerivAt_const y ν).fun_sub
        ((hasDerivAt_pow 2 y).div_const (ν + 2))).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hg_deriv : HasDerivAt g
        (((ν ^ 2 - y ^ 2) / y + 2 * y / (ν + 2)) * besselJ ν y - h y * deriv (besselJ ν) y) y := by
      refine (((hasDerivAt_id' y).mul hddJ).sub (hh_deriv.mul hdJ)).congr_deriv ?_
      have hode := sq_mul_deriv_deriv_besselJ_add ν hy0
      field_simp [hy0.ne', (by positivity : ν + 2 ≠ 0)]
      linear_combination (ν + 2) * hode
    refine (hM_deriv.mul hg_deriv).congr_deriv ?_
    dsimp only [g, h]; field_simp [hy0.ne', (by positivity : ν + 2 ≠ 0)]; ring
  have hF_cont : ContinuousOn F (Icc δ x₀) := by
    have hsub : Icc δ x₀ ⊆ Ioi 0 := fun _ hy ↦ hδ_mem.1.trans_le hy.1
    have hM_cont : ContinuousOn M (Icc δ x₀) :=
      ((continuousOn_id.rpow_const fun _ hy ↦ Or.inl (hsub hy).ne').mul
        (by fun_prop : Continuous fun y : ℝ ↦ exp (-y ^ 2 / (2 * (ν + 2)))).continuousOn)
    have hrest := (by fun_prop : Continuous h).continuousOn.mul
      ((contDiffOn_besselJ ν).continuousOn.mono hsub)
    exact hM_cont.mul ((continuousOn_id.mul ((continuousOn_deriv_besselJ ν).mono hsub)).sub hrest)
  have hmonoF : StrictMonoOn F (Icc δ x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc δ x₀) hF_cont fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hF_deriv y ⟨hy.1.le, hy.2⟩).deriv]
    have hy0 : 0 < y := hδ_mem.1.trans hy.1
    have hy2_lt : y ^ 2 < ν * (ν + 2) := by
      calc y ^ 2 < B ^ 2 := pow_lt_pow_left₀ (hy.2.trans_le hS_clos.1.2) hy0.le two_ne_zero
        _ = ν * (ν + 2) := hB_sq
    exact mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hy0 ν) (exp_pos _))
      (div_pos (mul_pos hy0 (sub_pos.mpr hy2_lt)) (by positivity))) (hx₀_lt y ⟨hy.1.le, hy.2⟩).1
  have hF_pos : 0 < F x₀ :=
    (mul_pos (mul_pos (rpow_pos_of_pos hδ_mem.1 ν) (exp_pos _))
      (hδ_prop δ ⟨hδ_mem.1, le_rfl⟩).2).trans
      (hmonoF ⟨le_rfl, hx₀_pos.le⟩ ⟨hx₀_pos.le, le_rfl⟩ hx₀_pos)
  have hgx₀_pos : 0 < g x₀ :=
    (mul_pos_iff.mp hF_pos).elim (fun h ↦ h.2) fun ⟨h1, _⟩ ↦
      absurd h1 (mul_pos (rpow_pos_of_pos (hδ_mem.1.trans hx₀_pos) ν) (exp_pos _)).not_gt
  have hgx₀_nonpos : g x₀ ≤ 0 := by
    dsimp only [g]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (hδ_mem.1.trans hx₀_pos).le hdx₀_le
    have h2 := mul_nonneg (h_nonneg (hδ_mem.1.trans hx₀_pos).le hS_clos.1.2) hJx₀.le
    linarith
  linarith

/-- If `0 < ν`, `0 < x`, and `J_ν'(x) = 0`, then `√(ν(ν + 2)) < x`. -/
theorem sqrt_mul_add_two_lt_of_deriv_besselJ_eq_zero {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x)
    (hdx : deriv (besselJ ν) x = 0) : sqrt (ν * (ν + 2)) < x := by
  by_contra! hle
  exact (besselJ_pos_and_deriv_pos_of_le_sqrt hν hx hle).2.ne' hdx

private lemma besselJ_ratio_hasDerivAt {ν x : ℝ} (hx0 : 0 < x) (hJx : besselJ ν x ≠ 0) :
    HasDerivAt (fun y ↦ besselJ (ν + 1) y / besselJ ν y)
      (1 - (2 * ν + 1) / x * (besselJ (ν + 1) x / besselJ ν x) +
        (besselJ (ν + 1) x / besselJ ν x) ^ 2) x := by
  have hJ0 := hasDerivAt_besselJ ν hx0
  have hJ1 : HasDerivAt (besselJ (ν + 1))
      (besselJ ν x - (ν + 1) / x * besselJ (ν + 1) x) x := by
    refine (hasDerivAt_besselJ_div (ν + 1) hx0).congr_deriv ?_
    have hrec := two_mul_self_mul_besselJ (ν + 1) x
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec ⊢
    field_simp [hx0.ne']; linear_combination hrec
  refine (hJ1.div hJ0 hJx).congr_deriv ?_
  field_simp [hx0.ne', hJx]; ring

private lemma besselJ_pos_and_ratio_lt_small {ν : ℝ} (hν : 0 < ν) :
    ∃ δ ∈ Ioo 0 (ν + 1), ∀ y ∈ Ioc 0 δ, 0 < besselJ ν y ∧
      besselJ (ν + 1) y / besselJ ν y < y / (ν + 1 + sqrt ((ν + 1) ^ 2 - y ^ 2)) := by
  set c : ℝ := ν + 1
  have hc0 : 0 < c := by positivity
  let A : ℝ → ℝ := fun w ↦ besselJOrderReduced (ν + 1) w / (2 * besselJOrderReduced ν w)
  let B : ℝ → ℝ := fun w ↦ (c + sqrt (c ^ 2 - w))⁻¹
  have hφ0_pos : 0 < besselJOrderReduced ν 0 := by
    rw [besselJOrderReduced_zero]; exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hA_deriv : HasDerivAt A ((8 * c ^ 2 * (ν + 2))⁻¹) 0 := by
    have hd0 : HasDerivAt (fun w ↦ 2 * besselJOrderReduced ν w)
        (2 * (-besselJOrderReduced (ν + 1) 0 / 4)) 0 :=
      (hasDerivAt_besselJOrderReduced ν 0).const_mul 2
    refine ((hasDerivAt_besselJOrderReduced (ν + 1) 0).div hd0
      (mul_ne_zero two_ne_zero hφ0_pos.ne')).congr_deriv ?_
    have hG1 : Gamma (ν + 1 + 1) = (ν + 1) * Gamma (ν + 1) := Gamma_add_one (by positivity)
    have hG2 : Gamma (ν + 1 + 1 + 1) = (ν + 2) * Gamma (ν + 1 + 1) := by
      rw [show ν + 1 + 1 + 1 = (ν + 2) + 1 by ring, show ν + 1 + 1 = ν + 2 by ring]
      exact Gamma_add_one (by positivity)
    rw [besselJOrderReduced_zero, besselJOrderReduced_zero, besselJOrderReduced_zero, hG2, hG1]
    have hG : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    dsimp only [c]
    field_simp [hG, (by linarith : ν + 1 ≠ 0), (by linarith : ν + 2 ≠ 0)]; ring
  have hB_deriv : HasDerivAt B ((8 * c ^ 3)⁻¹) 0 := by
    have hlin : HasDerivAt (fun w : ℝ ↦ c ^ 2 - w) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (c ^ 2)).fun_sub (hasDerivAt_id' 0)
    have hsq : HasDerivAt (fun w ↦ c + sqrt (c ^ 2 - w)) (-(2 * c)⁻¹) 0 := by
      have hc20 : c ^ 2 - 0 ≠ 0 := by simpa using hc0.ne'
      have h1 := hlin.sqrt hc20
      rw [sub_zero, sqrt_sq hc0.le] at h1
      exact ((hasDerivAt_const 0 c).add h1).congr_deriv (by ring)
    have hc2 : c + sqrt (c ^ 2 - 0) = 2 * c := by rw [sub_zero, sqrt_sq hc0.le]; ring
    refine (hsq.inv (by rw [hc2]; positivity)).congr_deriv ?_
    rw [hc2]; field_simp [hc0.ne']; ring
  have hdiff_val : B 0 - A 0 = 0 := by
    have hG1 : Gamma (ν + 1 + 1) = (ν + 1) * Gamma (ν + 1) := Gamma_add_one (by positivity)
    dsimp only [A, B]
    rw [sub_zero, sqrt_sq hc0.le, besselJOrderReduced_zero, besselJOrderReduced_zero, hG1]
    have hG : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    dsimp only [c]
    field_simp [hG, (by linarith : ν + 1 ≠ 0)]; ring
  have hlim_pos : 0 < (8 * c ^ 3)⁻¹ - (8 * c ^ 2 * (ν + 2))⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ (by positivity) (by
      have : c < ν + 2 := by dsimp [c]; linarith
      nlinarith [sq_pos_of_pos hc0]))
  have hev_diff : ∀ᶠ w in 𝓝[>] 0, 0 < B w - A w := by
    have hsub := ((hasDerivAt_iff_tendsto_slope.mp (hB_deriv.sub hA_deriv)).mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) fun _ hx ↦ ne_of_gt hx)).eventually
      (lt_mem_nhds hlim_pos)
    filter_upwards [hsub, self_mem_nhdsWithin] with w hwpos hw
    rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, hdiff_val, sub_zero, sub_zero] at hwpos
    exact (div_pos_iff.mp hwpos).elim (fun h ↦ h.1) fun ⟨_, h⟩ ↦ absurd hw h.not_gt
  obtain ⟨ε₁, hε₁, hball_BA⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev_diff
  obtain ⟨ε₂, hε₂, hball_φ⟩ := Metric.continuousAt_iff.mp
    (contDiff_besselJOrderReduced ν).continuous.continuousAt (besselJOrderReduced ν 0 / 2)
    (half_pos hφ0_pos)
  set δ : ℝ := min (sqrt (min ε₁ ε₂) / 2) (c / 2)
  refine ⟨δ, ⟨lt_min (half_pos (sqrt_pos.mpr (lt_min hε₁ hε₂))) (half_pos hc0),
    (min_le_right _ _).trans_lt (half_lt_self hc0)⟩, fun y hy ↦ ?_⟩
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy.1
  have hy2_lt : y ^ 2 < min ε₁ ε₂ := by
    have h2 : y < sqrt (min ε₁ ε₂) :=
      lt_of_le_of_lt (hy.2.trans (min_le_left _ _)) (half_lt_self (sqrt_pos.mpr (lt_min hε₁ hε₂)))
    calc y ^ 2 < (sqrt (min ε₁ ε₂)) ^ 2 := pow_lt_pow_left₀ h2 hy.1.le two_ne_zero
      _ = min ε₁ ε₂ := sq_sqrt (lt_min hε₁ hε₂).le
  have hφ_pos : 0 < besselJOrderReduced ν (y ^ 2) := by
    have hd : dist (y ^ 2) 0 < ε₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy2_pos]; exact hy2_lt.trans_le (min_le_right _ _)
    have h1 := (abs_lt.mp (by simpa [dist_eq_norm] using hball_φ hd)).1
    rw [besselJOrderReduced_zero] at hφ0_pos; linarith
  have hBA_pos : A (y ^ 2) < B (y ^ 2) := by
    have hd : dist (y ^ 2) 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy2_pos]; exact hy2_lt.trans_le (min_le_left _ _)
    linarith [hball_BA ⟨Metric.mem_ball.mpr hd, hy2_pos⟩]
  have hu_eq : besselJ (ν + 1) y / besselJ ν y = y * A (y ^ 2) := by
    dsimp only [A]
    rw [besselJ_eq_rpow_mul_besselJOrderReduced, besselJ_eq_rpow_mul_besselJOrderReduced,
      show (y / 2) ^ (ν + 1) = (y / 2) ^ ν * (y / 2) by exact rpow_add_one (half_pos hy.1).ne' ν]
    field_simp [(rpow_pos_of_pos (half_pos hy.1) ν).ne', hφ_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [besselJ_eq_rpow_mul_besselJOrderReduced]
    exact mul_pos (rpow_pos_of_pos (half_pos hy.1) ν) hφ_pos
  · rw [hu_eq, show y / (c + sqrt (c ^ 2 - y ^ 2)) = y * B (y ^ 2) from rfl]
    exact mul_lt_mul_of_pos_left hBA_pos hy.1

private lemma besselJ_pos_and_ratio_lt_open {ν δ : ℝ} (hν : 0 < ν)
    (hδ_pos : 0 < δ) (hδ_prop : ∀ y ∈ Ioc 0 δ, 0 < besselJ ν y ∧
      besselJ (ν + 1) y / besselJ ν y < y / (ν + 1 + sqrt ((ν + 1) ^ 2 - y ^ 2)))
    {y : ℝ} (hy : y ∈ Ioo 0 (ν + 1)) :
    0 < besselJ ν y ∧
      besselJ (ν + 1) y / besselJ ν y < y / (ν + 1 + sqrt ((ν + 1) ^ 2 - y ^ 2)) := by
  rcases le_or_gt y δ with hyδ | hyδ
  · exact hδ_prop y ⟨hy.1, hyδ⟩
  set c : ℝ := ν + 1
  let rminus : ℝ → ℝ := fun t ↦ t / (c + sqrt (c ^ 2 - t ^ 2))
  let u : ℝ → ℝ := fun t ↦ besselJ (ν + 1) t / besselJ ν t
  by_contra! hfail
  let S : Set ℝ :=
    {t ∈ Icc δ y | besselJ ν t ≤ 0 ∨ rminus t * besselJ ν t ≤ besselJ (ν + 1) t}
  have hS_ne : S.Nonempty := ⟨y, ⟨hyδ.le, le_rfl⟩, by
    by_cases hJ : besselJ ν y ≤ 0
    · exact Or.inl hJ
    · dsimp only [rminus, c]
      exact Or.inr ((le_div_iff₀ (lt_of_not_ge hJ)).mp (hfail (lt_of_not_ge hJ)))⟩
  set x₀ : ℝ := sInf S
  have hS_clos : x₀ ∈ S := by
    have hsub_pos : Icc δ y ⊆ Ioi 0 := fun _ ht ↦ hδ_pos.trans_le ht.1
    have hr_cont : ContinuousOn rminus (Icc δ y) :=
      continuousOn_id.div (continuousOn_const.add
        ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)) fun t ht ↦ by
        have := sqrt_nonneg (c ^ 2 - t ^ 2); have := hsub_pos ht; positivity
    have hc1 : IsClosed (Icc δ y ∩ besselJ ν ⁻¹' Iic 0) :=
      ((contDiffOn_besselJ ν).continuousOn.mono
        hsub_pos).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hc2 : IsClosed
        (Icc δ y ∩ (fun t ↦ rminus t * besselJ ν t - besselJ (ν + 1) t) ⁻¹' Iic 0) :=
      (((hr_cont.mul ((contDiffOn_besselJ ν).continuousOn.mono hsub_pos)).sub
        ((contDiffOn_besselJ (ν + 1)).continuousOn.mono hsub_pos))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_eq : S = (Icc δ y ∩ {t | besselJ ν t ≤ 0}) ∪
        (Icc δ y ∩ {t | rminus t * besselJ ν t - besselJ (ν + 1) t ≤ 0}) := by
      ext t; simp only [S, mem_inter_iff, mem_union, mem_ofPred_eq, sub_nonpos]; tauto
    exact (by rw [hS_eq]; exact hc1.union hc2 : IsClosed S).csInf_mem hS_ne
      ⟨δ, fun _ ht ↦ ht.1.1⟩
  have hx₀_pos : δ < x₀ := by
    refine lt_of_le_of_ne hS_clos.1.1 fun heq ↦ ?_
    obtain ⟨hJδ, huδ⟩ := hδ_prop δ ⟨hδ_pos, le_rfl⟩
    rcases (heq ▸ hS_clos.2) with h1 | h2
    · linarith
    · have := (div_lt_iff₀ hJδ).mp huδ; linarith
  have hx₀_zero_pos : 0 < x₀ := hδ_pos.trans hx₀_pos
  have hx₀_lt_c : x₀ < c := hS_clos.1.2.trans_lt hy.2
  have h_lt_x₀ : ∀ t ∈ Ico δ x₀, 0 < besselJ ν t ∧ u t < rminus t := fun t ht ↦ by
    by_contra! hnot
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hS_clos.1.2⟩, by
      by_cases hJ : besselJ ν t ≤ 0
      · exact Or.inl hJ
      · dsimp only [u] at hnot
        exact Or.inr ((le_div_iff₀ (lt_of_not_ge hJ)).mp (hnot (lt_of_not_ge hJ)))⟩
    exact ht.2.not_ge (csInf_le ⟨δ, fun _ hz ↦ hz.1.1⟩ htS)
  have hJx₀_pos : 0 < besselJ ν x₀ := by
    have hJx₀_nn : 0 ≤ besselJ ν x₀ := by
      refine ge_of_tendsto (((contDiffOn_besselJ ν).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds hx₀_zero_pos)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio x₀))) ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with t ht; exact (h_lt_x₀ t ht).1.le
    refine lt_of_le_of_ne hJx₀_nn fun hzero ↦ ?_
    have hdx₀_ne := deriv_besselJ_ne_zero_of_eq_zero (by linarith) hx₀_zero_pos hzero.symm
    have hdx₀_le : deriv (besselJ ν) x₀ ≤ 0 := by
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
        ((hasDerivAt_besselJ ν hx₀_zero_pos).differentiableAt.hasDerivAt)).mono_left
        (nhdsWithin_mono x₀ (s := Iio x₀) fun _ ht ↦ ne_of_lt ht)) ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with t ht
      rw [slope_def_field, ← hzero, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (h_lt_x₀ t ht).1.le (sub_nonpos.mpr ht.2.le)
    have hJ1_pos : 0 < besselJ (ν + 1) x₀ := by
      have hdb := deriv_besselJ ν hx₀_zero_pos; rw [← hzero, mul_zero, zero_sub] at hdb
      linarith [lt_of_le_of_ne hdx₀_le hdx₀_ne]
    have hc_r : ContinuousAt rminus x₀ := continuousAt_id.div (continuousAt_const.add
      ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
      (by have := sqrt_nonneg (c ^ 2 - x₀ ^ 2); positivity)
    have hc_j := (contDiffOn_besselJ ν).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx₀_zero_pos)
    have hlim_rhs : Tendsto (fun t ↦ rminus t * besselJ ν t) (𝓝[<] x₀) (𝓝 0) := by
      simpa [← hzero] using (hc_r.fun_mul hc_j).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_lhs : Tendsto (besselJ (ν + 1)) (𝓝[<] x₀) (𝓝 (besselJ (ν + 1) x₀)) :=
      ((contDiffOn_besselJ (ν + 1)).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds hx₀_zero_pos)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x₀))
    have hle0 : besselJ (ν + 1) x₀ ≤ 0 := by
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with t ht
      exact ((div_lt_iff₀ (h_lt_x₀ t ht).1).mp (h_lt_x₀ t ht).2).le
    linarith
  have hru_eq : u x₀ = rminus x₀ := by
    have h1 : rminus x₀ ≤ u x₀ := by
      dsimp only [u]; exact (le_div_iff₀ hJx₀_pos).mpr (hS_clos.2.resolve_left hJx₀_pos.not_ge)
    have hcont_u : ContinuousAt u x₀ :=
      ((contDiffOn_besselJ (ν + 1)).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds hx₀_zero_pos)).div
        ((contDiffOn_besselJ ν).continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds hx₀_zero_pos)) hJx₀_pos.ne'
    have hcont_r : ContinuousAt rminus x₀ := continuousAt_id.div (continuousAt_const.add
      ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
      (by have := sqrt_nonneg (c ^ 2 - x₀ ^ 2); positivity)
    have h2 : u x₀ ≤ rminus x₀ := by
      refine le_of_tendsto_of_tendsto (hcont_u.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x₀)))
        (hcont_r.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x₀))) ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with t ht; exact (h_lt_x₀ t ht).2.le
    exact le_antisymm h2 h1
  have hrad_pos : 0 < c ^ 2 - x₀ ^ 2 := by nlinarith
  have hs_pos : 0 < sqrt (c ^ 2 - x₀ ^ 2) := sqrt_pos.mpr hrad_pos
  have hr_deriv : HasDerivAt rminus (c / sqrt (c ^ 2 - x₀ ^ 2) * (rminus x₀ / x₀)) x₀ := by
    have hsq : HasDerivAt (fun t ↦ c + sqrt (c ^ 2 - t ^ 2))
        (-x₀ / sqrt (c ^ 2 - x₀ ^ 2)) x₀ := by
      have h1 := ((hasDerivAt_const x₀ (c ^ 2)).fun_sub (hasDerivAt_pow 2 x₀)).sqrt hrad_pos.ne'
      refine ((hasDerivAt_const x₀ c).fun_add h1).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub]
      field_simp [hs_pos.ne']; ring
    have hden : c + sqrt (c ^ 2 - x₀ ^ 2) ≠ 0 := by positivity
    refine ((hasDerivAt_id' x₀).div hsq hden).congr_deriv ?_
    dsimp only [rminus]
    have hss : sqrt (c ^ 2 - x₀ ^ 2) ^ 2 = c ^ 2 - x₀ ^ 2 := sq_sqrt hrad_pos.le
    field_simp [hx₀_zero_pos.ne', hs_pos.ne', hden]; ring_nf; rw [hss]; ring
  have hu_deriv := besselJ_ratio_hasDerivAt hx₀_zero_pos hJx₀_pos.ne'
  have hr_sq' : 1 - (2 * ν + 1) / x₀ * rminus x₀ + rminus x₀ ^ 2 = rminus x₀ / x₀ := by
    have hq : rminus x₀ ^ 2 - 2 * c / x₀ * rminus x₀ + 1 = 0 := by
      dsimp only [rminus]
      have hden : c + sqrt (c ^ 2 - x₀ ^ 2) ≠ 0 := by positivity
      have hsq : sqrt (c ^ 2 - x₀ ^ 2) ^ 2 = c ^ 2 - x₀ ^ 2 := sq_sqrt hrad_pos.le
      field_simp [hx₀_zero_pos.ne', hden]; linarith
    dsimp only [c] at hq
    field_simp [hx₀_zero_pos.ne'] at hq ⊢; linarith
  have hdiff_deriv := hr_deriv.fun_sub hu_deriv
  have hdiff_deriv_pos : 0 < deriv (fun t ↦ rminus t - u t) x₀ := by
    have hu_val : besselJ (ν + 1) x₀ / besselJ ν x₀ = rminus x₀ := hru_eq
    rw [hdiff_deriv.deriv, hu_val, hr_sq']
    have hlt_c : sqrt (c ^ 2 - x₀ ^ 2) < c := by rw [sqrt_lt' (by positivity : 0 < c)]; nlinarith
    have hpos : 0 < (c / sqrt (c ^ 2 - x₀ ^ 2) - 1) * (rminus x₀ / x₀) :=
      mul_pos (sub_pos.mpr ((one_lt_div hs_pos).mpr hlt_c))
        (div_pos (div_pos hx₀_zero_pos (by positivity)) hx₀_zero_pos)
    linarith
  have hdiff_deriv_nonpos : deriv (fun t ↦ rminus t - u t) x₀ ≤ 0 := by
    have hderiv_sl : Tendsto (slope (fun t ↦ rminus t - u t) x₀) (𝓝[<] x₀)
        (𝓝 (deriv (fun t ↦ rminus t - u t) x₀)) := by
      simpa only [← hdiff_deriv.deriv] using (hasDerivAt_iff_tendsto_slope.mp hdiff_deriv).mono_left
        (nhdsWithin_mono x₀ (s := Iio x₀) fun _ ht ↦ ne_of_lt ht)
    refine le_of_tendsto hderiv_sl ?_
    filter_upwards [Ico_mem_nhdsLT hx₀_pos] with t ht
    rw [slope_def_field, hru_eq, sub_self, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (h_lt_x₀ t ht).2.le) (sub_nonpos.mpr ht.2.le)
  linarith

private lemma besselJ_pos_and_ratio_lt_endpoint {ν : ℝ} (hν : 0 < ν)
    (h_open : ∀ y ∈ Ioo 0 (ν + 1), 0 < besselJ ν y ∧
      besselJ (ν + 1) y / besselJ ν y < y / (ν + 1 + sqrt ((ν + 1) ^ 2 - y ^ 2))) :
    0 < besselJ ν (ν + 1) ∧ besselJ (ν + 1) (ν + 1) < besselJ ν (ν + 1) := by
  set c : ℝ := ν + 1
  have hc0 : 0 < c := by positivity
  let rminus : ℝ → ℝ := fun y ↦ y / (c + sqrt (c ^ 2 - y ^ 2))
  let u : ℝ → ℝ := fun y ↦ besselJ (ν + 1) y / besselJ ν y
  have hrminus_lt_one {y : ℝ} (hy0 : 0 < y) (hyc : y < c) : rminus y < 1 := by
    dsimp only [rminus]; rw [div_lt_one (by positivity)]
    linarith [sqrt_pos.mpr (by nlinarith : 0 < c ^ 2 - y ^ 2)]
  have hJc_nn : 0 ≤ besselJ ν c := by
    refine ge_of_tendsto (((contDiffOn_besselJ ν).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hc0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_
    filter_upwards [Ioo_mem_nhdsLT hc0] with t ht; exact (h_open t ht).1.le
  have hJc_pos : 0 < besselJ ν c := by
    refine lt_of_le_of_ne hJc_nn fun hzero ↦ ?_
    have hdc_ne := deriv_besselJ_ne_zero_of_eq_zero (by linarith) hc0 hzero.symm
    have hdc_le : deriv (besselJ ν) c ≤ 0 := by
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
        ((hasDerivAt_besselJ ν hc0).differentiableAt.hasDerivAt)).mono_left
        (nhdsWithin_mono c (s := Iio c) fun _ ht ↦ ne_of_lt ht)) ?_
      filter_upwards [Ioo_mem_nhdsLT hc0] with t ht
      rw [slope_def_field, ← hzero, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (h_open t ht).1.le (sub_nonpos.mpr ht.2.le)
    have hJ1_pos : 0 < besselJ (ν + 1) c := by
      have hdb := deriv_besselJ ν hc0; rw [← hzero, mul_zero, zero_sub] at hdb
      linarith [lt_of_le_of_ne hdc_le hdc_ne]
    have hc_r : ContinuousAt rminus c := continuousAt_id.div (continuousAt_const.add
      ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
      (by rw [sub_self, sqrt_zero, add_zero]; exact hc0.ne')
    have hc_j := (contDiffOn_besselJ ν).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hc0)
    have hlim_rhs : Tendsto (fun t ↦ rminus t * besselJ ν t) (𝓝[<] c) (𝓝 0) := by
      simpa [← hzero] using (hc_r.fun_mul hc_j).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_lhs : Tendsto (besselJ (ν + 1)) (𝓝[<] c) (𝓝 (besselJ (ν + 1) c)) :=
      ((contDiffOn_besselJ (ν + 1)).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds hc0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))
    have hle0 : besselJ (ν + 1) c ≤ 0 := by
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsLT hc0] with t ht
      exact ((div_lt_iff₀ (h_open t ht).1).mp (h_open t ht).2).le
    linarith
  have huc_le : u c ≤ 1 := by
    have hcont_u : ContinuousAt u c :=
      ((contDiffOn_besselJ (ν + 1)).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hc0)).div
        ((contDiffOn_besselJ ν).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hc0)) hJc_pos.ne'
    refine le_of_tendsto (hcont_u.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_
    filter_upwards [Ioo_mem_nhdsLT hc0] with t ht
    exact ((h_open t ht).2.trans (hrminus_lt_one ht.1 ht.2)).le
  have huc_lt : u c < 1 := by
    refine lt_of_le_of_ne huc_le fun huc_eq ↦ ?_
    have hu_deriv : HasDerivAt u (1 / c) c := by
      refine (besselJ_ratio_hasDerivAt hc0 hJc_pos.ne').congr_deriv ?_
      have huc : besselJ (ν + 1) c = besselJ ν c := by
        dsimp only [u] at huc_eq; exact (div_eq_one_iff_eq hJc_pos.ne').mp huc_eq
      change 1 - (2 * ν + 1) / c * (u c) + (u c) ^ 2 = 1 / c
      rw [huc_eq]; dsimp only [c]; field_simp [hc0.ne']; ring
    have hev_slope := ((hasDerivAt_iff_tendsto_slope.mp hu_deriv).mono_left
      (nhdsWithin_mono c (s := Iio c) fun _ ht ↦ ne_of_lt ht)).eventually
      (gt_mem_nhds (div_lt_div_of_pos_right one_lt_two hc0))
    have hlt16 : c - c / 16 < c := sub_lt_self c (by positivity)
    have h_near : ∀ᶠ t in 𝓝[<] c, t ∈ Ioo (c - c / 16) c := Ioo_mem_nhdsLT hlt16
    have h_pos : ∀ᶠ t in 𝓝[<] c, t ∈ Ioo 0 c := Ioo_mem_nhdsLT hc0
    obtain ⟨t, ht_sl, ht_near, ht_pos⟩ := (hev_slope.and (h_near.and h_pos)).exists
    have ht_sub_pos : 0 < c - t := by linarith [ht_near.2]
    have hu_lb : 1 - u t < 2 / c * (c - t) := by
      rw [slope_def_field, huc_eq] at ht_sl
      rw [show (u t - 1) / (t - c) = (1 - u t) / (c - t) by
        field_simp [ht_sub_pos.ne', (sub_ne_zero.mpr ht_near.2.ne)]; ring] at ht_sl
      exact (div_lt_iff₀ ht_sub_pos).mp ht_sl
    have hr_ub : 2 / c * (c - t) < 1 - rminus t := by
      dsimp only [rminus]
      have hsq_pos : 0 < sqrt (c ^ 2 - t ^ 2) := sqrt_pos.mpr (by nlinarith [ht_pos.1, ht_pos.2])
      have hden : c + sqrt (c ^ 2 - t ^ 2) < 2 * c := by
        have : sqrt (c ^ 2 - t ^ 2) < c := by rw [sqrt_lt' hc0]; nlinarith [ht_pos.1]
        linarith
      have hnum : sqrt (c * (c - t)) < sqrt (c ^ 2 - t ^ 2) :=
        sqrt_lt_sqrt (by positivity) (by nlinarith [ht_pos.1, ht_sub_pos])
      have h1 : 1 - t / (c + sqrt (c ^ 2 - t ^ 2)) =
          (c - t + sqrt (c ^ 2 - t ^ 2)) / (c + sqrt (c ^ 2 - t ^ 2)) := by
        field_simp [(by positivity : c + sqrt (c ^ 2 - t ^ 2) ≠ 0)]; ring
      have hbd : sqrt (c * (c - t)) / (2 * c) < 1 - t / (c + sqrt (c ^ 2 - t ^ 2)) := by
        rw [h1]
        calc sqrt (c * (c - t)) / (2 * c) < sqrt (c ^ 2 - t ^ 2) / (2 * c) :=
              div_lt_div_of_pos_right hnum (by positivity)
          _ < sqrt (c ^ 2 - t ^ 2) / (c + sqrt (c ^ 2 - t ^ 2)) :=
              div_lt_div_of_pos_left hsq_pos (by positivity) hden
          _ < (c - t + sqrt (c ^ 2 - t ^ 2)) / (c + sqrt (c ^ 2 - t ^ 2)) := by gcongr; linarith
      have hcomp : 2 / c * (c - t) ≤ sqrt (c * (c - t)) / (2 * c) := by
        rw [div_mul_eq_mul_div, show 2 * (c - t) / c = 4 * (c - t) / (2 * c) by
            field_simp [hc0.ne']; ring,
          div_le_div_iff_of_pos_right (by positivity)]
        have h4 : 4 * (c - t) ≤ sqrt (c * (c - t)) := by
          rw [le_sqrt (by positivity) (by positivity)]
          have : c - t < c / 16 := by linarith [ht_near.1]
          nlinarith
        linarith
      linarith
    exact (by linarith : rminus t < u t).not_gt (h_open t ht_pos).2
  exact ⟨hJc_pos, (div_lt_one hJc_pos).mp huc_lt⟩

/-- Riccati-ratio barrier on `(0, ν + 1]`: for `ν > 0` and `0 < x ≤ ν + 1`,
`0 < J_ν(x)` and `J_{ν + 1}(x) < (x / (ν + 1 + √((ν + 1)^2 - x^2))) * J_ν(x)`. -/
theorem besselJ_pos_and_ratio_lt_of_le_add_one {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx : x ≤ ν + 1) :
    0 < besselJ ν x ∧
      besselJ (ν + 1) x < x / (ν + 1 + sqrt ((ν + 1) ^ 2 - x ^ 2)) * besselJ ν x := by
  obtain ⟨δ, hδ_mem, hδ_prop⟩ := besselJ_pos_and_ratio_lt_small hν
  have h_open : ∀ y ∈ Ioo 0 (ν + 1), 0 < besselJ ν y ∧
      besselJ (ν + 1) y / besselJ ν y < y / (ν + 1 + sqrt ((ν + 1) ^ 2 - y ^ 2)) :=
    fun y hy ↦ besselJ_pos_and_ratio_lt_open hν hδ_mem.1 hδ_prop hy
  rcases hx.eq_or_lt with rfl | hxc
  · obtain ⟨hJ, hlt⟩ := besselJ_pos_and_ratio_lt_endpoint hν h_open
    rw [sub_self, sqrt_zero, add_zero, div_self (by positivity), one_mul]; exact ⟨hJ, hlt⟩
  · obtain ⟨hJ, hu⟩ := h_open x ⟨hx0, hxc⟩
    exact ⟨hJ, (div_lt_iff₀ hJ).mp hu⟩

/-- Lower bound on the first positive Bessel zero: `ν + 1 < j_{ν, 1}` for all `ν > 0`. -/
theorem add_one_lt_besselJOrderZero_one {ν : ℝ} (hν : 0 < ν) :
    ν + 1 < besselJOrderZero ν 1 := by
  by_contra! hle
  exact (besselJ_pos_and_ratio_lt_of_le_add_one hν
    (besselJOrderZero_pos (by linarith) le_rfl) hle).1.ne'
    (besselJ_besselJOrderZero (by linarith) le_rfl)

/-- Lower bound on the first positive spherical Bessel zero: `n + 1 < ξ_{n, 1}` (indeed
`n + 3 / 2 < ξ_{n, 1}`) for every `n : ℕ`. -/
theorem add_one_lt_sphericalBesselJZero_one (n : ℕ) :
    (n : ℝ) + 1 < sphericalBesselJZero n 1 := by
  have h := add_one_lt_besselJOrderZero_one (ν := (n : ℝ) + 1 / 2)
    (by linarith [n.cast_nonneg (α := ℝ)])
  rw [sphericalBesselJZero_def]; linarith

/-- First positive zero `ξ'_{ν, 1}` of `J_ν'` for `ν > 0`. -/
def besselJDerivFirstZero (ν : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ deriv (besselJ ν) r = 0}

/-- Unfolding formula for `Real.besselJDerivFirstZero`. -/
lemma besselJDerivFirstZero_def (ν : ℝ) :
    besselJDerivFirstZero ν = sInf {r : ℝ | 0 < r ∧ deriv (besselJ ν) r = 0} := rfl

private lemma sInf_firstPosZero_spec {f : ℝ → ℝ} {m b : ℝ} (hm : 0 < m) (hmb : m < b)
    (hcont : ContinuousOn f (Ioi 0)) (hpos : ∀ x ∈ Ioc 0 m, 0 < f x) (hneg : f b < 0) :
    let ξ := sInf {r : ℝ | 0 < r ∧ f r = 0}
    m < ξ ∧ ξ < b ∧ f ξ = 0 ∧ ∀ x ∈ Ioo 0 ξ, 0 < f x := by
  have hcont_mb : ContinuousOn f (Icc m b) := hcont.mono fun _ hx ↦ hm.trans_le hx.1
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hmb.le hcont_mb
    ⟨hneg.le, (hpos m ⟨hm, le_rfl⟩).le⟩
  let S : Set ℝ := {r : ℝ | 0 < r ∧ f r = 0}
  have hlb : ∀ r ∈ S, m < r := fun r hr ↦ by
    by_contra! hle; exact (hpos r ⟨hr.1, hle⟩).ne' hr.2
  let S₀ : Set ℝ := Icc m b ∩ {r | f r = 0}
  have hS₀_eq : sInf S = sInf S₀ := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨c, hc_mem, hc_eq⟩ fun r hr ↦
        csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hm.trans_le hr.1.1, hr.2⟩
    · refine le_csInf ⟨c, hm.trans_le hc_mem.1, hc_eq⟩ fun r hr ↦ ?_
      rcases le_or_gt r b with hrb | hrb
      · exact csInf_le ⟨m, fun _ h ↦ h.1.1⟩ ⟨⟨(hlb r hr).le, hrb⟩, hr.2⟩
      · exact (csInf_le (⟨m, fun _ (h : _ ∈ S₀) ↦ h.1.1⟩ : BddBelow S₀)
          ⟨hc_mem, hc_eq⟩).trans (hc_mem.2.trans hrb.le)
  have hS₀_clos : IsClosed S₀ := by
    change IsClosed (Icc m b ∩ f ⁻¹' {0})
    exact hcont_mb.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
  have hmem : sInf S ∈ S₀ :=
    hS₀_eq ▸ hS₀_clos.csInf_mem ⟨c, hc_mem, hc_eq⟩ ⟨m, fun _ h ↦ h.1.1⟩
  have hm_lt : m < sInf S := hlb _ ⟨hm.trans_le hmem.1.1, hmem.2⟩
  have hlt_b : sInf S < b := lt_of_le_of_ne hmem.1.2 fun heq ↦ by
    have hz := hmem.2; rw [heq] at hz; exact hneg.ne hz
  have hopen : ∀ x ∈ Ioo 0 (sInf S), 0 < f x := fun x hx ↦ by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hx.2.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hx.1, heq⟩)
    · have hm_lt_x : m < x := by
        by_contra! hxm; exact (hpos x ⟨hx.1, hxm⟩).not_ge hle
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hm_lt_x.le
        (hcont_mb.mono (Icc_subset_Icc_right (hx.2.le.trans hmem.1.2)))
        ⟨hlt.le, (hpos m ⟨hm, le_rfl⟩).le⟩
      exact (hw.2.trans_lt hx.2).not_ge (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hm.trans_le hw.1, hw0⟩)
  exact ⟨hm_lt, hlt_b, hmem.2, hopen⟩

/-- `J_ν > 0` on `(0, j_{ν, 1})` for `ν > -1`. -/
theorem besselJ_pos_of_lt_firstZero {ν x : ℝ} (hν : -1 < ν) (hx0 : 0 < x)
    (hx1 : x < besselJOrderZero ν 1) : 0 < besselJ ν x := by
  rw [besselJ_eq_rpow_mul_besselJOrderReduced]
  refine mul_pos (rpow_pos_of_pos (half_pos hx0) ν) ?_
  by_contra! hle
  have h0 : 0 < besselJOrderReduced ν (0 ^ 2) := by
    rw [zero_pow two_ne_zero, besselJOrderReduced_zero]
    exact inv_pos.mpr (Gamma_pos_of_pos (by linarith))
  have hcont : ContinuousOn (fun y : ℝ ↦ besselJOrderReduced ν (y ^ 2)) (Icc 0 x) :=
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx0.le hcont ⟨hle, h0.le⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact h0.ne' hfc
  · dsimp only at hfc
    have hzc : besselJ ν c = 0 := by rw [besselJ_eq_rpow_mul_besselJOrderReduced, hfc, mul_zero]
    have hle1 : besselJOrderZero ν 1 ≤ c :=
      csInf_le ⟨besselJOrderZero ν 0, fun _ hy ↦ hy.1.le⟩ ⟨by simpa using hc_pos, hzc⟩
    linarith [hc.2]

private lemma deriv_besselJ_at_firstZero_neg {ν : ℝ} (hν : -1 < ν) :
    deriv (besselJ ν) (besselJOrderZero ν 1) < 0 := by
  set z := besselJOrderZero ν 1
  have hz0 : 0 < z := besselJOrderZero_pos hν le_rfl
  have hzz : besselJ ν z = 0 := besselJ_besselJOrderZero hν le_rfl
  have hlim : Tendsto (slope (besselJ ν) z) (𝓝[<] z) (𝓝 (deriv (besselJ ν) z)) :=
    (hasDerivAt_iff_tendsto_slope.mp
      ((hasDerivAt_besselJ ν hz0).differentiableAt.hasDerivAt)).mono_left
      (nhdsWithin_mono z (s := Iio z) fun _ ht ↦ ne_of_lt ht)
  have hle : deriv (besselJ ν) z ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hz0] with t ht
    rw [slope_def_field, hzz, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (besselJ_pos_of_lt_firstZero hν ht.1 ht.2).le
      (sub_nonpos.mpr ht.2.le)
  exact lt_of_le_of_ne hle (deriv_besselJ_besselJOrderZero_ne_zero hν le_rfl)

private lemma besselJDerivFirstZero_spec {ν : ℝ} (hν : 0 < ν) :
    sqrt (ν * (ν + 2)) < besselJDerivFirstZero ν ∧
      deriv (besselJ ν) (besselJDerivFirstZero ν) = 0 ∧
      ∀ x ∈ Ioc 0 (besselJDerivFirstZero ν), 0 < besselJ ν x ∧
        (x < besselJDerivFirstZero ν → 0 < deriv (besselJ ν) x) := by
  have hν' : -1 < ν := by linarith
  set B : ℝ := sqrt (ν * (ν + 2))
  have hB_pos : 0 < B := sqrt_pos.mpr (by positivity)
  have hB_lt_z1 : B < besselJOrderZero ν 1 := by
    by_contra! hle
    exact (besselJ_pos_and_deriv_pos_of_le_sqrt hν (besselJOrderZero_pos hν' le_rfl) hle).1.ne'
      (besselJ_besselJOrderZero hν' le_rfl)
  have hspec := sInf_firstPosZero_spec hB_pos hB_lt_z1 (continuousOn_deriv_besselJ ν)
    (fun x hx ↦ (besselJ_pos_and_deriv_pos_of_le_sqrt hν hx.1 hx.2).2)
    (deriv_besselJ_at_firstZero_neg hν')
  rw [← besselJDerivFirstZero_def] at hspec
  refine ⟨hspec.1, hspec.2.2.1, fun x hx ↦ ⟨?_, fun hlt ↦ hspec.2.2.2 x ⟨hx.1, hlt⟩⟩⟩
  rcases le_or_gt x B with hxB | hxB
  · exact (besselJ_pos_and_deriv_pos_of_le_sqrt hν hx.1 hxB).1
  · have hmono : StrictMonoOn (besselJ ν) (Icc B x) :=
      strictMonoOn_of_deriv_pos (convex_Icc B x)
        ((contDiffOn_besselJ ν).continuousOn.mono fun _ ht ↦ hB_pos.trans_le ht.1)
        fun y hy ↦ by
          rw [interior_Icc] at hy
          exact hspec.2.2.2 y ⟨hB_pos.trans hy.1, hy.2.trans_le hx.2⟩
    exact (besselJ_pos_and_deriv_pos_of_le_sqrt hν hB_pos le_rfl).1.trans
      (hmono ⟨le_rfl, hxB.le⟩ ⟨hxB.le, le_rfl⟩ hxB)

/-- Strict lower bound `√(ν(ν + 2)) < ξ'_{ν, 1}` on the first positive zero of `J_ν'`. -/
theorem sqrt_mul_add_two_lt_besselJDerivFirstZero {ν : ℝ} (hν : 0 < ν) :
    sqrt (ν * (ν + 2)) < besselJDerivFirstZero ν :=
  (besselJDerivFirstZero_spec hν).1

/-- `ξ'_{ν, 1}` is a positive root of `J_ν'`. -/
theorem deriv_besselJ_besselJDerivFirstZero {ν : ℝ} (hν : 0 < ν) :
    deriv (besselJ ν) (besselJDerivFirstZero ν) = 0 :=
  (besselJDerivFirstZero_spec hν).2.1

/-- At the first positive zero `j_{ν, 1}`, `J_{ν + 1}(j_{ν, 1}) = -J_ν'(j_{ν, 1}) > 0`. -/
theorem besselJ_succ_besselJOrderZero_one_pos {ν : ℝ} (hν : -1 < ν) :
    0 < besselJ (ν + 1) (besselJOrderZero ν 1) := by
  have hz0 : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos hν le_rfl
  have hdb := deriv_besselJ ν hz0
  rw [besselJ_besselJOrderZero hν le_rfl, mul_zero, zero_sub] at hdb
  linarith [deriv_besselJ_at_firstZero_neg hν]

/-- At the first positive zero `j_{ν+1, 1}`, `J_ν(j_{ν+1, 1}) = J_{ν+1}'(j_{ν+1, 1}) < 0`. -/
theorem besselJ_at_succ_firstZero_neg {ν : ℝ} (hν : -1 < ν) :
    besselJ ν (besselJOrderZero (ν + 1) 1) < 0 := by
  have hν1 : -1 < ν + 1 := by linarith
  set z := besselJOrderZero (ν + 1) 1
  have hz0 : 0 < z := besselJOrderZero_pos hν1 le_rfl
  have hzz : besselJ (ν + 1) z = 0 := besselJ_besselJOrderZero hν1 le_rfl
  have hdb := deriv_besselJ_eq_sub_div (ν + 1) hz0
  have hrec := two_mul_self_mul_besselJ (ν + 1) z
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring, hzz, mul_zero] at hrec
  have hJ2 : besselJ (ν + 2) z = -besselJ ν z := mul_left_cancel₀ hz0.ne' (by linarith)
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring, hJ2] at hdb
  linarith [deriv_besselJ_at_firstZero_neg hν1]

/-- First positive zero `ξ^-_{ν, 1}` of `J_ν(x) - J_{ν + 1}(x)` for `ν > 0`. -/
def besselJDiffFirstZero (ν : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ besselJ ν r - besselJ (ν + 1) r = 0}

/-- Unfolding formula for `Real.besselJDiffFirstZero`. -/
lemma besselJDiffFirstZero_def (ν : ℝ) :
    besselJDiffFirstZero ν = sInf {r : ℝ | 0 < r ∧ besselJ ν r - besselJ (ν + 1) r = 0} := rfl

/-- First positive zero `ξ^+_{ν, 1}` of `J_ν(x) + J_{ν + 1}(x)` for `ν > 0`. -/
def besselJSumFirstZero (ν : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ besselJ ν r + besselJ (ν + 1) r = 0}

/-- Unfolding formula for `Real.besselJSumFirstZero`. -/
lemma besselJSumFirstZero_def (ν : ℝ) :
    besselJSumFirstZero ν = sInf {r : ℝ | 0 < r ∧ besselJ ν r + besselJ (ν + 1) r = 0} := rfl

private lemma besselJ_succ_lt_of_le_derivFirstZero {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx : x ≤ besselJDerivFirstZero ν) : besselJ (ν + 1) x < besselJ ν x := by
  rcases le_or_gt x ν with hxn | hnx
  · have hν1 : 0 < ν + 1 := by linarith
    have hxB : x ≤ sqrt ((ν + 1) * (ν + 1 + 2)) :=
      hxn.trans (le_sqrt_of_sq_le (by nlinarith))
    have h1 := (besselJ_pos_and_deriv_pos_of_le_sqrt hν1 hx0 hxB).1
    have h2 := (besselJ_pos_and_deriv_pos_of_le_sqrt hν1 hx0 hxB).2
    have hdb := deriv_besselJ_eq_sub_div (ν + 1) hx0
    have hrec := two_mul_self_mul_besselJ (ν + 1) x
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec hdb
    have hdx_eq : deriv (besselJ (ν + 1)) x = besselJ ν x - (ν + 1) / x * besselJ (ν + 1) x := by
      field_simp [hx0.ne']; linear_combination x * hdb + hrec / 2
    rw [hdx_eq] at h2
    have hrat : 1 ≤ (ν + 1) / x := (one_le_div hx0).mpr (by linarith)
    nlinarith
  · have hspec := (besselJDerivFirstZero_spec hν).2.2 x ⟨hx0, hx⟩
    have hJ : 0 < besselJ ν x := hspec.1
    have hd : 0 ≤ deriv (besselJ ν) x := by
      rcases hx.eq_or_lt with rfl | hlt
      · exact (besselJDerivFirstZero_spec hν).2.1.ge
      · exact (hspec.2 hlt).le
    rw [deriv_besselJ ν hx0] at hd
    have hlt1 : ν / x < 1 := (div_lt_one hx0).mpr hnx
    nlinarith

/-- Strict comparison and positivity up to `ξ^-_{ν, 1}`: for `ν > 0`,
`ξ'_{ν, 1} < ξ^-_{ν, 1} < j_{ν, 1}`, and for `0 < x ≤ ξ^-_{ν, 1}`,
`0 < J_{ν + 1}(x) ≤ J_ν(x)` (with strict inequality `<` for `x < ξ^-_{ν, 1}`). -/
theorem besselJDiffFirstZero_spec {ν : ℝ} (hν : 0 < ν) :
    besselJDerivFirstZero ν < besselJDiffFirstZero ν ∧
      besselJDiffFirstZero ν < besselJOrderZero ν 1 ∧
      besselJ ν (besselJDiffFirstZero ν) = besselJ (ν + 1) (besselJDiffFirstZero ν) ∧
      ∀ x ∈ Ioc 0 (besselJDiffFirstZero ν),
        0 < besselJ (ν + 1) x ∧ besselJ (ν + 1) x ≤ besselJ ν x ∧
          (x < besselJDiffFirstZero ν → besselJ (ν + 1) x < besselJ ν x) := by
  have hν' : -1 < ν := by linarith
  set d := besselJDerivFirstZero ν
  set z₁ := besselJOrderZero ν 1
  have hd_pos : 0 < d := (sqrt_pos.mpr (by positivity)).trans
    (sqrt_mul_add_two_lt_besselJDerivFirstZero hν)
  have h_pos_d : ∀ x ∈ Ioc 0 d, 0 < besselJ ν x - besselJ (ν + 1) x := fun x hx ↦
    sub_pos.mpr (besselJ_succ_lt_of_le_derivFirstZero hν hx.1 hx.2)
  have hd_lt_z₁ : d < z₁ := by
    by_contra! hle
    have hz_pos := h_pos_d z₁ ⟨besselJOrderZero_pos hν' le_rfl, hle⟩
    rw [besselJ_besselJOrderZero hν' le_rfl, zero_sub] at hz_pos
    linarith [besselJ_succ_besselJOrderZero_one_pos hν']
  have hcont : ContinuousOn (fun x ↦ besselJ ν x - besselJ (ν + 1) x) (Ioi 0) :=
    (contDiffOn_besselJ ν).continuousOn.sub (contDiffOn_besselJ (ν + 1)).continuousOn
  have hz_neg : besselJ ν z₁ - besselJ (ν + 1) z₁ < 0 := by
    rw [besselJ_besselJOrderZero hν' le_rfl, zero_sub]
    exact neg_lt_zero.mpr (besselJ_succ_besselJOrderZero_one_pos hν')
  have hspec := sInf_firstPosZero_spec hd_pos hd_lt_z₁ hcont h_pos_d hz_neg
  rw [← besselJDiffFirstZero_def] at hspec
  refine ⟨hspec.1, hspec.2.1, sub_eq_zero.mp hspec.2.2.1, fun x hx ↦ ?_⟩
  have hlt_z₂ : x < besselJOrderZero (ν + 1) 1 :=
    (hx.2.trans_lt hspec.2.1).trans (besselJOrderZero_lt_add_one_lt_succ hν' le_rfl).1
  refine ⟨besselJ_pos_of_lt_firstZero (by linarith) hx.1 hlt_z₂, ?_,
    fun hlt ↦ sub_pos.mp (hspec.2.2.2 x ⟨hx.1, hlt⟩)⟩
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact (sub_eq_zero.mp hspec.2.2.1).ge
  · exact (sub_pos.mp (hspec.2.2.2 x ⟨hx.1, hlt⟩)).le

/-- First zero ordering `ξ'_{ν, 1} < ξ^-_{ν, 1}` for `ν > 0`. -/
theorem besselJDerivFirstZero_lt_besselJDiffFirstZero {ν : ℝ} (hν : 0 < ν) :
    besselJDerivFirstZero ν < besselJDiffFirstZero ν :=
  (besselJDiffFirstZero_spec hν).1

/-- Strict positivity and domination on `(0, ξ^-_{ν, 1}]`:
for `ν > 0` and `0 < x ≤ ξ^-_{ν, 1}`, `0 < J_{ν + 1}(x) ≤ J_ν(x)` (strict for `x < ξ^-_{ν, 1}`). -/
theorem besselJ_pos_and_succ_le_of_le_diffFirstZero {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx : x ≤ besselJDiffFirstZero ν) :
    0 < besselJ (ν + 1) x ∧ besselJ (ν + 1) x ≤ besselJ ν x :=
  ⟨(besselJDiffFirstZero_spec hν).2.2.2 x ⟨hx0, hx⟩ |>.1,
   (besselJDiffFirstZero_spec hν).2.2.2 x ⟨hx0, hx⟩ |>.2.1⟩

/-- Lower bound `ξ'_{ν + 1, 1} < ξ^+_{ν, 1}` and `j_{ν, 1} < ξ^+_{ν, 1} < j_{ν + 1, 1}`
for `ν > 0`. -/
theorem besselJSumFirstZero_spec {ν : ℝ} (hν : 0 < ν) :
    besselJDerivFirstZero (ν + 1) < besselJSumFirstZero ν ∧
      besselJOrderZero ν 1 < besselJSumFirstZero ν ∧
      besselJSumFirstZero ν < besselJOrderZero (ν + 1) 1 ∧
      ∀ x ∈ Ioo 0 (besselJSumFirstZero ν), 0 < besselJ ν x + besselJ (ν + 1) x := by
  have hν' : -1 < ν := by linarith
  have hν1 : 0 < ν + 1 := by linarith
  set d1 := besselJDerivFirstZero (ν + 1)
  set z1 := besselJOrderZero ν 1
  set z2 := besselJOrderZero (ν + 1) 1
  have hd1_pos : 0 < d1 := (sqrt_pos.mpr (by positivity)).trans
    (sqrt_mul_add_two_lt_besselJDerivFirstZero hν1)
  have hz1_lt_z2 : z1 < z2 := (besselJOrderZero_lt_add_one_lt_succ hν' le_rfl).1
  have h_pos_d1 : ∀ x ∈ Ioc 0 d1, 0 < besselJ ν x + besselJ (ν + 1) x := fun x hx ↦ by
    have hspec := (besselJDerivFirstZero_spec hν1).2.2 x hx
    have hJ1 : 0 < besselJ (ν + 1) x := hspec.1
    have hd1 : 0 ≤ deriv (besselJ (ν + 1)) x := by
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact (besselJDerivFirstZero_spec hν1).2.1.ge
      · exact (hspec.2 hlt).le
    have hdb := deriv_besselJ_eq_sub_div (ν + 1) hx.1
    have hrec := two_mul_self_mul_besselJ (ν + 1) x
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec hdb
    have hdx_eq : deriv (besselJ (ν + 1)) x = besselJ ν x - (ν + 1) / x * besselJ (ν + 1) x := by
      field_simp [hx.1.ne']; linear_combination x * hdb + hrec / 2
    rw [hdx_eq] at hd1
    have hcoef : 0 < (ν + 1) / x := div_pos hν1 hx.1
    nlinarith
  have h_pos_z1 : ∀ x ∈ Ioc 0 z1, 0 < besselJ ν x + besselJ (ν + 1) x := fun x hx ↦ by
    have hJ1 : 0 < besselJ (ν + 1) x :=
      besselJ_pos_of_lt_firstZero (by linarith) hx.1 (hx.2.trans_lt hz1_lt_z2)
    have hJ0 : 0 ≤ besselJ ν x := by
      rcases hx.2.eq_or_lt with rfl | hlt
      · rw [besselJ_besselJOrderZero hν' le_rfl]
      · exact (besselJ_pos_of_lt_firstZero hν' hx.1 hlt).le
    linarith
  have hd1_lt_z2 : d1 < z2 := by
    by_contra! hle
    have hz2_pos := h_pos_d1 z2 ⟨besselJOrderZero_pos (by linarith) le_rfl, hle⟩
    rw [besselJ_besselJOrderZero (by linarith) le_rfl, add_zero] at hz2_pos
    linarith [besselJ_at_succ_firstZero_neg hν']
  set m := max d1 z1
  have hm_pos : 0 < m := lt_max_of_lt_left hd1_pos
  have hm_lt_z2 : m < z2 := max_lt hd1_lt_z2 hz1_lt_z2
  have h_pos_m : ∀ x ∈ Ioc 0 m, 0 < besselJ ν x + besselJ (ν + 1) x := fun x hx ↦
    (le_max_iff.mp hx.2).elim (fun h1 ↦ h_pos_d1 x ⟨hx.1, h1⟩) (fun h2 ↦ h_pos_z1 x ⟨hx.1, h2⟩)
  have hcont : ContinuousOn (fun x ↦ besselJ ν x + besselJ (ν + 1) x) (Ioi 0) :=
    (contDiffOn_besselJ ν).continuousOn.add (contDiffOn_besselJ (ν + 1)).continuousOn
  have hz2_neg : besselJ ν z2 + besselJ (ν + 1) z2 < 0 := by
    rw [besselJ_besselJOrderZero (by linarith) le_rfl, add_zero]
    exact besselJ_at_succ_firstZero_neg hν'
  have hspec := sInf_firstPosZero_spec hm_pos hm_lt_z2 hcont h_pos_m hz2_neg
  rw [← besselJSumFirstZero_def] at hspec
  exact ⟨(le_max_left d1 z1).trans_lt hspec.1, (le_max_right d1 z1).trans_lt hspec.1,
    hspec.2.1, hspec.2.2.2⟩

/-- First zero ordering `ξ'_{ν + 1, 1} < ξ^+_{ν, 1}` for `ν > 0`. -/
theorem besselJDerivFirstZero_succ_lt_besselJSumFirstZero {ν : ℝ} (hν : 0 < ν) :
    besselJDerivFirstZero (ν + 1) < besselJSumFirstZero ν :=
  (besselJSumFirstZero_spec hν).1

/-- Chiral MIT energy inequality: for `ν > 0` and `0 < x < j_{ν, 1}`,
`2(ν + 1) < x * (J_ν(x) / J_{ν + 1}(x) + J_{ν + 1}(x) / J_ν(x))`. -/
theorem two_mul_add_one_lt_mul_besselJ_div_add {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx1 : x < besselJOrderZero ν 1) :
    2 * (ν + 1) < x * (besselJ ν x / besselJ (ν + 1) x + besselJ (ν + 1) x / besselJ ν x) := by
  have hν' : -1 < ν := by linarith
  have hx2 : x < besselJOrderZero (ν + 1) 1 :=
    hx1.trans (besselJOrderZero_lt_add_one_lt_succ hν' le_rfl).1
  have hJ0 : 0 < besselJ ν x := besselJ_pos_of_lt_firstZero hν' hx0 hx1
  have hJ1 : 0 < besselJ (ν + 1) x := besselJ_pos_of_lt_firstZero (by linarith) hx0 hx2
  set u := besselJ (ν + 1) x / besselJ ν x
  have hu_pos : 0 < u := div_pos hJ1 hJ0
  rw [show x * (besselJ ν x / besselJ (ν + 1) x + besselJ (ν + 1) x / besselJ ν x) =
      x * (u⁻¹ + u) by dsimp only [u]; rw [inv_div]]
  rcases le_or_gt x (ν + 1) with hle | hgt
  · have hr := (besselJ_pos_and_ratio_lt_of_le_add_one hν hx0 hle).2
    have hu_lt : u < x / (ν + 1 + sqrt ((ν + 1) ^ 2 - x ^ 2)) := (div_lt_iff₀ hJ0).mpr hr
    set c := ν + 1
    set s := sqrt (c ^ 2 - x ^ 2)
    have hc0 : 0 < c := by positivity
    have hs_nn : 0 ≤ s := sqrt_nonneg _
    have hs_sq : s ^ 2 = c ^ 2 - x ^ 2 := sq_sqrt (by nlinarith)
    set rminus := x / (c + s)
    set rplus := (c + s) / x
    have hr_le : rminus ≤ 1 := by
      dsimp only [rminus]; rw [div_le_one (by positivity)]; linarith
    have hrplus_ge : 1 ≤ rplus := by
      dsimp only [rplus]; rw [one_le_div hx0]; linarith
    have hprod_pos : 0 < (rminus - u) * (rplus - u) :=
      mul_pos (sub_pos.mpr hu_lt) (sub_pos.mpr (hu_lt.trans_le (hr_le.trans hrplus_ge)))
    have hfac : (rminus - u) * (rplus - u) = u ^ 2 - 2 * c / x * u + 1 := by
      have hden : c + s ≠ 0 := by positivity
      have hsum : rminus + rplus = 2 * c / x := by
        dsimp only [rminus, rplus]; field_simp [hx0.ne', hden]; linear_combination hs_sq
      have hmul : rminus * rplus = 1 := by
        dsimp only [rminus, rplus]; field_simp [hx0.ne', hden]
      linear_combination -u * hsum + hmul
    have hfinal : 0 < x / u * (u ^ 2 - 2 * c / x * u + 1) :=
      mul_pos (div_pos hx0 hu_pos) (hfac ▸ hprod_pos)
    have hdiff : x * (u⁻¹ + u) - 2 * c = x / u * (u ^ 2 - 2 * c / x * u + 1) := by
      field_simp [hx0.ne', hu_pos.ne']; ring
    linarith
  · have hdiff : x * (u⁻¹ + u) - 2 * (ν + 1) = x * (u - 1) ^ 2 / u + 2 * (x - (ν + 1)) := by
      field_simp [hu_pos.ne']; ring
    have h1 : 0 ≤ x * (u - 1) ^ 2 / u := div_nonneg (mul_nonneg hx0.le (sq_nonneg _)) hu_pos.le
    linarith

/-! ### Exact Lommel radial integrals on `[0, R]` -/

private lemma differentiableAt_sphericalBesselJ (m : ℕ) (r : ℝ) :
    DifferentiableAt ℝ (sphericalBesselJ m) r := by
  have hfun : sphericalBesselJ m = fun t : ℝ ↦
      Complex.reCLM (Complex.sphericalBesselJ m (Complex.ofRealCLM t)) :=
    funext fun _ ↦ rfl
  rw [hfun]
  exact Complex.reCLM.differentiableAt.comp r
    (((Complex.differentiable_sphericalBesselJ m).restrictScalars ℝ (r : ℂ)).comp r
      Complex.ofRealCLM.differentiableAt)

private lemma differentiableAt_sphericalBesselJ_mul (m : ℕ) (p : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ sphericalBesselJ m (p * t)) 0 :=
  (differentiableAt_sphericalBesselJ m (p * 0)).comp 0
    ((hasDerivAt_id' (0 : ℝ)).const_mul p).differentiableAt

private lemma hasDerivAt_sphericalBesselJ_mul (n : ℕ) {p r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun t ↦ sphericalBesselJ n (p * t))
      (p * ((n : ℝ) / (p * r) * sphericalBesselJ n (p * r) -
        sphericalBesselJ (n + 1) (p * r))) r :=
  ((hasDerivAt_sphericalBesselJ n (mul_ne_zero hp hr)).comp r
    (by simpa using (hasDerivAt_id' r).const_mul p)).congr_deriv (by ring)

private lemma hasDerivAt_sphericalBesselJ_succ_mul (n : ℕ) {p r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun t ↦ sphericalBesselJ (n + 1) (p * t))
      (p * (sphericalBesselJ n (p * r) - ((n : ℝ) + 2) / (p * r) *
        sphericalBesselJ (n + 1) (p * r))) r :=
  ((hasDerivAt_sphericalBesselJ_succ n (mul_ne_zero hp hr)).comp r
    (by simpa using (hasDerivAt_id' r).const_mul p)).congr_deriv (by ring)

private lemma hasDerivAt_pow_div_at_zero (k : ℕ) (hk : 2 ≤ k) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ k / c) 0 0 := by
  have hk1 : k - 1 ≠ 0 := by omega
  simpa [zero_pow hk1] using ((hasDerivAt_pow k (0 : ℝ)).div_const c)

private lemma hasDerivAt_const_mul_sq_at_zero (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ 2) 0 0 := by
  simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)

private lemma hasDerivAt_sq_div (c r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 / c) (2 * r / c) r := by
  refine ((hasDerivAt_pow 2 r).div_const c).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

private lemma integral_eq_of_hasDerivAt_zero {F f : ℝ → ℝ} (R : ℝ)
    (hF : ∀ r ∈ Set.uIcc 0 R, HasDerivAt F (f r) r) (hc : Continuous f) (h0 : F 0 = 0) :
    ∫ r in (0 : ℝ)..R, f r = F R := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 R), h0, sub_zero]

/-- Exact Lommel normalization radial integral:
`∫ r in 0..R, r^2 * (j_n(p r)^2 + j_{n+1}(p r)^2) / 2 =
  R^3 / 2 * (j_{n+1}(p R)^2 - 2(n + 1)/(p R) * j_n(p R) * j_{n+1}(p R) + j_n(p R)^2)`. -/
theorem integral_sq_mul_sphericalBesselJ_add_sq_succ (n : ℕ) {p : ℝ} (hp : p ≠ 0) (R : ℝ) :
    ∫ r in (0 : ℝ)..R,
        r ^ 2 * (sphericalBesselJ n (p * r) ^ 2 + sphericalBesselJ (n + 1) (p * r) ^ 2) / 2 =
      R ^ 3 / 2 * (sphericalBesselJ (n + 1) (p * R) ^ 2 -
        2 * ((n : ℝ) + 1) / (p * R) * sphericalBesselJ n (p * R) *
          sphericalBesselJ (n + 1) (p * R) + sphericalBesselJ n (p * R) ^ 2) := by
  let F : ℝ → ℝ := fun r ↦
    r ^ 3 / 2 * (sphericalBesselJ n (p * r) ^ 2 + sphericalBesselJ (n + 1) (p * r) ^ 2) -
      ((n : ℝ) + 1) / p * r ^ 2 * sphericalBesselJ n (p * r) * sphericalBesselJ (n + 1) (p * r)
  have hint : ∫ r in (0 : ℝ)..R,
      r ^ 2 * (sphericalBesselJ n (p * r) ^ 2 + sphericalBesselJ (n + 1) (p * r) ^ 2) / 2 =
      F R := by
    refine integral_eq_of_hasDerivAt_zero (F := F) R (fun r _ ↦ ?_) (by fun_prop)
      (by dsimp [F]; simp)
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [zero_pow two_ne_zero, zero_mul, zero_div]
      have hd_j (m : ℕ) := (differentiableAt_sphericalBesselJ_mul m p).hasDerivAt
      have h1 := (hasDerivAt_pow_div_at_zero 3 (by omega) 2).fun_mul
        (((hd_j n).fun_pow 2).fun_add ((hd_j (n + 1)).fun_pow 2))
      have h2 := ((hasDerivAt_const_mul_sq_at_zero (((n : ℝ) + 1) / p)).fun_mul
        (hd_j n)).fun_mul (hd_j (n + 1))
      simpa [F] using h1.fun_sub h2
    · have hj0 := hasDerivAt_sphericalBesselJ_mul n hp hr0
      have hj1 := hasDerivAt_sphericalBesselJ_succ_mul n hp hr0
      have hpow3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 2) (3 * r ^ 2 / 2) r := by
        refine ((hasDerivAt_pow 3 r).div_const 2).congr_deriv ?_; norm_num
      have hpow2 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 1) / p * t ^ 2)
          (((n : ℝ) + 1) / p * (2 * r)) r := by
        refine ((hasDerivAt_pow 2 r).const_mul (((n : ℝ) + 1) / p)).congr_deriv ?_; norm_num
      have h1 := hpow3.fun_mul ((hj0.fun_pow 2).fun_add (hj1.fun_pow 2))
      have h2 := (hpow2.fun_mul hj0).fun_mul hj1
      refine (h1.fun_sub h2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hp, hr0]; ring
  rw [hint]; dsimp only [F]
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  · field_simp [hp, hR0]; ring

/-- Exact Lommel difference radial integral:
`∫ r in 0..R, r^2 * (j_n(p r)^2 - j_{n+1}(p r)^2) / 2 =
  R^2 / (2 * p) * j_n(p R) * j_{n+1}(p R)`. -/
theorem integral_sq_mul_sphericalBesselJ_sub_sq_succ (n : ℕ) {p : ℝ} (hp : p ≠ 0) (R : ℝ) :
    ∫ r in (0 : ℝ)..R,
        r ^ 2 * (sphericalBesselJ n (p * r) ^ 2 - sphericalBesselJ (n + 1) (p * r) ^ 2) / 2 =
      R ^ 2 / (2 * p) * sphericalBesselJ n (p * R) * sphericalBesselJ (n + 1) (p * R) := by
  let F : ℝ → ℝ := fun r ↦
    r ^ 2 / (2 * p) * sphericalBesselJ n (p * r) * sphericalBesselJ (n + 1) (p * r)
  refine integral_eq_of_hasDerivAt_zero (F := F) R (fun r _ ↦ ?_) (by fun_prop)
    (by dsimp [F]; simp)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [zero_pow two_ne_zero, zero_mul, zero_div]
    have hd_j (m : ℕ) := (differentiableAt_sphericalBesselJ_mul m p).hasDerivAt
    simpa [F] using ((hasDerivAt_pow_div_at_zero 2 le_rfl (2 * p)).fun_mul
      (hd_j n)).fun_mul (hd_j (n + 1))
  · have hj0 := hasDerivAt_sphericalBesselJ_mul n hp hr0
    have hj1 := hasDerivAt_sphericalBesselJ_succ_mul n hp hr0
    refine (((hasDerivAt_sq_div (2 * p) r).fun_mul hj0).fun_mul hj1).congr_deriv ?_
    field_simp [hp, hr0]; ring

/-- Exact distinct-momentum Lommel integral for `j_n`: for `p₁^2 ≠ p₂^2`,
`∫ r in 0..R, r^2 * j_n(p₁ r) * j_n(p₂ r) =
  R^2 / (p₂^2 - p₁^2) * (p₂ j_n(p₁ R) j_{n+1}(p₂ R) - p₁ j_{n+1}(p₁ R) j_n(p₂ R))`. -/
theorem integral_sq_mul_sphericalBesselJ_mul (n : ℕ) {p₁ p₂ : ℝ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hsq : p₁ ^ 2 ≠ p₂ ^ 2) (R : ℝ) :
    ∫ r in (0 : ℝ)..R, r ^ 2 * sphericalBesselJ n (p₁ * r) * sphericalBesselJ n (p₂ * r) =
      R ^ 2 / (p₂ ^ 2 - p₁ ^ 2) *
        (p₂ * sphericalBesselJ n (p₁ * R) * sphericalBesselJ (n + 1) (p₂ * R) -
          p₁ * sphericalBesselJ (n + 1) (p₁ * R) * sphericalBesselJ n (p₂ * R)) := by
  let F : ℝ → ℝ := fun r ↦ r ^ 2 / (p₂ ^ 2 - p₁ ^ 2) *
    (p₂ * sphericalBesselJ n (p₁ * r) * sphericalBesselJ (n + 1) (p₂ * r) -
      p₁ * sphericalBesselJ (n + 1) (p₁ * r) * sphericalBesselJ n (p₂ * r))
  refine integral_eq_of_hasDerivAt_zero (F := F) R (fun r _ ↦ ?_) (by fun_prop)
    (by dsimp [F]; simp)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [zero_pow two_ne_zero, zero_mul]
    have hd_j (m : ℕ) (p : ℝ) := (differentiableAt_sphericalBesselJ_mul m p).hasDerivAt
    have ht1 := ((hd_j n p₁).const_mul p₂).fun_mul (hd_j (n + 1) p₂)
    have ht2 := ((hd_j (n + 1) p₁).const_mul p₁).fun_mul (hd_j n p₂)
    simpa [F] using
      (hasDerivAt_pow_div_at_zero 2 le_rfl (p₂ ^ 2 - p₁ ^ 2)).fun_mul (ht1.fun_sub ht2)
  · have ht1 := ((hasDerivAt_sphericalBesselJ_mul n hp₁ hr0).const_mul p₂).fun_mul
      (hasDerivAt_sphericalBesselJ_succ_mul n hp₂ hr0)
    have ht2 := ((hasDerivAt_sphericalBesselJ_succ_mul n hp₁ hr0).const_mul p₁).fun_mul
      (hasDerivAt_sphericalBesselJ_mul n hp₂ hr0)
    refine ((hasDerivAt_sq_div (p₂ ^ 2 - p₁ ^ 2) r).fun_mul (ht1.fun_sub ht2)).congr_deriv ?_
    have hden : p₂ ^ 2 - p₁ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hsq)
    field_simp [hp₁, hp₂, hr0, hden]; ring

/-- Exact distinct-momentum Lommel integral for `j_{n+1}`: for `p₁^2 ≠ p₂^2`,
`∫ r in 0..R, r^2 * j_{n+1}(p₁ r) * j_{n+1}(p₂ r) =
  R^2 / (p₂^2 - p₁^2) * (p₁ j_n(p₁ R) j_{n+1}(p₂ R) - p₂ j_{n+1}(p₁ R) j_n(p₂ R))`. -/
theorem integral_sq_mul_sphericalBesselJ_succ_mul (n : ℕ) {p₁ p₂ : ℝ} (hp₁ : p₁ ≠ 0)
    (hp₂ : p₂ ≠ 0) (hsq : p₁ ^ 2 ≠ p₂ ^ 2) (R : ℝ) :
    ∫ r in (0 : ℝ)..R,
        r ^ 2 * sphericalBesselJ (n + 1) (p₁ * r) * sphericalBesselJ (n + 1) (p₂ * r) =
      R ^ 2 / (p₂ ^ 2 - p₁ ^ 2) *
        (p₁ * sphericalBesselJ n (p₁ * R) * sphericalBesselJ (n + 1) (p₂ * R) -
          p₂ * sphericalBesselJ (n + 1) (p₁ * R) * sphericalBesselJ n (p₂ * R)) := by
  let F : ℝ → ℝ := fun r ↦ r ^ 2 / (p₂ ^ 2 - p₁ ^ 2) *
    (p₁ * sphericalBesselJ n (p₁ * r) * sphericalBesselJ (n + 1) (p₂ * r) -
      p₂ * sphericalBesselJ (n + 1) (p₁ * r) * sphericalBesselJ n (p₂ * r))
  refine integral_eq_of_hasDerivAt_zero (F := F) R (fun r _ ↦ ?_) (by fun_prop)
    (by dsimp [F]; simp)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [zero_pow two_ne_zero, zero_mul]
    have hd_j (m : ℕ) (p : ℝ) := (differentiableAt_sphericalBesselJ_mul m p).hasDerivAt
    have ht1 := ((hd_j n p₁).const_mul p₁).fun_mul (hd_j (n + 1) p₂)
    have ht2 := ((hd_j (n + 1) p₁).const_mul p₂).fun_mul (hd_j n p₂)
    simpa [F] using
      (hasDerivAt_pow_div_at_zero 2 le_rfl (p₂ ^ 2 - p₁ ^ 2)).fun_mul (ht1.fun_sub ht2)
  · have ht1 := ((hasDerivAt_sphericalBesselJ_mul n hp₁ hr0).const_mul p₁).fun_mul
      (hasDerivAt_sphericalBesselJ_succ_mul n hp₂ hr0)
    have ht2 := ((hasDerivAt_sphericalBesselJ_succ_mul n hp₁ hr0).const_mul p₂).fun_mul
      (hasDerivAt_sphericalBesselJ_mul n hp₂ hr0)
    refine ((hasDerivAt_sq_div (p₂ ^ 2 - p₁ ^ 2) r).fun_mul (ht1.fun_sub ht2)).congr_deriv ?_
    have hden : p₂ ^ 2 - p₁ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hsq)
    field_simp [hp₁, hp₂, hr0, hden]; ring

end Real

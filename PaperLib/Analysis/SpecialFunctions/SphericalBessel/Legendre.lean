module

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Half-Integer Cylindrical Bridge, Rayleigh Plane-Wave Integral, and Legendre–Fourier Expansions

Connects the spherical Bessel functions `Complex.sphericalBesselJ` to Mathlib's cylindrical
`Complex.besselJ` and `Real.besselJ` at half-integer orders `n + 1/2`, establishes the Rayleigh /
Littlewood–Zakian plane-wave Legendre integral `∫_{-1}^1 P_n(t) e^{i z t} dt = 2 i^n j_n(z)`,
and proves unconditional `HasSum` $L^2$ Legendre–Fourier Parseval expansions on `[0, 1]` and
`[-1, 1]` together with their specialization to plane-wave exponential kernels.

## Main declarations

* Half-integer spherical–cylindrical Bessel bridge: `Complex.besselJ_natCast_add_one_half_eq`,
  `Complex.sphericalBesselJ_eq_besselJ_add_one_half_div`,
  `Complex.sphericalBesselJ_eq_besselJ_add_one_half`, `Real.besselJ_natCast_add_one_half_eq`,
  `Complex.sphericalBesselJ_ofReal_eq_besselJ_add_one_half`.
* Rayleigh plane-wave Legendre integral: `Polynomial.integral_legendre_mul_cexp`,
  `Polynomial.integral_legendre_mul_cexp_of_pos`.
* Unconditional $L^2$ Legendre–Fourier expansions: `Polynomial.hasSum_legendreCoeff_mul_integral`,
  `Polynomial.hasSum_legendreCoeff_Icc_neg_one_one_mul_integral`,
  `Polynomial.hasSum_legendreCoeff_mul_sphericalBesselJ`,
  `Polynomial.hasSum_legendreCoeff_mul_besselJ_add_one_half`.
* Benchmark evaluations and sharpness witnesses:
  `Complex.sphericalBesselJ_neg_one_ne_cpow_mul_besselJ`,
  `Real.besselJ_three_halves_at_one_eq_sphericalBesselJ`,
  `Polynomial.integral_legendre_zero_mul_cexp_one`,
  `Polynomial.integral_legendre_one_mul_cexp_one`,
  `Polynomial.hasSum_legendreCoeff_const_one_mul_besselJ`.

## References

* Matteo E. Masciocchi, Ermanno Citraro, Alexandre Dély, Lyes Rahmouni, Adrien Merlini, et al.,
  *On some Operator Filtering Strategies Based on Suitably Modified Green's Functions*,
  arXiv:2307.09276 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Half-integer spherical–cylindrical Bessel bridge -/

namespace Complex

private lemma cpow_ofReal_pos_mul (r : ℝ) (hr : 0 < r) (z s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_cpow hs]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), log_ofReal_mul hr hz, ofReal_log hr.le, add_mul,
    exp_add, ← cpow_def_of_ne_zero hr0, ← cpow_def_of_ne_zero hz]

/-- Unconditional half-integer Bessel bridge `J_{n + 1/2}(z) = (2 z / π)^(1/2) * j_n(z)`
valid for every `n : ℕ` and every `z : ℂ`. -/
theorem besselJ_natCast_add_one_half_eq (n : ℕ) (z : ℂ) :
    besselJ ((n : ℂ) + 1 / 2) z = (2 * z / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) * sphericalBesselJ n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hord : (n : ℂ) + 1 / 2 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self',
        zero_re] at hre
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    rw [besselJ_zero, ite_eq_right hord, mul_zero, zero_div, zero_cpow (by norm_num), zero_mul]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hpow_pref : (2 * z / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * (z / 2) ^ (1 / 2 : ℂ) := by
    have hsplit : 2 * z / (Real.pi : ℂ) = ((4 / Real.pi : ℝ) : ℂ) * (z / 2) := by
      push_cast; ring
    have hsqrt4 : Real.sqrt (4 / Real.pi) = 2 / Real.sqrt Real.pi := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h4pi : ((4 / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
        ← Real.sqrt_eq_rpow, hsqrt4]
    rw [hsplit, cpow_ofReal_pos_mul (4 / Real.pi) (by positivity) (z / 2) (1 / 2), h4pi]
  refine (hasSum_besselJ ((n : ℂ) + 1 / 2) z).unique
    (((hasSum_sphericalBesselJ n z).mul_left _).congr_fun fun k ↦ ?_)
  have hexp : 2 * (k : ℂ) + ((n : ℂ) + 1 / 2) = (((n + 2 * k : ℕ) : ℂ) + 1 / 2) := by
    push_cast; ring
  have hgam : Gamma ((k : ℂ) + ((n : ℂ) + 1 / 2) + 1) =
      ((((2 * (n + k) + 1)‼ : ℕ) : ℂ) * (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (n + k + 1)) := by
    have harg : (k : ℂ) + ((n : ℂ) + 1 / 2) + 1 = (((((n + k : ℕ) : ℝ) + 3 / 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [harg, Gamma_ofReal, PaperLib.Real.Gamma_nat_add_three_halves_eq_doubleFactorial (n + k)]
    push_cast; rfl
  rw [sphericalBesselJTerm_def, hpow_pref, hexp, cpow_add _ _ hz2, cpow_natCast, hgam]
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdf : ((2 * (n + k) + 1)‼ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hspi : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqrt_pi
  have h2n2k : (2 : ℂ) ^ (n + 2 * k) = (2 : ℂ) ^ n * (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [pow_add, two_mul, pow_add, mul_assoc]
  have h2nk1 : (2 : ℂ) ^ (n + k + 1) = (2 : ℂ) * (2 : ℂ) ^ n * (2 : ℂ) ^ k := by
    rw [pow_succ, pow_add]; ring
  rw [div_pow, h2n2k]
  push_cast
  rw [h2nk1]
  field_simp [h2k, h2n, hkf, hdf, hspi]

/-- Division form of the half-integer spherical–cylindrical Bessel bridge valid for all `z ≠ 0`:
`j_n(z) = J_{n + 1/2}(z) / (2 z / π)^(1/2)`. -/
theorem sphericalBesselJ_eq_besselJ_add_one_half_div (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ n z =
      besselJ ((n : ℂ) + 1 / 2) z / (2 * z / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) := by
  have hw : 2 * z / (Real.pi : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hz) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : (2 * z / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl hw)
  rw [besselJ_natCast_add_one_half_eq, mul_div_cancel_left₀ _ hpow]

/-- Slit-plane half-integer spherical–cylindrical Bessel bridge:
`j_n(z) = (π / (2 z))^(1/2) * J_{n + 1/2}(z)` for every `z ∈ Complex.slitPlane`. -/
theorem sphericalBesselJ_eq_besselJ_add_one_half (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselJ n z =
      ((Real.pi : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hw_eq : 2 * z / (Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) * z := by push_cast; ring
  have harg : (2 * z / (Real.pi : ℂ)).arg ≠ Real.pi := by
    rw [hw_eq, arg_ofReal_mul (div_pos two_pos Real.pi_pos)]
    exact slitPlane_arg_ne_pi hz
  have hinv : ((Real.pi : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) =
      ((2 * z / (Real.pi : ℂ)) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [show (Real.pi : ℂ) / (2 * z) = (2 * z / (Real.pi : ℂ))⁻¹ by rw [inv_div],
      inv_cpow _ _ harg]
  rw [sphericalBesselJ_eq_besselJ_add_one_half_div n hz0, hinv, div_eq_inv_mul]

end Complex

namespace Real

/-- Half-integer real Bessel function in terms of the spherical Bessel function on `(0, ∞)`:
`J_{n + 1/2}(x) = √(2 x / π) * Re(j_n(x))` for `0 < x`. -/
theorem besselJ_natCast_add_one_half_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.besselJ ((n : ℝ) + 1 / 2) x =
      Real.sqrt (2 * x / Real.pi) * (Complex.sphericalBesselJ n x).re := by
  have hC := Complex.besselJ_natCast_add_one_half_eq n (x : ℂ)
  have hL : (Real.besselJ ((n : ℝ) + 1 / 2) x : ℂ) =
      Complex.besselJ ((n : ℂ) + 1 / 2) (x : ℂ) := by
    rw [Real.ofReal_besselJ_of_pos ((n : ℝ) + 1 / 2) hx]
    push_cast; rfl
  have hpow : (2 * (x : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * x / Real.pi) : ℂ) := by
    rw [show 2 * (x : ℂ) / (Real.pi : ℂ) = ((2 * x / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  rw [← hL, hpow] at hC
  have hre := congrArg Complex.re hC
  rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at hre

end Real

namespace Complex

/-- Positive real spherical Bessel function in terms of the half-integer real Bessel function:
`j_n(x) = √(π / (2 x)) * J_{n + 1/2}(x)` for `0 < x`. -/
theorem sphericalBesselJ_ofReal_eq_besselJ_add_one_half (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphericalBesselJ n (x : ℂ) =
      ((Real.sqrt (Real.pi / (2 * x)) * Real.besselJ ((n : ℝ) + 1 / 2) x : ℝ) : ℂ) := by
  have hre : (sphericalBesselJ n (x : ℂ)).re =
      Real.sqrt (Real.pi / (2 * x)) * Real.besselJ ((n : ℝ) + 1 / 2) x := by
    rw [Real.besselJ_natCast_add_one_half_eq n hx, ← mul_assoc,
      ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / (2 * x)),
      show Real.pi / (2 * x) * (2 * x / Real.pi) = 1 by
        field_simp [hx.ne', Real.pi_pos.ne'],
      Real.sqrt_one, one_mul]
  exact Complex.ext (by simp [hre]) (by simp [sphericalBesselJ_ofReal_im_eq_zero n x])

end Complex

/-! ### Rayleigh plane-wave Legendre integral -/

namespace Polynomial

private lemma legendre_cexp_intervalIntegrable (n : ℕ) (z : ℂ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (((legendre n).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t))
      volume (-1) 1 :=
  (by fun_prop : Continuous fun t : ℝ ↦
    (((legendre n).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t)).intervalIntegrable (-1) 1

private lemma hasDerivAt_ofReal_poly_eval (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((p.eval s : ℝ) : ℂ)) (((derivative p).eval t : ℝ) : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (p.hasDerivAt t)

private lemma hasDerivAt_cexp_mul_div {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * z * (s : ℂ)) / (Complex.I * z))
      (Complex.exp (Complex.I * z * (t : ℂ))) t := by
  have hc : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * z * (s : ℂ)) (Complex.I * z) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
      (Complex.I * z)).congr_deriv (by simp)
  refine (hlin.cexp.div_const (Complex.I * z)).congr_deriv ?_
  rw [mul_div_cancel_right₀ _ hc]

private lemma integral_legendre_zero_mul_cexp_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ∫ t in (-1 : ℝ)..1, (((legendre 0).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) =
      2 * Complex.I ^ 0 * Complex.sphericalBesselJ 0 z := by
  have hc : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  have hint :
      ∫ t in (-1 : ℝ)..1, (((legendre 0).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) =
        (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) / (Complex.I * z) := by
    simpa [legendre_zero] using
      (_root_.integral_exp_mul_complex (a := (-1 : ℝ)) (b := 1) hc)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [hint, pow_zero, mul_one, Complex.sphericalBesselJ_zero_eq hz, Complex.sin,
    show -z * Complex.I = -(Complex.I * z) by ring, show z * Complex.I = Complex.I * z by ring]
  field_simp [hz, Complex.I_ne_zero]
  rw [hI2]; ring

private lemma integral_legendre_one_mul_cexp_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ∫ t in (-1 : ℝ)..1, (((legendre 1).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) =
      2 * Complex.I ^ 1 * Complex.sphericalBesselJ 1 z := by
  have hc : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  have hu : ContinuousOn (fun s : ℝ ↦ (s : ℂ)) (Set.uIcc (-1 : ℝ) 1) := by fun_prop
  have hv : ContinuousOn (fun s : ℝ ↦ Complex.exp (Complex.I * z * (s : ℂ)) / (Complex.I * z))
      (Set.uIcc (-1 : ℝ) 1) := by fun_prop
  have hu' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := fun t _ ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).congr_deriv (by simp)
  have hv' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * z * (s : ℂ)) / (Complex.I * z))
        (Complex.exp (Complex.I * z * (t : ℂ))) t := fun t _ ↦ hasDerivAt_cexp_mul_div hz t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv hu' hv'
    intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * z * (t : ℂ))).intervalIntegrable (-1) 1)
  have hlin :
      ∫ t in (-1 : ℝ)..1, (1 : ℂ) * (Complex.exp (Complex.I * z * (t : ℂ)) / (Complex.I * z)) =
        (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) / (Complex.I * z) ^ 2 := by
    simp_rw [one_mul, div_eq_mul_inv, mul_comm (Complex.exp _), intervalIntegral.integral_const_mul,
      _root_.integral_exp_mul_complex hc]
    push_cast; rw [mul_one, mul_neg, mul_one, div_eq_mul_inv, ← inv_pow]; ring
  rw [hlin] at hibp
  have h1 :
      ∫ t in (-1 : ℝ)..1, (((legendre 1).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) =
        (Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z))) / (Complex.I * z) -
          (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) / (Complex.I * z) ^ 2 := by
    simp only [legendre_one, eval_X]
    rw [hibp]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_one_mul,
      sub_neg_eq_add]
    ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
  rw [h1, pow_one, Complex.sphericalBesselJ_one_eq hz, Complex.sin, Complex.cos,
    show -z * Complex.I = -(Complex.I * z) by ring, show z * Complex.I = Complex.I * z by ring]
  field_simp [hz, Complex.I_ne_zero]
  rw [hI3, mul_sub, ← mul_assoc (-Complex.I) Complex.I, neg_mul, Complex.I_mul_I]
  ring

private lemma integral_legendre_succ_two_sub_mul_cexp (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (∫ t in (-1 : ℝ)..1, (((legendre (n + 2)).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t)) -
      (∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t)) =
        Complex.I * (2 * (n : ℂ) + 3) / z *
          ∫ t in (-1 : ℝ)..1,
            (((legendre (n + 1)).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) := by
  let Pdiff : ℝ[X] := legendre (n + 2) - legendre n
  have hcomb :
      (∫ t in (-1 : ℝ)..1,
          (((legendre (n + 2)).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t)) -
        (∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t)) =
          ∫ t in (-1 : ℝ)..1, ((Pdiff.eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) := by
    rw [← intervalIntegral.integral_sub (legendre_cexp_intervalIntegrable (n + 2) z)
      (legendre_cexp_intervalIntegrable n z)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Pdiff, eval_sub, Complex.ofReal_sub]; ring
  have hderiv_P : derivative Pdiff = C (2 * (n : ℝ) + 3) * legendre (n + 1) := by
    dsimp [Pdiff]; rw [derivative_sub, derivative_legendre_succ_two_sub]
  have hu : ContinuousOn (fun s : ℝ ↦ ((Pdiff.eval s : ℝ) : ℂ)) (Set.uIcc (-1 : ℝ) 1) := by
    fun_prop
  have hv : ContinuousOn (fun s : ℝ ↦ Complex.exp (Complex.I * z * (s : ℂ)) / (Complex.I * z))
      (Set.uIcc (-1 : ℝ) 1) := by fun_prop
  have hu' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivAt (fun s : ℝ ↦ ((Pdiff.eval s : ℝ) : ℂ))
        ((2 * (n : ℂ) + 3) * (((legendre (n + 1)).eval t : ℝ) : ℂ)) t := by
    intro t _
    have h := hasDerivAt_ofReal_poly_eval Pdiff t
    rw [hderiv_P, eval_mul, eval_C, Complex.ofReal_mul] at h
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using h
  have hv' : ∀ t ∈ Set.Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * z * (s : ℂ)) / (Complex.I * z))
        (Complex.exp (Complex.I * z * (t : ℂ))) t := fun t _ ↦ hasDerivAt_cexp_mul_div hz t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv hu' hv'
    ((by fun_prop : Continuous fun t : ℝ ↦
      (2 * (n : ℂ) + 3) * (((legendre (n + 1)).eval t : ℝ) : ℂ)).intervalIntegrable (-1) 1)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * z * (t : ℂ))).intervalIntegrable (-1) 1)
  have h1 : ((Pdiff.eval 1 : ℝ) : ℂ) = 0 := by
    dsimp only [Pdiff]
    rw [eval_sub, legendre_eval_one, legendre_eval_one, sub_self, Complex.ofReal_zero]
  have hm1 : ((Pdiff.eval (-1) : ℝ) : ℂ) = 0 := by
    dsimp only [Pdiff]
    rw [eval_sub, legendre_eval_neg_one, legendre_eval_neg_one, pow_add]
    norm_num
  rw [hcomb, hibp, h1, hm1, zero_mul, zero_mul, sub_self, zero_sub]
  have hfactor :
      -(∫ t in (-1 : ℝ)..1,
          (2 * (n : ℂ) + 3) * (((legendre (n + 1)).eval t : ℝ) : ℂ) *
            (Complex.exp (Complex.I * z * (t : ℂ)) / (Complex.I * z))) =
        -((2 * (n : ℂ) + 3) / (Complex.I * z)) *
          ∫ t in (-1 : ℝ)..1,
            (((legendre (n + 1)).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hfactor]
  congr 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hz, Complex.I_ne_zero]
  rw [hI2]; ring

/-- **Rayleigh plane-wave Legendre integral**: for every `n : ℕ` and every `z : ℂ`,
`∫ t in -1..1, P_n(t) e^{i z t} dt = 2 i^n j_n(z)`. -/
theorem integral_legendre_mul_cexp (n : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) =
      2 * Complex.I ^ n * Complex.sphericalBesselJ n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have heq : (fun t : ℝ ↦ (((legendre n).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * 0 * t)) =
        fun t : ℝ ↦ (((legendre n).eval t * (legendre 0).eval t : ℝ) : ℂ) := by
      ext t; simp [legendre_zero]
    rw [heq, intervalIntegral.integral_ofReal, integral_legendre_mul_legendre n 0]
    rcases n with _ | m <;> simp
  · induction n using Nat.twoStepInduction with
    | zero => exact integral_legendre_zero_mul_cexp_ne_zero hz
    | one => exact integral_legendre_one_mul_cexp_ne_zero hz
    | more k ih0 ih1 =>
      have hsub := integral_legendre_succ_two_sub_mul_cexp k hz
      rw [ih0, ih1] at hsub
      have heq :
          ∫ t in (-1 : ℝ)..1,
              (((legendre (k + 2)).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * z * t) =
            2 * Complex.I ^ k * Complex.sphericalBesselJ k z +
              Complex.I * (2 * (k : ℂ) + 3) / z *
                (2 * Complex.I ^ (k + 1) * Complex.sphericalBesselJ (k + 1) z) := by
        linear_combination hsub
      rw [heq]
      have hrec := Complex.mul_sphericalBesselJ_add_two k z
      have hI2 : Complex.I ^ (k + 2) = -Complex.I ^ k := by
        rw [pow_add, Complex.I_sq]; ring
      have hI1 : Complex.I * Complex.I ^ (k + 1) = -Complex.I ^ k := by
        rw [← pow_succ', hI2]
      have hpow : Complex.I * (2 * (k : ℂ) + 3) / z *
            (2 * Complex.I ^ (k + 1) * Complex.sphericalBesselJ (k + 1) z) =
          2 * (-Complex.I ^ k) * ((2 * (k : ℂ) + 3) / z * Complex.sphericalBesselJ (k + 1) z) := by
        linear_combination 2 * ((2 * (k : ℂ) + 3) / z * Complex.sphericalBesselJ (k + 1) z) * hI1
      rw [hpow, hI2, Complex.sphericalBesselJ_add_two k hz]
      ring

/-- **Rayleigh–Bessel integral** for positive real wavenumber `k > 0`:
`∫ t in -1..1, P_n(t) e^{i k t} dt = i^n √(2π / k) J_{n + 1/2}(k)`. -/
theorem integral_legendre_mul_cexp_of_pos (n : ℕ) {k : ℝ} (hk : 0 < k) :
    ∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * t) =
      Complex.I ^ n * (Real.sqrt (2 * Real.pi / k) : ℂ) *
        (Real.besselJ ((n : ℝ) + 1 / 2) k : ℂ) := by
  rw [integral_legendre_mul_cexp n (k : ℂ),
    Complex.sphericalBesselJ_ofReal_eq_besselJ_add_one_half n hk]
  have hsqrt : 2 * Real.sqrt (Real.pi / (2 * k)) = Real.sqrt (2 * Real.pi / k) := by
    have h4 : (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq zero_le_two).symm
    nth_rw 1 [h4]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hk.ne']
  calc 2 * Complex.I ^ n *
        ((Real.sqrt (Real.pi / (2 * k)) * Real.besselJ ((n : ℝ) + 1 / 2) k : ℝ) : ℂ)
      = Complex.I ^ n * ((2 * Real.sqrt (Real.pi / (2 * k)) : ℝ) : ℂ) *
          (Real.besselJ ((n : ℝ) + 1 / 2) k : ℂ) := by push_cast; ring
    _ = Complex.I ^ n * (Real.sqrt (2 * Real.pi / k) : ℂ) *
          (Real.besselJ ((n : ℝ) + 1 / 2) k : ℂ) := by rw [hsqrt]

/-! ### Unconditional $L^2$ Legendre–Fourier expansions (`HasSum`) -/

private lemma abs_intervalIntegral_mul_le_sqrt_Icc {a b : ℝ → ℝ}
    (ha2 : IntervalIntegrable (fun x ↦ (a x) ^ 2) volume 0 1)
    (hb2 : IntervalIntegrable (fun x ↦ (b x) ^ 2) volume 0 1)
    (hab : IntervalIntegrable (fun x ↦ a x * b x) volume 0 1) :
    |∫ x in (0 : ℝ)..1, a x * b x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (a x) ^ 2) * Real.sqrt (∫ x in (0 : ℝ)..1, (b x) ^ 2) := by
  set A := ∫ x in (0 : ℝ)..1, (a x) ^ 2
  set B := ∫ x in (0 : ℝ)..1, a x * b x
  set C := ∫ x in (0 : ℝ)..1, (b x) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hq (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hnn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun x _ ↦ sq_nonneg (t * a x - b x)
    rw [show (fun x ↦ (t * a x - b x) ^ 2) = fun x ↦
        (t ^ 2 * (a x) ^ 2 - (2 * t) * (a x * b x)) + (b x) ^ 2 by ext x; ring,
      intervalIntegral.integral_add ((ha2.const_mul _).sub (hab.const_mul _)) hb2,
      intervalIntegral.integral_sub (ha2.const_mul _) (hab.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hval := hq ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub,
        show 2 * ((C + 1) / (2 * B)) * B = C + 1 by field_simp [hne]] at hval
      linarith
    simp [hA0, hB0]
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hval := hq (B / A)
    rw [show (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A by
      field_simp [hAp.ne']; ring, sub_nonneg, div_le_iff₀ hAp] at hval
    linarith

private lemma summable_legendreCoeff_sq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Summable fun m : ℕ ↦ (legendreCoeff f m) ^ 2 :=
  summable_of_sum_range_le (fun m ↦ sq_nonneg (legendreCoeff f m))
    (fun n ↦ sum_legendreCoeff_sq_le_integral_sq
      (hf.intervalIntegrable_of_Icc zero_le_one)
      ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one) n)

private lemma hasSum_legendreCoeff_mul_real {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    HasSum (fun m : ℕ ↦ legendreCoeff f m * legendreCoeff h m) (∫ x in (0 : ℝ)..1, f x * h x) := by
  have hsum_norm : Summable fun m : ℕ ↦ ‖legendreCoeff f m * legendreCoeff h m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_legendreCoeff_sq hf).add (summable_legendreCoeff_sq hh)).div_const 2)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (legendreCoeff f m), sq_abs (legendreCoeff h m),
      sq_nonneg (|legendreCoeff f m| - |legendreCoeff h m|)]
  have hsum : Summable fun m : ℕ ↦ legendreCoeff f m * legendreCoeff h m := hsum_norm.of_norm
  have hpart (n : ℕ) :
      ∑ m ∈ Finset.range n, legendreCoeff f m * legendreCoeff h m =
        ∫ x in (0 : ℝ)..1, legendreProj n f x * h x := by
    have hfun : (fun x : ℝ ↦ legendreProj n f x * h x) = fun x : ℝ ↦
        ∑ m ∈ Finset.range n, legendreCoeff f m * (h x * shiftedLegendreOrthonormal m x) := by
      ext x; rw [legendreProj_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint (m : ℕ) : IntervalIntegrable
        (fun x : ℝ ↦ legendreCoeff f m * (h x * shiftedLegendreOrthonormal m x)) volume 0 1 :=
      ((hh.mul (continuous_shiftedLegendreOrthonormal m).continuousOn).intervalIntegrable_of_Icc
        zero_le_one).const_mul _
    rw [hfun, intervalIntegral.integral_finsetSum fun m _ ↦ hint m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← legendreCoeff_def]
  have hdiff_tendsto :
      Tendsto (fun n : ℕ ↦
          ‖(∫ x in (0 : ℝ)..1, legendreProj n f x * h x) - ∫ x in (0 : ℝ)..1, f x * h x‖)
        atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦
        Real.sqrt (∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..1, (h x) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          Real.sqrt (∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_integral_sub_legendreProj_sq hf)
      rw [Real.sqrt_zero] at h1
      simpa using h1.mul_const (Real.sqrt (∫ x in (0 : ℝ)..1, (h x) ^ 2))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound
    have hfh : IntervalIntegrable (fun x ↦ f x * h x) volume 0 1 :=
      (hf.mul hh).intervalIntegrable_of_Icc zero_le_one
    have hph : IntervalIntegrable (fun x ↦ legendreProj n f x * h x) volume 0 1 :=
      ((continuous_legendreProj n f).continuousOn.mul hh).intervalIntegrable_of_Icc zero_le_one
    have hsub : (∫ x in (0 : ℝ)..1, legendreProj n f x * h x) - ∫ x in (0 : ℝ)..1, f x * h x =
        -(∫ x in (0 : ℝ)..1, (f x - legendreProj n f x) * h x) := by
      rw [← intervalIntegral.integral_sub hph hfh, ← intervalIntegral.integral_neg]
      congr 1; ext x; ring
    rw [Real.norm_eq_abs, hsub, abs_neg]
    exact abs_intervalIntegral_mul_le_sqrt_Icc
      (((hf.sub (continuous_legendreProj n f).continuousOn).pow 2).intervalIntegrable_of_Icc
        zero_le_one)
      ((hh.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (((hf.sub (continuous_legendreProj n f).continuousOn).mul hh).intervalIntegrable_of_Icc
        zero_le_one)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.range n, legendreCoeff f m * legendreCoeff h m)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x * h x)) := by
    simp_rw [hpart]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff_tendsto
  have htsum : ∑' m : ℕ, legendreCoeff f m * legendreCoeff h m = ∫ x in (0 : ℝ)..1, f x * h x :=
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim
  exact htsum ▸ hsum.hasSum

/-- **Unconditional $L^2([0, 1])$ Legendre–Fourier Parseval expansion**: for every `f : ℝ → ℝ`
and `g : ℝ → ℂ` continuous on `[0, 1]`, the series
`∑' m, legendreCoeff f m * ∫ x in 0..1, shiftedLegendreOrthonormal m x * g x` converges
unconditionally (`HasSum`) to `∫ x in 0..1, f x * g x`. -/
theorem hasSum_legendreCoeff_mul_integral {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    HasSum
      (fun m : ℕ ↦
        (legendreCoeff f m : ℂ) *
          ∫ x in (0 : ℝ)..1, (shiftedLegendreOrthonormal m x : ℂ) * g x)
      (∫ x in (0 : ℝ)..1, (f x : ℂ) * g x) := by
  let gRe : ℝ → ℝ := fun x ↦ (g x).re
  let gIm : ℝ → ℝ := fun x ↦ (g x).im
  have hgRe : ContinuousOn gRe (Set.Icc (0 : ℝ) 1) := Complex.continuous_re.comp_continuousOn hg
  have hgIm : ContinuousOn gIm (Set.Icc (0 : ℝ) 1) := Complex.continuous_im.comp_continuousOn hg
  have hRe := (hasSum_legendreCoeff_mul_real hf hgRe).map
    Complex.ofRealCLM.toAddMonoidHom Complex.continuous_ofReal
  have hIm := ((hasSum_legendreCoeff_mul_real hf hgIm).map
    Complex.ofRealCLM.toAddMonoidHom Complex.continuous_ofReal).mul_left Complex.I
  have hsum := hRe.add hIm
  change HasSum
    (fun m : ℕ ↦ ((legendreCoeff f m * legendreCoeff gRe m : ℝ) : ℂ) +
      Complex.I * ((legendreCoeff f m * legendreCoeff gIm m : ℝ) : ℂ))
    (((∫ x in (0 : ℝ)..1, f x * gRe x : ℝ) : ℂ) +
      Complex.I * ((∫ x in (0 : ℝ)..1, f x * gIm x : ℝ) : ℂ)) at hsum
  have hsplit_g (x : ℝ) : g x = (gRe x : ℂ) + Complex.I * (gIm x : ℂ) := by
    rw [mul_comm Complex.I]; exact (Complex.re_add_im (g x)).symm
  have htarget :
      ((∫ x in (0 : ℝ)..1, f x * gRe x : ℝ) : ℂ) +
          Complex.I * ((∫ x in (0 : ℝ)..1, f x * gIm x : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..1, (f x : ℂ) * g x := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ) * (gRe x : ℂ)) volume 0 1 :=
      ((Complex.continuous_ofReal.comp_continuousOn hf).mul
        (Complex.continuous_ofReal.comp_continuousOn hgRe)).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable (fun x : ℝ ↦ Complex.I * ((f x : ℂ) * (gIm x : ℂ))) volume 0 1 :=
      (((Complex.continuous_ofReal.comp_continuousOn hf).mul
        (Complex.continuous_ofReal.comp_continuousOn hgIm)).intervalIntegrable_of_Icc
          zero_le_one).const_mul Complex.I
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul]
    simp_rw [Complex.ofReal_mul]
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hsplit_g x]; ring
  rw [htarget] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have h1 : IntervalIntegrable
      (fun x : ℝ ↦ (shiftedLegendreOrthonormal m x : ℂ) * (gRe x : ℂ)) volume 0 1 :=
    ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_shiftedLegendreOrthonormal m).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hgRe)).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ Complex.I * ((shiftedLegendreOrthonormal m x : ℂ) * (gIm x : ℂ)))
      volume 0 1 :=
    (((Complex.continuous_ofReal.comp_continuousOn
        (continuous_shiftedLegendreOrthonormal m).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hgIm)).intervalIntegrable_of_Icc
        zero_le_one).const_mul Complex.I
  have hint :
      ∫ x in (0 : ℝ)..1, (shiftedLegendreOrthonormal m x : ℂ) * g x =
        (legendreCoeff gRe m : ℂ) + Complex.I * (legendreCoeff gIm m : ℂ) := by
    have heq : (fun x : ℝ ↦ (shiftedLegendreOrthonormal m x : ℂ) * g x) = fun x : ℝ ↦
        (shiftedLegendreOrthonormal m x : ℂ) * (gRe x : ℂ) +
          Complex.I * ((shiftedLegendreOrthonormal m x : ℂ) * (gIm x : ℂ)) := by
      ext x; rw [hsplit_g x]; ring
    rw [heq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    simp_rw [← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    rw [legendreCoeff_def, legendreCoeff_def]
    simp_rw [mul_comm (shiftedLegendreOrthonormal m _)]
  rw [hint]
  push_cast; ring

/-- **Unconditional $L^2([-1, 1])$ Legendre–Fourier Parseval expansion**: for every `F : ℝ → ℝ`
and `G : ℝ → ℂ` continuous on `[-1, 1]`, the series over Legendre modes on `[-1, 1]` converges
unconditionally (`HasSum`) to `∫ t in -1..1, F t * G t`. -/
theorem hasSum_legendreCoeff_Icc_neg_one_one_mul_integral {F : ℝ → ℝ} {G : ℝ → ℂ}
    (hF : ContinuousOn F (Set.Icc (-1 : ℝ) 1))
    (hG : ContinuousOn G (Set.Icc (-1 : ℝ) 1)) :
    HasSum
      (fun n : ℕ ↦
        (((2 * (n : ℝ) + 1) / 2 * ∫ t in (-1 : ℝ)..1, F t * (legendre n).eval t : ℝ) : ℂ) *
          ∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * G t)
      (∫ t in (-1 : ℝ)..1, (F t : ℂ) * G t) := by
  let f : ℝ → ℝ := fun x ↦ F (2 * x - 1)
  let g : ℝ → ℂ := fun x ↦ G (2 * x - 1)
  have hmap : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * x - 1 ∈ Set.Icc (-1 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    hF.comp (by fun_prop : Continuous fun x : ℝ ↦ 2 * x - 1).continuousOn hmap
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    hG.comp (by fun_prop : Continuous fun x : ℝ ↦ 2 * x - 1).continuousOn hmap
  have hsum := (hasSum_legendreCoeff_mul_integral hf hg).mul_left (2 : ℂ)
  have htarget : (2 : ℂ) * ∫ x in (0 : ℝ)..1, (f x : ℂ) * g x =
      ∫ t in (-1 : ℝ)..1, (F t : ℂ) * G t := by
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun t : ℝ ↦ (F t : ℂ) * G t) (a := (0 : ℝ)) (b := 1) two_ne_zero 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat] at hsub
    dsimp only [f, g]
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [htarget] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hcF : legendreCoeff f n =
      Real.sqrt (2 * (n : ℝ) + 1) *
        ((2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, F t * (legendre n).eval t) := by
    rw [legendreCoeff_eq_sqrt_mul_legendreIP, legendreIP_def]
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun t : ℝ ↦ F t * (legendre n).eval t) (a := (0 : ℝ)) (b := 1) two_ne_zero 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
    dsimp only [f]
    rw [hsub]
  have hcG :
      ∫ x in (0 : ℝ)..1, (shiftedLegendreOrthonormal n x : ℂ) * g x =
        (Real.sqrt (2 * (n : ℝ) + 1) : ℂ) *
          ((2 : ℂ)⁻¹ * ∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * G t) := by
    have heq : (fun x : ℝ ↦ (shiftedLegendreOrthonormal n x : ℂ) * g x) = fun x : ℝ ↦
        (Real.sqrt (2 * (n : ℝ) + 1) : ℂ) *
          ((((legendre n).eval (2 * x - 1) : ℝ) : ℂ) * G (2 * x - 1)) := by
      ext x; rw [shiftedLegendreOrthonormal_apply, Complex.ofReal_mul]; dsimp [g]; ring
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun t : ℝ ↦ (((legendre n).eval t : ℝ) : ℂ) * G t) (a := (0 : ℝ)) (b := 1) two_ne_zero 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat] at hsub
    rw [heq, intervalIntegral.integral_const_mul, hsub]
  rw [hcF, hcG]
  have hsq : Real.sqrt (2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1) = 2 * (n : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  have hsqC : (Real.sqrt (2 * (n : ℝ) + 1) : ℂ) * (Real.sqrt (2 * (n : ℝ) + 1) : ℂ) =
      (2 * (n : ℂ) + 1) := by
    rw [← Complex.ofReal_mul, hsq]; push_cast; rfl
  push_cast
  have hmerge :
      (2 : ℂ) * ((Real.sqrt (2 * (n : ℝ) + 1) : ℂ) *
          ((2 : ℂ)⁻¹ * ((∫ t in (-1 : ℝ)..1, F t * (legendre n).eval t : ℝ) : ℂ)) *
        ((Real.sqrt (2 * (n : ℝ) + 1) : ℂ) *
          ((2 : ℂ)⁻¹ * ∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * G t))) =
        ((Real.sqrt (2 * (n : ℝ) + 1) : ℂ) * (Real.sqrt (2 * (n : ℝ) + 1) : ℂ)) *
          (2 : ℂ)⁻¹ * ((∫ t in (-1 : ℝ)..1, F t * (legendre n).eval t : ℝ) : ℂ) *
          ∫ t in (-1 : ℝ)..1, (((legendre n).eval t : ℝ) : ℂ) * G t := by ring
  rw [hmerge, hsqC]; ring

/-- **Legendre–spherical-Bessel plane-wave Fourier expansion** on `[-1, 1]`: for every
`F : ℝ → ℝ` continuous on `[-1, 1]` and every `z : ℂ`,
`∑' n, ((2n + 1)/2 ∫_{-1}^1 F(t) P_n(t) dt) * (2 i^n j_n(z)) = ∫_{-1}^1 F(t) e^{i z t} dt`. -/
theorem hasSum_legendreCoeff_mul_sphericalBesselJ {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-1 : ℝ) 1)) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (((2 * (n : ℝ) + 1) / 2 * ∫ t in (-1 : ℝ)..1, F t * (legendre n).eval t : ℝ) : ℂ) *
          (2 * Complex.I ^ n * Complex.sphericalBesselJ n z))
      (∫ t in (-1 : ℝ)..1, (F t : ℂ) * Complex.exp (Complex.I * z * t)) := by
  have h := hasSum_legendreCoeff_Icc_neg_one_one_mul_integral hF
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ))).continuousOn
  refine h.congr_fun fun n ↦ ?_
  rw [integral_legendre_mul_cexp n z]

/-- **Legendre–Bessel half-integer plane-wave Fourier expansion** on `[-1, 1]`: for every
`F : ℝ → ℝ` continuous on `[-1, 1]` and every `k > 0`, the series
`∑' n, ((2n + 1)/2 ∫_{-1}^1 F(t) P_n(t) dt) * (i^n √(2π / k) J_{n + 1/2}(k))` converges
unconditionally (`HasSum`) to `∫_{-1}^1 F(t) e^{i k t} dt`. -/
theorem hasSum_legendreCoeff_mul_besselJ_add_one_half {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-1 : ℝ) 1)) {k : ℝ} (hk : 0 < k) :
    HasSum
      (fun n : ℕ ↦
        (((2 * (n : ℝ) + 1) / 2 * ∫ t in (-1 : ℝ)..1, F t * (legendre n).eval t : ℝ) : ℂ) *
          (Complex.I ^ n * (Real.sqrt (2 * Real.pi / k) : ℂ) *
            (Real.besselJ ((n : ℝ) + 1 / 2) k : ℂ)))
      (∫ t in (-1 : ℝ)..1, (F t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * t)) := by
  have h := hasSum_legendreCoeff_Icc_neg_one_one_mul_integral hF
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))).continuousOn
  refine h.congr_fun fun n ↦ ?_
  rw [integral_legendre_mul_cexp_of_pos n hk]

/-! ### Benchmark evaluations and sharpness witnesses -/

/-- Benchmark evaluation of the Rayleigh plane-wave integral at `n = 0, z = 1`. -/
theorem integral_legendre_zero_mul_cexp_one :
    ∫ t in (-1 : ℝ)..1, (((legendre 0).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * 1 * t) =
      2 * Complex.sin 1 := by
  rw [integral_legendre_mul_cexp 0 1, pow_zero, mul_one,
    Complex.sphericalBesselJ_zero_eq one_ne_zero, div_one]

/-- Benchmark evaluation of the Rayleigh plane-wave integral at `n = 1, z = 1`. -/
theorem integral_legendre_one_mul_cexp_one :
    ∫ t in (-1 : ℝ)..1, (((legendre 1).eval t : ℝ) : ℂ) * Complex.exp (Complex.I * 1 * t) =
      2 * Complex.I * (Complex.sin 1 - Complex.cos 1) := by
  rw [integral_legendre_mul_cexp 1 1, pow_one, Complex.sphericalBesselJ_one_eq one_ne_zero,
    one_pow, div_one, div_one]

/-- Benchmark specialization of `hasSum_legendreCoeff_mul_besselJ_add_one_half` to `F = 1`,
recovering `∫_{-1}^1 e^{i k t} dt = √(2π / k) J_{1/2}(k)` for `k > 0`. -/
theorem hasSum_legendreCoeff_const_one_mul_besselJ {k : ℝ} (hk : 0 < k) :
    (Real.sqrt (2 * Real.pi / k) : ℂ) * (Real.besselJ (1 / 2) k : ℂ) =
      ∫ t in (-1 : ℝ)..1, (1 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * t) := by
  have h := hasSum_legendreCoeff_mul_besselJ_add_one_half (F := fun _ ↦ 1) continuousOn_const hk
  have hsingle : ∀ n : ℕ, n ≠ 0 →
      (((2 * (n : ℝ) + 1) / 2 * ∫ t in (-1 : ℝ)..1, (1 : ℝ) * (legendre n).eval t : ℝ) : ℂ) *
        (Complex.I ^ n * (Real.sqrt (2 * Real.pi / k) : ℂ) *
          (Real.besselJ ((n : ℝ) + 1 / 2) k : ℂ)) = 0 := by
    intro n hn
    have heq : (fun t : ℝ ↦ (1 : ℝ) * (legendre n).eval t) =
        fun t : ℝ ↦ (legendre 0).eval t * (legendre n).eval t := by
      ext t; simp [legendre_zero]
    rw [heq, integral_legendre_mul_legendre 0 n, ite_eq_right (Ne.symm hn)]
    simp
  have h0 :
      (((2 * ((0 : ℕ) : ℝ) + 1) / 2 * ∫ t in (-1 : ℝ)..1, (1 : ℝ) * (legendre 0).eval t : ℝ) : ℂ) *
        (Complex.I ^ 0 * (Real.sqrt (2 * Real.pi / k) : ℂ) *
          (Real.besselJ (((0 : ℕ) : ℝ) + 1 / 2) k : ℂ)) =
        (Real.sqrt (2 * Real.pi / k) : ℂ) * (Real.besselJ (1 / 2) k : ℂ) := by
    norm_num [legendre_zero]
  have hval := h.unique ((hasSum_ite_eq 0
      ((Real.sqrt (2 * Real.pi / k) : ℂ) * (Real.besselJ (1 / 2) k : ℂ))).congr_fun fun n ↦ ?_)
  · simpa using hval.symm
  · by_cases hn : n = 0
    · subst hn; simp only [ite_true]; exact h0
    · simp only [hn, ite_false]; exact hsingle n hn

end Polynomial

namespace Real

/-- Compatibility check at order `n = 1, x = 1`: `Real.besselJ_natCast_add_one_half_eq 1`
agrees with `Real.besselJ_three_halves`. -/
theorem besselJ_three_halves_at_one_eq_sphericalBesselJ :
    Real.sqrt (2 / Real.pi) * (Complex.sphericalBesselJ 1 1).re =
      Real.sqrt (2 / Real.pi) * (Real.sin 1 - Real.cos 1) := by
  have h1 := besselJ_natCast_add_one_half_eq 1 zero_lt_one
  have h2 := besselJ_three_halves zero_lt_one
  rw [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Complex.ofReal_one] at h1
  rw [mul_one] at h1 h2
  rw [div_one] at h2
  rw [← h1, h2]

end Real

namespace Complex

/-- Sharpness witness for the `slitPlane` hypothesis in
`Complex.sphericalBesselJ_eq_besselJ_add_one_half`: at `z = -1 ∉ slitPlane`, the slit-plane
formula fails by a sign (`sin 1 ≠ -sin 1`). -/
theorem sphericalBesselJ_neg_one_ne_cpow_mul_besselJ :
    sphericalBesselJ 0 (-1 : ℂ) ≠
      ((Real.pi : ℂ) / (2 * (-1 : ℂ))) ^ (1 / 2 : ℂ) * besselJ ((0 : ℂ) + 1 / 2) (-1 : ℂ) := by
  have hneg : ∀ {a : ℝ}, 0 < a → (-(a : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) * Complex.I := by
    intro a ha
    have ha0 : -(a : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr ha.ne')
    have hlog : Complex.log (-(a : ℂ)) = (Real.log a : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [show -(a : ℂ) = (a : ℂ) * (-1 : ℂ) by ring,
        log_ofReal_mul ha (by norm_num : (-1 : ℂ) ≠ 0), log_neg_one]
    rw [cpow_def_of_ne_zero ha0, hlog, add_mul, exp_add,
      show (Real.log a : ℂ) * (1 / 2 : ℂ) = ((Real.log a * (1 / 2) : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_exp, ← Real.rpow_def_of_pos ha, ← Real.sqrt_eq_rpow,
      show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h1 : ((Real.pi : ℂ) / (2 * (-1 : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / 2) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) / (2 * (-1 : ℂ)) = -((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring]
    exact hneg (half_pos Real.pi_pos)
  have h2 : (2 * (-1 : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 / Real.pi) : ℂ) * Complex.I := by
    rw [show 2 * (-1 : ℂ) / (Real.pi : ℂ) = -((2 / Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact hneg (div_pos two_pos Real.pi_pos)
  have hb := besselJ_natCast_add_one_half_eq 0 (-1 : ℂ)
  rw [Nat.cast_zero] at hb
  rw [hb, ← mul_assoc, h1, h2]
  have hprod : ((Real.sqrt (Real.pi / 2) : ℂ) * Complex.I) *
      ((Real.sqrt (2 / Real.pi) : ℂ) * Complex.I) = -1 := by
    have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
        show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one]
    calc ((Real.sqrt (Real.pi / 2) : ℂ) * Complex.I) *
          ((Real.sqrt (2 / Real.pi) : ℂ) * Complex.I)
        = ((Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.I ^ 2 := by
            push_cast; ring
      _ = -1 := by rw [hsq, Complex.I_sq]; norm_num
  rw [hprod, neg_one_mul, sphericalBesselJ_zero_eq (by norm_num : (-1 : ℂ) ≠ 0),
    Complex.sin_neg, neg_div_neg_eq, div_one, ← Complex.ofReal_one, ← Complex.ofReal_sin]
  intro h
  have hre := congrArg Complex.re h
  simp only [neg_re, ofReal_re] at hre
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

end Complex

end

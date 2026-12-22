module

public import PaperLib.Analysis.SingularSturmLiouville.TransmutationRepresentation
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Legendre

/-!
# Neumann Series of Bessel Functions for Sturm–Liouville Solutions

This module develops the unconditional Neumann series of Bessel functions (NSBF) representations
for solutions of the Sturm–Liouville equation `-y'' + q(x) y = ρ² y` with `q ∈ L²((0, l]; ℂ)`
(`0 ≤ l`), proven under standard Lean axioms:

1. Fourier–Legendre moments `nsbfMomentEven` / `nsbfMomentOdd` of the Poulsen–Marchenko
   transmutation kernel `K(x, t)` and the alternating-sign NSBF coefficients
   `nsbfCosCoeff` (`(-1)^m β_{2m}(x)`) and `nsbfSinCoeff` (`(-1)^m β_{2m+1}(x)`).
2. Unconditional convergence (`HasSum`) of the NSBF expansions for the transmuted cosine solution
   `φ(ρ, x)` and the entire sinc solution `S(ρ, x)` (both in `ρ S(ρ, x)` form and in removable-
   singularity `dslope` form valid at `ρ = 0`), together with the corresponding identities for the
   Savchuk–Shkalikov fundamental basis `{C, S}` when `q` is real-valued.
3. Exact vanishing of all NSBF coefficients for the zero potential.

## References

* Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis, *Neumann series of
  Bessel functions in direct and inverse spherically symmetric transmission eigenvalue
  problems*, arXiv:2507.16554 (2025) (source licensed under CC BY 4.0).
-/

open Complex Filter MeasureTheory Set Topology

namespace SingularSturmLiouville

public section

/-! ### Fourier–Legendre Kernel Moments and NSBF Coefficients -/

/-- Even Fourier–Legendre moment
`β_{2m}(x) = (4m + 1) x ∫_{-1}^1 K(x, x s) P_{2m}(s) ds` of the Poulsen–Marchenko
transmutation kernel `K = transmutationKernel l q`. -/
noncomputable def nsbfMomentEven (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) : ℂ :=
  (4 * (m : ℂ) + 1) * (x : ℂ) *
    ∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
      (((Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ)

theorem nsbfMomentEven_def (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    nsbfMomentEven l q x m = (4 * (m : ℂ) + 1) * (x : ℂ) *
      ∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
        (((Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ) := by
  simp [nsbfMomentEven]

@[simp, grind =]
theorem nsbfMomentEven_zero_x (l : ℝ) (q : ℝ → ℂ) (m : ℕ) :
    nsbfMomentEven l q 0 m = 0 := by
  simp [nsbfMomentEven]

/-- Odd Fourier–Legendre moment
`β_{2m+1}(x) = (4m + 3) x ∫_{-1}^1 K(x, x s) P_{2m+1}(s) ds` of the Poulsen–Marchenko
transmutation kernel `K = transmutationKernel l q`. -/
noncomputable def nsbfMomentOdd (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) : ℂ :=
  (4 * (m : ℂ) + 3) * (x : ℂ) *
    ∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
      (((Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ)

theorem nsbfMomentOdd_def (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    nsbfMomentOdd l q x m = (4 * (m : ℂ) + 3) * (x : ℂ) *
      ∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
        (((Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ) := by
  simp [nsbfMomentOdd]

@[simp, grind =]
theorem nsbfMomentOdd_zero_x (l : ℝ) (q : ℝ → ℂ) (m : ℕ) :
    nsbfMomentOdd l q 0 m = 0 := by
  simp [nsbfMomentOdd]

/-- Cosine NSBF coefficient `g_m^{NSBF}(x) = (-1)^m β_{2m}(x)` appearing in
`φ(ρ, x) = cos(ρ x) + ∑' m, g_m^{NSBF}(x) j_{2m}(ρ x)`. -/
noncomputable def nsbfCosCoeff (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * nsbfMomentEven l q x m

theorem nsbfCosCoeff_def (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    nsbfCosCoeff l q x m = (-1 : ℂ) ^ m * nsbfMomentEven l q x m := by
  simp [nsbfCosCoeff]

@[simp, grind =]
theorem nsbfCosCoeff_zero_x (l : ℝ) (q : ℝ → ℂ) (m : ℕ) :
    nsbfCosCoeff l q 0 m = 0 := by
  simp [nsbfCosCoeff]

/-- Sine NSBF coefficient `s_m^{NSBF}(x) = (-1)^m β_{2m+1}(x)` appearing in
`ρ S(ρ, x) = sin(ρ x) + ∑' m, s_m^{NSBF}(x) j_{2m+1}(ρ x)`. -/
noncomputable def nsbfSinCoeff (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * nsbfMomentOdd l q x m

theorem nsbfSinCoeff_def (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    nsbfSinCoeff l q x m = (-1 : ℂ) ^ m * nsbfMomentOdd l q x m := by
  simp [nsbfSinCoeff]

@[simp, grind =]
theorem nsbfSinCoeff_zero_x (l : ℝ) (q : ℝ → ℂ) (m : ℕ) :
    nsbfSinCoeff l q 0 m = 0 := by
  simp [nsbfSinCoeff]

theorem nsbfMomentEven_eq_integral_div (l : ℝ) (q : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    nsbfMomentEven l q x m = (4 * (m : ℂ) + 1) *
      ∫ t in (-x)..x, transmutationKernel l q x t *
        (((Polynomial.legendre (2 * m)).eval (t / x) : ℝ) : ℂ) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ transmutationKernel l q x t *
      (((Polynomial.legendre (2 * m)).eval (t / x) : ℝ) : ℂ)) (a := -1) (b := 1) hx
  simp only [mul_neg, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
  have hcongr : (∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
      (((Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ)) =
      (x : ℂ)⁻¹ * ∫ t in (-x)..x, transmutationKernel l q x t *
        (((Polynomial.legendre (2 * m)).eval (t / x) : ℝ) : ℂ) := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_div_cancel_left₀ s hx]
  rw [nsbfMomentEven_def, hcongr]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hxc]

theorem nsbfMomentOdd_eq_integral_div (l : ℝ) (q : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    nsbfMomentOdd l q x m = (4 * (m : ℂ) + 3) *
      ∫ t in (-x)..x, transmutationKernel l q x t *
        (((Polynomial.legendre (2 * m + 1)).eval (t / x) : ℝ) : ℂ) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ transmutationKernel l q x t *
      (((Polynomial.legendre (2 * m + 1)).eval (t / x) : ℝ) : ℂ)) (a := -1) (b := 1) hx
  simp only [mul_neg, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
  have hcongr : (∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
      (((Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ)) =
      (x : ℂ)⁻¹ * ∫ t in (-x)..x, transmutationKernel l q x t *
        (((Polynomial.legendre (2 * m + 1)).eval (t / x) : ℝ) : ℂ) := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [mul_div_cancel_left₀ s hx]
  rw [nsbfMomentOdd_def, hcongr]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hxc]

theorem nsbfMomentEven_zero (l : ℝ) (q : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    nsbfMomentEven l q x 0 = transmutedCos l q 0 x - 1 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [transmutedCos_zero]
  · rw [nsbfMomentEven_eq_integral_div l q hx_pos.ne' 0, transmutedCos_apply]
    simp

theorem nsbfCosCoeff_zero (l : ℝ) (q : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    nsbfCosCoeff l q x 0 = transmutedCos l q 0 x - 1 := by
  rw [nsbfCosCoeff_def, pow_zero, one_mul, nsbfMomentEven_zero l q hx]

theorem nsbfMomentOdd_zero (l : ℝ) (q : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    nsbfMomentOdd l q x 0 = 3 * (transmutedSinc l q 0 x / (x : ℂ) - 1) := by
  rw [nsbfMomentOdd_eq_integral_div l q hx.ne' 0, transmutedSinc_zero_spectral]
  simp only [Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_one, Polynomial.eval_X,
    Complex.ofReal_div]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hdiv : (∫ t in (-x)..x, transmutationKernel l q x t * ((t : ℂ) / (x : ℂ))) =
      (∫ t in (-x)..x, transmutationKernel l q x t * (t : ℂ)) / (x : ℂ) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiv]
  field_simp [hxc]
  ring

theorem nsbfSinCoeff_zero (l : ℝ) (q : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    nsbfSinCoeff l q x 0 = 3 * (transmutedSinc l q 0 x / (x : ℂ) - 1) := by
  rw [nsbfSinCoeff_def, pow_zero, one_mul, nsbfMomentOdd_zero l q hx]

theorem nsbfMomentEven_conj (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    starRingEnd ℂ (nsbfMomentEven l q x m) =
      nsbfMomentEven l (fun t ↦ starRingEnd ℂ (q t)) x m := by
  rw [nsbfMomentEven_def, nsbfMomentEven_def]
  simp only [map_mul, map_add, map_one, map_ofNat, map_natCast, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [transmutationKernel_conj]

theorem nsbfMomentOdd_conj (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    starRingEnd ℂ (nsbfMomentOdd l q x m) =
      nsbfMomentOdd l (fun t ↦ starRingEnd ℂ (q t)) x m := by
  rw [nsbfMomentOdd_def, nsbfMomentOdd_def]
  simp only [map_mul, map_add, map_ofNat, map_natCast, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [transmutationKernel_conj]

theorem nsbfCosCoeff_conj (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    starRingEnd ℂ (nsbfCosCoeff l q x m) =
      nsbfCosCoeff l (fun t ↦ starRingEnd ℂ (q t)) x m := by
  rw [nsbfCosCoeff_def, nsbfCosCoeff_def, map_mul, map_pow, map_neg, map_one,
    nsbfMomentEven_conj]

theorem nsbfSinCoeff_conj (l : ℝ) (q : ℝ → ℂ) (x : ℝ) (m : ℕ) :
    starRingEnd ℂ (nsbfSinCoeff l q x m) =
      nsbfSinCoeff l (fun t ↦ starRingEnd ℂ (q t)) x m := by
  rw [nsbfSinCoeff_def, nsbfSinCoeff_def, map_mul, map_pow, map_neg, map_one,
    nsbfMomentOdd_conj]

theorem nsbfCosCoeff_im_eq_zero (l : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    (nsbfCosCoeff l (fun t ↦ (q t : ℂ)) x m).im = 0 := by
  rw [← Complex.conj_eq_iff_im, nsbfCosCoeff_conj]
  simp only [Complex.conj_ofReal]

theorem nsbfSinCoeff_im_eq_zero (l : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    (nsbfSinCoeff l (fun t ↦ (q t : ℂ)) x m).im = 0 := by
  rw [← Complex.conj_eq_iff_im, nsbfSinCoeff_conj]
  simp only [Complex.conj_ofReal]

/-! ### Trigonometric Legendre Integrals and Complex Fourier–Legendre Expansions -/

private lemma continuous_legendre_eval (n : ℕ) :
    Continuous (fun t : ℝ ↦ (Polynomial.legendre n).eval t) := by
  rw [show (fun t : ℝ ↦ (Polynomial.legendre n).eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range ((Polynomial.legendre n).natDegree + 1),
        (Polynomial.legendre n).coeff i * t ^ i from
    funext fun t ↦ (Polynomial.legendre n).eval_eq_sum_range t]
  fun_prop

private lemma sphericalBesselJ_neg (n : ℕ) (z : ℂ) :
    Complex.sphericalBesselJ n (-z) = (-1 : ℂ) ^ n * Complex.sphericalBesselJ n z := by
  have h1 := Complex.hasSum_sphericalBesselJ n (-z)
  have h2 := (Complex.hasSum_sphericalBesselJ n z).mul_left ((-1 : ℂ) ^ n)
  have hfun : (fun k : ℕ ↦ (-1 : ℂ) ^ n * Complex.sphericalBesselJTerm n k z) =
      fun k : ℕ ↦ Complex.sphericalBesselJTerm n k (-z) := by
    ext k
    simp only [Complex.sphericalBesselJTerm_def]
    rw [show (-z) ^ (n + 2 * k) = (-1 : ℂ) ^ (n + 2 * k) * z ^ (n + 2 * k) by
        rw [← mul_pow, neg_one_mul],
      show (-1 : ℂ) ^ (n + 2 * k) = (-1 : ℂ) ^ n by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]]
    ring
  rw [hfun] at h2
  exact h1.unique h2

private lemma pow_two_mul_I (m : ℕ) : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by
  rw [pow_mul, Complex.I_sq]

private lemma integral_legendre_mul_cos_even (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
      Complex.cos (z * (t : ℂ)) =
      2 * (-1 : ℂ) ^ m * Complex.sphericalBesselJ (2 * m) z := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m) (-z)
  rw [sphericalBesselJ_neg, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow, one_mul] at hneg
  have hadd := congrArg (· / (2 : ℂ)) (congrArg₂ (· + ·) hpos hneg)
  have hlegC : Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_div] at hadd
  have hcongr : ∫ t in (-1 : ℝ)..1,
      ((((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ)) +
        (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ))) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.cos (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.cos]
    have he1 : Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I := by ring
    have he2 : Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I := by ring
    rw [he1, he2]
    ring
  rw [hcongr, pow_two_mul_I] at hadd
  simpa [mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using hadd

private lemma integral_legendre_mul_cos_odd (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
      Complex.cos (z * (t : ℂ)) = 0 := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m + 1) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m + 1) (-z)
  rw [sphericalBesselJ_neg, pow_add (-1 : ℂ) (2 * m) 1, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow,
    one_mul, pow_one] at hneg
  have hadd := congrArg (· / (2 : ℂ)) (congrArg₂ (· + ·) hpos hneg)
  have hlegC :
      Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m + 1))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_div] at hadd
  have hcongr : ∫ t in (-1 : ℝ)..1,
      ((((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ)) +
        (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ))) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.cos (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.cos]
    have he1 : Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I := by ring
    have he2 : Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I := by ring
    rw [he1, he2]
    ring
  rw [hcongr] at hadd
  simpa using hadd

private lemma integral_legendre_mul_sin_even (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
      Complex.sin (z * (t : ℂ)) = 0 := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m) (-z)
  rw [sphericalBesselJ_neg, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow, one_mul] at hneg
  have hsub := congrArg (fun w : ℂ ↦ w * Complex.I / 2) (congrArg₂ (· - ·) hneg hpos)
  have hlegC : Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_div] at hsub
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ)) -
        (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ))) * Complex.I) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.sin (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.sin]
    have he1 : Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I := by ring
    have he2 : Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I := by ring
    rw [he1, he2]
    ring
  rw [hcongr] at hsub
  simpa using hsub

private lemma integral_legendre_mul_sin_odd (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
      Complex.sin (z * (t : ℂ)) =
      2 * (-1 : ℂ) ^ m * Complex.sphericalBesselJ (2 * m + 1) z := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m + 1) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m + 1) (-z)
  rw [sphericalBesselJ_neg, pow_add (-1 : ℂ) (2 * m) 1, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow,
    one_mul, pow_one] at hneg
  have hsub := congrArg (fun w : ℂ ↦ w * Complex.I / 2) (congrArg₂ (· - ·) hneg hpos)
  have hlegC :
      Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m + 1))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_div] at hsub
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ)) -
        (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ))) * Complex.I) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.sin (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.sin]
    have he1 : Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I := by ring
    have he2 : Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I := by ring
    rw [he1, he2]
    ring
  rw [hcongr, pow_succ, pow_two_mul_I] at hsub
  rw [hsub]
  linear_combination -2 * (-1 : ℂ) ^ m * Complex.sphericalBesselJ (2 * m + 1) z * Complex.I_sq

private lemma hasSum_legendreCoeff_Icc_neg_one_one_complex {F G : ℝ → ℂ}
    (hF : ContinuousOn F (Icc (-1 : ℝ) 1)) (hG : ContinuousOn G (Icc (-1 : ℝ) 1)) :
    HasSum (fun n : ℕ ↦
        (((2 * (n : ℂ) + 1) / 2 * ∫ t in (-1 : ℝ)..1,
          F t * (((Polynomial.legendre n).eval t : ℝ) : ℂ)) *
          ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre n).eval t : ℝ) : ℂ) * G t))
      (∫ t in (-1 : ℝ)..1, F t * G t) := by
  let FRe : ℝ → ℝ := fun t ↦ (F t).re
  let FIm : ℝ → ℝ := fun t ↦ (F t).im
  have hFRe : ContinuousOn FRe (Icc (-1 : ℝ) 1) := Complex.continuous_re.comp_continuousOn hF
  have hFIm : ContinuousOn FIm (Icc (-1 : ℝ) 1) := Complex.continuous_im.comp_continuousOn hF
  have hRe := Polynomial.hasSum_legendreCoeff_Icc_neg_one_one_mul_integral hFRe hG
  have hIm := (Polynomial.hasSum_legendreCoeff_Icc_neg_one_one_mul_integral hFIm hG).mul_left
    Complex.I
  have hsum := hRe.add hIm
  have hFG_int : ∫ t in (-1 : ℝ)..1, F t * G t =
      (∫ t in (-1 : ℝ)..1, (FRe t : ℂ) * G t) +
        Complex.I * ∫ t in (-1 : ℝ)..1, (FIm t : ℂ) * G t := by
    have h1 : IntervalIntegrable (fun t ↦ (FRe t : ℂ) * G t) volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp_continuousOn hFRe).mul hG).intervalIntegrable_of_Icc
        (by norm_num)
    have h2 : IntervalIntegrable (fun t ↦ Complex.I * ((FIm t : ℂ) * G t)) volume (-1) 1 :=
      (((Complex.continuous_ofReal.comp_continuousOn hFIm).mul hG).intervalIntegrable_of_Icc
        (by norm_num)).const_mul Complex.I
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hF_split : F t = (FRe t : ℂ) + Complex.I * (FIm t : ℂ) := by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (F t)).symm
    rw [hF_split]; ring
  rw [← hFG_int] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hP1 : IntervalIntegrable
      (fun t : ℝ ↦ ((FRe t * (Polynomial.legendre n).eval t : ℝ) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hFRe.mul (continuous_legendre_eval n).continuousOn)).intervalIntegrable_of_Icc (by norm_num)
  have hP2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * ((FIm t * (Polynomial.legendre n).eval t : ℝ) : ℂ))
      volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (hFIm.mul (continuous_legendre_eval n).continuousOn)).intervalIntegrable_of_Icc
        (by norm_num)).const_mul Complex.I
  have hFP : ∫ t in (-1 : ℝ)..1, F t * (((Polynomial.legendre n).eval t : ℝ) : ℂ) =
      ((∫ t in (-1 : ℝ)..1, FRe t * (Polynomial.legendre n).eval t : ℝ) : ℂ) +
        Complex.I * ((∫ t in (-1 : ℝ)..1, FIm t * (Polynomial.legendre n).eval t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hP1 hP2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hF_split : F t = (FRe t : ℂ) + Complex.I * (FIm t : ℂ) := by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (F t)).symm
    rw [hF_split]; push_cast; ring
  rw [hFP]
  push_cast
  ring

private lemma hasSum_of_even_zero {f : ℕ → ℂ} {s : ℂ}
    (h : HasSum f s) (hodd : ∀ m : ℕ, f (2 * m + 1) = 0) :
    HasSum (fun m : ℕ ↦ f (2 * m)) s := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by dsimp at hab; omega
  refine (hinj.hasSum_iff fun k hk ↦ ?_).mpr h
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact (hk ⟨m, by dsimp; omega⟩).elim
  · rw [hm]; exact hodd m

private lemma hasSum_of_odd_zero {f : ℕ → ℂ} {s : ℂ}
    (h : HasSum f s) (heven : ∀ m : ℕ, f (2 * m) = 0) :
    HasSum (fun m : ℕ ↦ f (2 * m + 1)) s := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) :=
    fun a b hab ↦ by dsimp at hab; omega
  refine (hinj.hasSum_iff fun k hk ↦ ?_).mpr h
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show k = 2 * m by omega]; exact heven m
  · exact (hk ⟨m, by dsimp; omega⟩).elim

private lemma continuousOn_kernel_slice {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ContinuousOn (fun s : ℝ ↦ transmutationKernel l q x (x * s)) (Icc (-1 : ℝ) 1) := by
  have hk := continuousOn_transmutationKernel hl hq
  let g : ℝ → ℝ × ℝ := fun s ↦ (x, x * s)
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    (continuous_const.prodMk (continuous_const.mul continuous_id)).continuousOn
  exact hk.comp hg fun s hs ↦ ⟨hx, ⟨by nlinarith [hs.1, hx.1], by nlinarith [hs.2, hx.1]⟩⟩

/-! ### Unconditional NSBF Expansions for `transmutedCos`, `transmutedSinc`, `fundC`, `fundS` -/

/-- **Unconditional NSBF expansion of `φ(ρ, x)`**: for any `0 ≤ l`, `q ∈ L²(0, l)`, `ρ : ℂ`,
and `x ∈ [0, l]`,
`∑' m, nsbfCosCoeff l q x m * j_{2m}(ρ x) = φ(ρ, x) - cos(ρ x)`. -/
theorem hasSum_transmutedCos_sphericalBesselJ {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    HasSum (fun m : ℕ ↦ nsbfCosCoeff l q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)))
      (transmutedCos l q ρ x - Complex.cos (ρ * (x : ℂ))) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp [transmutedCos_zero, hasSum_zero]
  · have hF := continuousOn_kernel_slice hl hq hx
    have hG : ContinuousOn (fun s : ℝ ↦ Complex.cos (ρ * (x : ℂ) * (s : ℂ))) (Icc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn
    have hsum := (hasSum_legendreCoeff_Icc_neg_one_one_complex hF hG).mul_left (x : ℂ)
    have htarget : (x : ℂ) * ∫ s in (-1 : ℝ)..1,
        transmutationKernel l q x (x * s) * Complex.cos (ρ * (x : ℂ) * (s : ℂ)) =
        transmutedCos l q ρ x - Complex.cos (ρ * (x : ℂ)) := by
      have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun t : ℝ ↦ transmutationKernel l q x t * Complex.cos (ρ * (t : ℂ)))
        (a := -1) (b := 1) hx_pos.ne'
      simp only [mul_neg, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
      have heq : (∫ s in (-1 : ℝ)..1,
          transmutationKernel l q x (x * s) * Complex.cos (ρ * (x : ℂ) * (s : ℂ))) =
          (x : ℂ)⁻¹ * ∫ t in (-x)..x, transmutationKernel l q x t * Complex.cos (ρ * (t : ℂ)) := by
        rw [← hsub]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        push_cast; ring_nf
      rw [heq, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), one_mul,
        transmutedCos_apply]
      ring
    rw [htarget] at hsum
    have heven := hasSum_of_even_zero hsum fun m ↦ by
      rw [integral_legendre_mul_cos_odd m (ρ * (x : ℂ)), mul_zero, mul_zero]
    refine heven.congr_fun fun m ↦ ?_
    rw [integral_legendre_mul_cos_even m (ρ * (x : ℂ)), nsbfCosCoeff_def, nsbfMomentEven_def]
    push_cast
    ring

/-- **Pointwise NSBF series formula for `φ(ρ, x)`**. -/
theorem transmutedCos_eq_cos_add_tsum {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    transmutedCos l q ρ x = Complex.cos (ρ * (x : ℂ)) +
      ∑' m : ℕ, nsbfCosCoeff l q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)) := by
  have h := (hasSum_transmutedCos_sphericalBesselJ hl hq ρ hx).tsum_eq
  rw [h]; ring

/-- **Unconditional NSBF expansion of `ρ S(ρ, x)`**: for any `0 ≤ l`, `q ∈ L²(0, l)`, `ρ : ℂ`,
and `x ∈ [0, l]`,
`∑' m, nsbfSinCoeff l q x m * j_{2m+1}(ρ x) = ρ S(ρ, x) - sin(ρ x)`. -/
theorem hasSum_mul_transmutedSinc_sphericalBesselJ {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    HasSum
      (fun m : ℕ ↦ nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))
      (ρ * transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ))) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp [transmutedSinc_zero, Complex.sphericalBesselJ_succ_zero_arg, hasSum_zero]
  · have hF := continuousOn_kernel_slice hl hq hx
    have hG : ContinuousOn (fun s : ℝ ↦ Complex.sin (ρ * (x : ℂ) * (s : ℂ))) (Icc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn
    have hsum := (hasSum_legendreCoeff_Icc_neg_one_one_complex hF hG).mul_left (x : ℂ)
    have htarget : (x : ℂ) * ∫ s in (-1 : ℝ)..1,
        transmutationKernel l q x (x * s) * Complex.sin (ρ * (x : ℂ) * (s : ℂ)) =
        ρ * transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ)) := by
      rcases eq_or_ne ρ 0 with rfl | hρ
      · simp
      · have hsub := intervalIntegral.integral_comp_mul_left
          (f := fun t : ℝ ↦ transmutationKernel l q x t * Complex.sin (ρ * (t : ℂ)))
          (a := -1) (b := 1) hx_pos.ne'
        simp only [mul_neg, mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
        have heq : (∫ s in (-1 : ℝ)..1,
            transmutationKernel l q x (x * s) * Complex.sin (ρ * (x : ℂ) * (s : ℂ))) =
            (x : ℂ)⁻¹ * ∫ t in (-x)..x,
              transmutationKernel l q x t * Complex.sin (ρ * (t : ℂ)) := by
          rw [← hsub]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          push_cast; ring_nf
        rw [heq, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), one_mul,
          transmutedSinc_of_ne_zero l q hρ x, mul_add,
          mul_div_cancel₀ _ hρ, ← intervalIntegral.integral_const_mul]
        have hint_congr : (∫ t in (-x)..x,
            ρ * (transmutationKernel l q x t * (Complex.sin (ρ * (t : ℂ)) / ρ))) =
            ∫ t in (-x)..x, transmutationKernel l q x t * Complex.sin (ρ * (t : ℂ)) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          field_simp [hρ]
        rw [hint_congr]
        ring
    rw [htarget] at hsum
    have hodd := hasSum_of_odd_zero hsum fun m ↦ by
      rw [integral_legendre_mul_sin_even m (ρ * (x : ℂ)), mul_zero, mul_zero]
    refine hodd.congr_fun fun m ↦ ?_
    rw [integral_legendre_mul_sin_odd m (ρ * (x : ℂ)), nsbfSinCoeff_def, nsbfMomentOdd_def]
    push_cast
    ring

/-- **Unconditional NSBF expansion of `S(ρ, x)` for `ρ ≠ 0`**. -/
theorem hasSum_transmutedSinc_sphericalBesselJ {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 l) :
    HasSum
      (fun m : ℕ ↦
        (nsbfSinCoeff l q x m / ρ) * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))
      (transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ)) / ρ) := by
  have h := (hasSum_mul_transmutedSinc_sphericalBesselJ hl hq ρ hx).mul_left ρ⁻¹
  rw [show ρ⁻¹ * (ρ * transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ))) =
      transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ)) / ρ by field_simp [hρ]] at h
  refine h.congr_fun fun m ↦ by field_simp [hρ]

/-- **Holomorphic NSBF expansion of `S(ρ, x)` valid across all `ρ : ℂ` (including `ρ = 0`)**:
uses the entire removable-singularity kernel `dslope (j_{2m+1}) 0 (ρ x) * x`. -/
theorem hasSum_transmutedSinc_dslope {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    HasSum
      (fun m : ℕ ↦
        nsbfSinCoeff l q x m *
          (dslope (Complex.sphericalBesselJ (2 * m + 1)) 0 (ρ * (x : ℂ)) * (x : ℂ)))
      (transmutedSinc l q ρ x - (x : ℂ) * dslope Complex.sin 0 (ρ * (x : ℂ))) := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [transmutedSinc_zero, hasSum_zero]
    · have hsingle : HasSum (fun m : ℕ ↦ if m = 0 then transmutedSinc l q 0 x - (x : ℂ) else 0)
          (transmutedSinc l q 0 x - (x : ℂ)) := hasSum_ite_eq 0 _
      have hterm : (fun m : ℕ ↦ nsbfSinCoeff l q x m *
            (dslope (Complex.sphericalBesselJ (2 * m + 1)) 0 (0 * (x : ℂ)) * (x : ℂ))) =
          fun m : ℕ ↦ if m = 0 then transmutedSinc l q 0 x - (x : ℂ) else 0 := by
        ext m
        simp only [zero_mul, dslope_same,
          (Complex.hasDerivAt_sphericalBesselJ_zero (2 * m + 1)).deriv]
        rcases m with _ | k
        · simp only [Nat.mul_zero, zero_add, ↓reduceIte]
          rw [nsbfSinCoeff_zero l q hx_pos]
          have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
          field_simp [hxc]
        · simp
      rw [hterm]
      simpa using hsingle
  · have h := hasSum_transmutedSinc_sphericalBesselJ hl hq hρ hx
    have hrhs : transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ)) / ρ =
        transmutedSinc l q ρ x - (x : ℂ) * dslope Complex.sin 0 (ρ * (x : ℂ)) := by
      rcases eq_or_ne x 0 with rfl | hx_ne
      · simp
      · have hρx : ρ * (x : ℂ) ≠ 0 := mul_ne_zero hρ (Complex.ofReal_ne_zero.mpr hx_ne)
        rw [dslope_of_ne _ hρx, slope_def_field]
        simp only [Complex.sin_zero, sub_zero]
        have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
        field_simp [hρ, hxc]
    rw [hrhs] at h
    refine h.congr_fun fun m ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx_ne
    · simp [Complex.sphericalBesselJ_succ_zero_arg]
    · have hρx : ρ * (x : ℂ) ≠ 0 := mul_ne_zero hρ (Complex.ofReal_ne_zero.mpr hx_ne)
      rw [dslope_of_ne _ hρx, slope_def_field]
      simp only [Complex.sphericalBesselJ_succ_zero_arg, sub_zero]
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
      field_simp [hρ, hxc]

/-- **NSBF expansion of `S(ρ, x)` (`ρ ≠ 0`)** written as `sin(ρ x)/ρ + (1/ρ) ∑' ...`. -/
theorem transmutedSinc_eq_sin_div_add_tsum {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 l) :
    transmutedSinc l q ρ x = Complex.sin (ρ * (x : ℂ)) / ρ + (1 / ρ) *
      ∑' m : ℕ, nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)) := by
  have h := (hasSum_mul_transmutedSinc_sphericalBesselJ hl hq ρ hx).tsum_eq
  have hmul : ρ * transmutedSinc l q ρ x = Complex.sin (ρ * (x : ℂ)) +
      ∑' m : ℕ, nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)) := by
    rw [h]; ring
  have hdiv := congrArg (· / ρ) hmul
  rw [mul_div_cancel_left₀ _ hρ, add_div] at hdiv
  simpa [div_eq_mul_inv, mul_comm] using hdiv

/-! ### Corollaries for Real-Potential Savchuk–Shkalikov Fundamental Solutions -/

/-- **Unconditional NSBF expansion of `fundC`** for real potentials `q ∈ L²(0, l)`. -/
theorem hasSum_fundC_sphericalBesselJ {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    HasSum
      (fun m : ℕ ↦
        nsbfCosCoeff l (fun t ↦ (q t : ℂ)) x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)))
      (fundC l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x (ρ ^ 2) - Complex.cos (ρ * (x : ℂ))) := by
  rw [← transmutedCos_eq_fundC hl hq ρ hx]
  exact hasSum_transmutedCos_sphericalBesselJ hl hq.ofReal ρ hx

/-- **Unconditional NSBF expansion of `ρ * fundS`** for real potentials `q ∈ L²(0, l)`. -/
theorem hasSum_mul_fundS_sphericalBesselJ {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    HasSum
      (fun m : ℕ ↦
        nsbfSinCoeff l (fun t ↦ (q t : ℂ)) x m *
          Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))
      (ρ * fundS l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x (ρ ^ 2) - Complex.sin (ρ * (x : ℂ))) := by
  rw [← transmutedSinc_eq_fundS hl hq ρ hx]
  exact hasSum_mul_transmutedSinc_sphericalBesselJ hl hq.ofReal ρ hx

/-! ### Non-Vacuity Witness on Zero Potential -/

private lemma transmutationKernel_zero_potential (l x t : ℝ) :
    transmutationKernel l (fun _ : ℝ ↦ (0 : ℂ)) x t = 0 := by
  have hind : Set.indicator (Ioc 0 l) (fun _ : ℝ ↦ (0 : ℂ)) = 0 := by
    ext s; simp
  have hpic : ∀ n (u v : ℝ), goursatPicard (0 : ℝ → ℂ) n (u, v) = 0 := by
    intro n u v
    cases n with
    | zero => simp [goursatPicard_zero]
    | succ n => simp [goursatPicard_succ]
  rw [transmutationKernel_apply, transmutationGoursat_apply, hind]
  simp [hpic]

theorem nsbfCosCoeff_zero_potential (l x : ℝ) (m : ℕ) :
    nsbfCosCoeff l (fun _ ↦ (0 : ℂ)) x m = 0 := by
  simp [nsbfCosCoeff_def, nsbfMomentEven_def, transmutationKernel_zero_potential]

theorem nsbfSinCoeff_zero_potential (l x : ℝ) (m : ℕ) :
    nsbfSinCoeff l (fun _ ↦ (0 : ℂ)) x m = 0 := by
  simp [nsbfSinCoeff_def, nsbfMomentOdd_def, transmutationKernel_zero_potential]

end

end SingularSturmLiouville

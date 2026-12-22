module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Beta–Fourier Transforms, Gamma–Pochhammer Identities, and Symmetric Bessel Integrals

This module develops Beta–Gamma moment evaluations and Prudnikov's finite Fourier transform of the
truncated symmetric Beta kernel `(a ^ 2 - x ^ 2) ^ (β - 1)` on `[-a, a]` under standard Lean
axioms, in both unconditional regularized hypergeometric form (`Complex.regularizedHGFun`) and
Bessel form (`Real.besselJ`):

1. **Symmetric Beta–monomial moments and Gamma–Pochhammer reductions**:
   `Real.integral_one_sub_sq_rpow_mul_pow` evaluates `∫ t in (-1)..1, (1 - t ^ 2) ^ ν * t ^ k`
   for `-1 < ν` and `k : ℕ`; `Real.Gamma_add_half_div_Gamma` expresses
   `Γ(m + 1 / 2) / Γ(ν + m + 3 / 2)` as a ratio of ascending Pochhammer symbols for `-3 / 2 < ν`;
   and `Real.factorial_two_mul_eq` factors `(2 * m)! = 2 ^ (2 * m) * (1 / 2)_m * m!`.
2. **Unconditional regularized hypergeometric Beta–Fourier transform**:
   `Real.integral_sq_sub_sq_rpow_mul_cexp_regularized` proves for all `a > 0`, `β > 0`, and
   `lam : ℝ` that
   `∫ x in (-a)..a, ((a ^ 2 - x ^ 2) ^ (β - 1) : ℂ) * exp (I * lam * x) =`
   `(√π * Γ(β) * a ^ (2 * β - 1)) * ₀F̃₁(; β + 1 / 2; -(a * lam / 2) ^ 2)`.
3. **Symmetric Beta–Fourier Bessel transform and cosine specialization**:
   `Real.integral_sq_sub_sq_rpow_mul_cos`, `Real.integral_sq_sub_sq_rpow_mul_cexp`, and
   `Real.integral_sq_sub_sq_rpow_mul_cexp_abs` express the finite Fourier and cosine transforms of
   `(a ^ 2 - x ^ 2) ^ (β - 1)` in terms of `Real.besselJ (β - 1 / 2)` for `0 < lam` and
   `lam ≠ 0`.
4. **Concrete witnesses and frequency-branch sharpness**: specializations at `a = 1`, `β = 1`,
   `lam = 1`, `lam = 0`, and `lam = -1` verifying exact compatibility with `2 * sin 1`, `2`, and
   sharpness of the positivity/non-vanishing hypotheses on `lam` over both `ℝ` and principal-branch
   `ℂ` (`Complex.besselJ`).

## Main declarations

* `Real.integral_one_sub_sq_rpow_mul_pow`: symmetric Beta–monomial moments on `[-1, 1]`.
* `Real.Gamma_add_half_div_Gamma`: Pochhammer ratio identity for `Γ(m + 1/2) / Γ(ν + m + 3/2)`.
* `Real.factorial_two_mul_eq`: Pochhammer factorization of `(2 * m)!`.
* `Real.integral_sq_sub_sq_rpow_mul_cexp_regularized`: unconditional `₀F̃₁` Beta–Fourier formula.
* `Real.integral_sq_sub_sq_rpow_mul_cos`, `Real.integral_sq_sub_sq_rpow_mul_cexp`,
  `Real.integral_sq_sub_sq_rpow_mul_cexp_abs`: symmetric Beta–Fourier Bessel transform in cosine,
  positive-frequency, and nonzero-frequency forms.
* `Real.integral_sq_sub_sq_rpow_mul_cexp_one_one_one`,
  `Real.integral_sq_sub_sq_rpow_mul_cexp_regularized_one_one_zero`,
  `Real.integral_sq_sub_sq_rpow_mul_cexp_abs_zero_ne`,
  `Real.integral_sq_sub_sq_rpow_mul_cexp_neg_one_ne`,
  `Real.integral_sq_sub_sq_rpow_mul_cexp_abs_one_one_neg_one`,
  `Real.integral_sq_sub_sq_rpow_mul_cexp_complex_neg_one_eq`,
  `Real.integral_sq_sub_sq_rpow_mul_cexp_complex_neg_one_ne`: concrete evaluations and real/complex
  frequency-hypothesis sharpness witnesses.

## References

* S. M. Nagiyev, A. M. Jafarova, E. I. Jafarov, *The Wigner function of a semiconfined harmonic
  oscillator model with a position-dependent effective mass*, arXiv:2302.12673 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Real

/-! ### Symmetric Beta–monomial moments and Gamma–Pochhammer identities -/

private lemma integrableOn_one_sub_sq_rpow_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ ν) (Ioo (-1) 1) := by
  have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ν + 1) (by linarith)
  rwa [show ν + 1 - 1 = ν by ring] at h

private lemma intervalIntegrable_one_sub_sq_rpow_mul_pow {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ ν * t ^ k) volume (-1) 1 := by
  have hw := integrableOn_one_sub_sq_rpow_of_neg_one_lt hν
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 ?_
  refine hw.mono' (hw.aestronglyMeasurable.mul
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ k).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 0 ≤ (1 - t ^ 2) ^ ν := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  rw [norm_eq_abs, abs_mul, abs_of_nonneg h1t, abs_pow]
  exact mul_le_of_le_one_right h1t (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))

private lemma integral_one_sub_sq_rpow_mul_pow_even {ν : ℝ} (hν : -1 < ν) (m : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ν * t ^ (2 * m) =
      Gamma ((m : ℝ) + 1 / 2) * Gamma (ν + 1) / Gamma (ν + (m : ℝ) + 3 / 2) := by
  have ha : 0 < (m : ℝ) + 1 / 2 := by positivity
  have hb : 0 < ν + 1 := by linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨sqrt u, ⟨sqrt_pos.mpr hu0, ?_⟩, sq_sqrt hu0.le⟩⟩
    rw [← sqrt_one]
    exact sqrt_lt_sqrt hu0.le hu1
  have hsq_inj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hsq_inj
    (fun u : ℝ ↦ u ^ ((m : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 - 1))
  rw [hsq_img] at hsub
  have hcongr :
      ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
          ((t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (ν + 1 - 1)) =
        2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ν * t ^ (2 * m) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow : t * (t ^ 2) ^ ((m : ℝ) - 1 / 2) = t ^ (2 * m) := by
      rw [← rpow_two, ← rpow_mul ht0.le]
      nth_rw 1 [← rpow_one t]
      rw [← rpow_add ht0, show 1 + 2 * ((m : ℝ) - 1 / 2) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (m : ℝ) + 1 / 2 - 1 = (m : ℝ) - 1 / 2 by ring,
      add_sub_cancel_right]
    rw [← hpow]
    ring
  have hbeta :
      ∫ u in Ioo (0 : ℝ) 1, u ^ ((m : ℝ) + 1 / 2 - 1) * (1 - u) ^ (ν + 1 - 1) =
        ProbabilityTheory.beta ((m : ℝ) + 1 / 2) (ν + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [hbeta, hcongr] at hsub
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ ν * t ^ (2 * m)
  have hg_int := intervalIntegrable_one_sub_sq_rpow_mul_pow hν (2 * m)
  have hIL : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hIR : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul, ← hsub,
    ProbabilityTheory.beta, show (m : ℝ) + 1 / 2 + (ν + 1) = ν + (m : ℝ) + 3 / 2 by ring]

/-- Symmetric Beta–monomial moment on `[-1, 1]`: for `-1 < ν` and `k : ℕ`,
`∫ t in (-1)..1, (1 - t ^ 2) ^ ν * t ^ k =`
`(1 + (-1) ^ k) / 2 * (Γ((k + 1) / 2) * Γ(ν + 1) / Γ(ν + (k + 3) / 2))`. -/
theorem integral_one_sub_sq_rpow_mul_pow {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ν * t ^ k =
      (1 + (-1 : ℝ) ^ k) / 2 *
        (Gamma (((k : ℝ) + 1) / 2) * Gamma (ν + 1) / Gamma (ν + ((k : ℝ) + 3) / 2)) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, pow_mul, neg_one_sq, one_pow]
    norm_num
    rw [show (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by ring,
      show ν + (2 * (m : ℝ) + 3) / 2 = ν + (m : ℝ) + 3 / 2 by ring]
    exact integral_one_sub_sq_rpow_mul_pow_even hν m
  · have hodd : (1 + (-1 : ℝ) ^ (2 * m + 1)) / 2 = 0 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
      ring
    rw [hodd, zero_mul]
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      fun t : ℝ ↦ (1 - t ^ 2) ^ ν * t ^ (2 * m + 1)
    have hneg :
        ∫ t in (-1 : ℝ)..1, (1 - (-t) ^ 2) ^ ν * (-t) ^ (2 * m + 1) =
          -∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ν * t ^ (2 * m + 1) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [neg_sq, (Odd.neg_pow ⟨m, rfl⟩)]
      ring
    rw [neg_neg, hneg] at hcomp
    linarith

/-- Pochhammer ratio form of `Γ(m + 1 / 2) / Γ(ν + m + 3 / 2)` for `-3 / 2 < ν` and `m : ℕ`. -/
theorem Gamma_add_half_div_Gamma {ν : ℝ} (hν : -3 / 2 < ν) (m : ℕ) :
    Gamma ((m : ℝ) + 1 / 2) / Gamma (ν + (m : ℝ) + 3 / 2) =
      sqrt π / Gamma (ν + 3 / 2) *
        ((ascPochhammer ℝ m).eval (1 / 2) / (ascPochhammer ℝ m).eval (ν + 3 / 2)) := by
  have h1 : Gamma ((m : ℝ) + 1 / 2) / Gamma (1 / 2) = (ascPochhammer ℝ m).eval (1 / 2) := by
    rw [add_comm]
    exact Gamma_add_nat_div_Gamma_eq (1 / 2) fun k hk ↦ by linarith [k.cast_nonneg (α := ℝ)]
  have h2 :
      Gamma (ν + (m : ℝ) + 3 / 2) / Gamma (ν + 3 / 2) =
        (ascPochhammer ℝ m).eval (ν + 3 / 2) := by
    rw [show ν + (m : ℝ) + 3 / 2 = (ν + 3 / 2) + m by ring]
    exact Gamma_add_nat_div_Gamma_eq (ν + 3 / 2) fun k hk ↦ by
      linarith [k.cast_nonneg (α := ℝ)]
  have hG1 : Gamma (ν + 3 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Gamma (ν + (m : ℝ) + 3 / 2) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [m.cast_nonneg (α := ℝ)])).ne'
  have hp : (ascPochhammer ℝ m).eval (ν + 3 / 2) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    linarith [j.cast_nonneg (α := ℝ)]
  rw [Gamma_one_half_eq] at h1
  have h1' : Gamma ((m : ℝ) + 1 / 2) = sqrt π * (ascPochhammer ℝ m).eval (1 / 2) := by
    rw [← h1]
    field_simp [(sqrt_pos.mpr pi_pos).ne']
  have h2' :
      Gamma (ν + (m : ℝ) + 3 / 2) =
        Gamma (ν + 3 / 2) * (ascPochhammer ℝ m).eval (ν + 3 / 2) := by
    rw [← h2]
    exact (mul_div_cancel₀ _ hG1).symm
  rw [h1', h2']
  field_simp [hG1, hp]

/-- Double-factorial Pochhammer factorization
`((2 * m)! : ℝ) = 2 ^ (2 * m) * (1 / 2)_m * m!` for `m : ℕ`. -/
theorem factorial_two_mul_eq (m : ℕ) :
    ((2 * m).factorial : ℝ) =
      (2 : ℝ) ^ (2 * m) * (ascPochhammer ℝ m).eval (1 / 2) * (m.factorial : ℝ) := by
  have hdup := Gamma_two_mul_eq ((m : ℝ) + 1 / 2)
  have h1 : Gamma (2 * ((m : ℝ) + 1 / 2)) = ((2 * m).factorial : ℝ) := by
    rw [show 2 * ((m : ℝ) + 1 / 2) = (((2 * m : ℕ) : ℝ) + 1) by push_cast; ring,
      Gamma_nat_eq_factorial]
  have h2 : (2 : ℝ) ^ (2 * ((m : ℝ) + 1 / 2) - 1) = (2 : ℝ) ^ (2 * m) := by
    rw [show 2 * ((m : ℝ) + 1 / 2) - 1 = ((2 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  have h3 : Gamma ((m : ℝ) + 1 / 2) / Gamma (1 / 2) = (ascPochhammer ℝ m).eval (1 / 2) := by
    rw [add_comm]
    exact Gamma_add_nat_div_Gamma_eq (1 / 2) fun k hk ↦ by linarith [k.cast_nonneg (α := ℝ)]
  have h4 : Gamma ((m : ℝ) + 1 / 2 + 1 / 2) = (m.factorial : ℝ) := by
    rw [show (m : ℝ) + 1 / 2 + 1 / 2 = (m : ℝ) + 1 by ring, Gamma_nat_eq_factorial]
  rw [h1, h2, h4, show Gamma ((m : ℝ) + 1 / 2) * (m.factorial : ℝ) / Gamma (1 / 2) =
    (Gamma ((m : ℝ) + 1 / 2) / Gamma (1 / 2)) * (m.factorial : ℝ) by ring, h3] at hdup
  rw [hdup]
  ring

/-! ### Beta–Fourier transform and symmetric Bessel integral formulas -/

/-- **Unconditional Beta–Fourier transform** via `Complex.regularizedHGFun`:
for `0 < a`, `0 < β`, and any real frequency `lam : ℝ`,
`∫ x in (-a)..a, ((a ^ 2 - x ^ 2) ^ (β - 1) : ℂ) * exp (I * lam * x) =`
`(√π * Γ(β) * a ^ (2 * β - 1)) * ₀F̃₁(; β + 1 / 2; -(a * lam / 2) ^ 2)`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_regularized {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (lam : ℝ) :
    ∫ x in (-a)..a, (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) =
      ((sqrt π * Gamma β * a ^ (2 * β - 1) : ℝ) : ℂ) *
        Complex.regularizedHGFun 0 {(β + 1 / 2 : ℂ)} (-(a * lam / 2 : ℂ) ^ 2) := by
  have hν : -1 < β - 1 := by linarith
  have hw := integrableOn_one_sub_sq_rpow_of_neg_one_lt hν
  have hw_ioc : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (β - 1)) (Ioc (-1) 1) :=
    hw.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hscale :
      ∫ x in (-a)..a, (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) =
        ((a ^ (2 * β - 1) : ℝ) : ℂ) *
          ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (β - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (a * lam : ℂ) * (t : ℂ)) := by
    have hcomp := congrArg ((a : ℂ) * ·) (intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ))) ha.ne' (a := -1) (b := 1))
    rw [mul_neg_one, mul_one, Complex.real_smul] at hcomp
    have hcomp' :
        (a : ℂ) * ∫ x in (-1 : ℝ)..1, (((a ^ 2 - (a * x) ^ 2) ^ (β - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (lam : ℂ) * ((a * x : ℝ) : ℂ)) =
          ∫ x in (-a)..a, (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) := by
      rw [hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
        Complex.ofReal_one, one_mul]
    rw [← hcomp', ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hrpow : (a ^ 2 - (a * t) ^ 2) ^ (β - 1) = a ^ (2 * β - 2) * (1 - t ^ 2) ^ (β - 1) := by
      rw [show a ^ 2 - (a * t) ^ 2 = a ^ 2 * (1 - t ^ 2) by ring,
        mul_rpow (sq_nonneg a) h1t, ← rpow_two a, ← rpow_mul ha.le,
        show 2 * (β - 1) = 2 * β - 2 by ring]
    have ha_pow : a * a ^ (2 * β - 2) = a ^ (2 * β - 1) := by
      nth_rw 1 [← rpow_one a]
      rw [← rpow_add ha, show 1 + (2 * β - 2) = 2 * β - 1 by ring]
    push_cast [hrpow]
    rw [show Complex.I * (lam : ℂ) * ((a : ℂ) * (t : ℂ)) =
        Complex.I * ((a : ℂ) * (lam : ℂ)) * (t : ℂ) by ring,
      ← mul_assoc (a : ℂ), ← mul_assoc (a : ℂ), ← Complex.ofReal_mul, ha_pow]
    ring
  rw [hscale]
  let z : ℝ := a * lam
  let F : ℕ → ℝ → ℂ := fun k t ↦
    (((1 - t ^ 2) ^ (β - 1) : ℝ) : ℂ) * ((Complex.I * (z : ℂ) * (t : ℂ)) ^ k / (k.factorial : ℂ))
  let bound : ℕ → ℝ → ℝ := fun k t ↦ (|z| ^ k / (k.factorial : ℝ)) * (1 - t ^ 2) ^ (β - 1)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_ioc.aestronglyMeasurable).mul
      ((by fun_prop : Continuous fun t : ℝ ↦
        (Complex.I * (z : ℂ) * (t : ℂ)) ^ k / (k.factorial : ℂ)).aestronglyMeasurable)
  have hF_le (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F k t‖ ≤ bound k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (β - 1) := rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have hzt : (|z| * |t|) ^ k ≤ |z| ^ k := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2⟩))
    dsimp only [F, bound]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg h1t]
    rw [mul_comm ((1 - t ^ 2) ^ (β - 1))]
    gcongr
  have hbound_int : Integrable (fun t ↦ ∑' k, bound k t) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    rw [show (fun t ↦ ∑' k, bound k t) =
      fun t ↦ (∑' k : ℕ, |z| ^ k / (k.factorial : ℝ)) * (1 - t ^ 2) ^ (β - 1) from
      funext fun _ ↦ tsum_mul_right]
    exact hw_ioc.const_mul _
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun k ↦ F k t)
        ((((1 - t ^ 2) ^ (β - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))) :=
    Eventually.of_forall fun t ↦ by
      have hexp : HasSum (fun k : ℕ ↦ (Complex.I * (z : ℂ) * (t : ℂ)) ^ k / (k.factorial : ℂ))
          (Complex.exp (Complex.I * (z : ℂ) * (t : ℂ))) := by
        simpa [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (Complex.I * (z : ℂ) * (t : ℂ))
      exact hexp.mul_left _
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun _ ↦ (summable_pow_div_factorial |z|).mul_right _)
    hbound_int hlim
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  have hterm' (k : ℕ) :
      ∫ t in (-1 : ℝ)..1, F k t =
        ((Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ)) *
          (((1 + (-1 : ℝ) ^ k) / 2 *
            (Gamma (((k : ℝ) + 1) / 2) * Gamma β /
              Gamma ((β - 1) + ((k : ℝ) + 3) / 2)) : ℝ) : ℂ) := by
    have hFk : F k = fun t : ℝ ↦
        ((Complex.I * (z : ℂ)) ^ k / (k.factorial : ℂ)) *
          ((((1 - t ^ 2) ^ (β - 1) * t ^ k : ℝ) : ℂ)) := by
      ext t
      dsimp only [F]
      rw [mul_pow]
      push_cast
      ring
    rw [hFk, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_one_sub_sq_rpow_mul_pow hν k, sub_add_cancel]
  have hodd : ∀ k ∉ Set.range (fun m : ℕ ↦ 2 * m), ∫ t in Ioc (-1 : ℝ) 1, F k t = 0 := by
    intro k hk
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hterm']
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨m, two_mul m⟩ hk
    · have h0 : (1 + (-1 : ℝ) ^ (2 * m + 1)) / 2 = 0 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
        ring
      simp [h0]
  have heven := ((mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).hasSum_iff hodd).mpr hdom
  have hreg := (Complex.hasSum_regularizedHGFun (a := 0) (b := {(β + 1 / 2 : ℂ)}) (by simp)
    (-(a * lam / 2 : ℂ) ^ 2)).mul_left ((sqrt π * Gamma β : ℝ) : ℂ)
  have hsum_eq :
      ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ (β - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) =
        ((sqrt π * Gamma β : ℝ) : ℂ) *
          Complex.regularizedHGFun 0 {(β + 1 / 2 : ℂ)} (-(a * lam / 2 : ℂ) ^ 2) := by
    refine heven.unique (hreg.congr_fun fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hterm',
      Complex.regularizedHGFunCoeff_zero_singleton]
    have hpow2 : (1 + (-1 : ℝ) ^ (2 * m)) / 2 = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
      norm_num
    have hGam :
        Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) / Gamma ((β - 1) + (((2 * m : ℕ) : ℝ) + 3) / 2) =
          sqrt π / Gamma (β + 1 / 2) *
            ((ascPochhammer ℝ m).eval (1 / 2) / (ascPochhammer ℝ m).eval (β + 1 / 2)) := by
      rw [show (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
        show (β - 1) + (((2 * m : ℕ) : ℝ) + 3) / 2 = (β - 1) + (m : ℝ) + 3 / 2 by push_cast; ring]
      simpa [show β - 1 + 3 / 2 = β + 1 / 2 by ring] using
        Gamma_add_half_div_Gamma (ν := β - 1) (by linarith) m
    have hGprod : Gamma (β + 1 / 2) * (ascPochhammer ℝ m).eval (β + 1 / 2) =
        Gamma (β + 1 / 2 + m) := by
      have hdiv := Gamma_add_nat_div_Gamma_eq (n := m) (β + 1 / 2) fun k hk ↦ by
        linarith [k.cast_nonneg (α := ℝ)]
      rw [← hdiv, mul_div_cancel₀ _ (Gamma_pos_of_pos (by linarith)).ne']
    have hp1 : (ascPochhammer ℝ m).eval (1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      linarith [j.cast_nonneg (α := ℝ)]
    have hp2 : (ascPochhammer ℝ m).eval (β + 1 / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      linarith [j.cast_nonneg (α := ℝ)]
    have hGβ : Gamma (β + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hGm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2mr : ((2 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
    have hreal :
        ((1 + (-1 : ℝ) ^ (2 * m)) / 2 *
            (Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) * Gamma β /
              Gamma ((β - 1) + (((2 * m : ℕ) : ℝ) + 3) / 2))) / ((2 * m).factorial : ℝ) =
          sqrt π * Gamma β / ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ) * Gamma (β + 1 / 2 + m)) := by
      rw [hpow2, one_mul, show Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) * Gamma β /
        Gamma ((β - 1) + (((2 * m : ℕ) : ℝ) + 3) / 2) =
        Gamma β * (Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) /
          Gamma ((β - 1) + (((2 * m : ℕ) : ℝ) + 3) / 2)) by ring,
        hGam, factorial_two_mul_eq m, ← hGprod]
      field_simp [hp1, hp2, hGβ, hGm, h2mr]
    have hI2 : (Complex.I * (z : ℂ)) ^ (2 * m) =
        (2 : ℂ) ^ (2 * m) * (-(a * lam / 2 : ℂ) ^ 2) ^ m := by
      rw [mul_pow, pow_mul, Complex.I_sq, pow_mul (z : ℂ) 2 m]
      have h2m_mul : (2 : ℂ) ^ (2 * m) * (-(a * lam / 2 : ℂ) ^ 2) ^ m =
          ((2 : ℂ) ^ 2 * -(a * lam / 2 : ℂ) ^ 2) ^ m := by
        rw [mul_pow, pow_mul]
      rw [h2m_mul, ← mul_pow]
      congr 1
      dsimp only [z]; push_cast; ring
    have hGc :
        Complex.Gamma ((β + 1 / 2 : ℂ) + (m : ℂ)) = (Gamma (β + 1 / 2 + m) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
      congr 1; push_cast; ring
    have hGc_ne : (Gamma (β + 1 / 2 + m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos (by linarith [m.cast_nonneg (α := ℝ)])).ne'
    have hGm_c : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2mc : ((2 : ℂ) ^ (2 * m)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hdiv_c :
        ((Complex.I * (z : ℂ)) ^ (2 * m) / ((2 * m).factorial : ℂ)) *
          (((1 + (-1 : ℝ) ^ (2 * m)) / 2 *
            (Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) * Gamma β /
              Gamma ((β - 1) + (((2 * m : ℕ) : ℝ) + 3) / 2)) : ℝ) : ℂ) =
          (Complex.I * (z : ℂ)) ^ (2 * m) *
            ((((1 + (-1 : ℝ) ^ (2 * m)) / 2 *
              (Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) * Gamma β /
                Gamma ((β - 1) + (((2 * m : ℕ) : ℝ) + 3) / 2))) /
              ((2 * m).factorial : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv_c, hreal, hI2, hGc]
    push_cast; field_simp [hGc_ne, hGm_c, h2mc]
  have hcast :
      ((a ^ (2 * β - 1) : ℝ) : ℂ) * ((sqrt π * Gamma β : ℝ) : ℂ) =
        ((sqrt π * Gamma β * a ^ (2 * β - 1) : ℝ) : ℂ) := by push_cast; ring
  have hzc : ((a : ℂ) * (lam : ℂ)) = (z : ℂ) := by dsimp only [z]; push_cast; rfl
  rw [hzc, hsum_eq, ← mul_assoc, hcast]
  congr 2; dsimp only [z]; push_cast; rfl

/-- Cosine form of Prudnikov's symmetric Beta–Fourier transform: for `0 < a`, `0 < β`, and
`0 < lam`,
`∫ x in (-a)..a, (a ^ 2 - x ^ 2) ^ (β - 1) * cos (lam * x) =`
`√π * Γ(β) * (2 * a / lam) ^ (β - 1 / 2) * J_{β - 1 / 2}(a * lam)`. -/
theorem integral_sq_sub_sq_rpow_mul_cos {a β lam : ℝ} (ha : 0 < a) (hβ : 0 < β) (hlam : 0 < lam) :
    ∫ x in (-a)..a, (a ^ 2 - x ^ 2) ^ (β - 1) * cos (lam * x) =
      sqrt π * Gamma β * (2 * a / lam) ^ (β - 1 / 2) * besselJ (β - 1 / 2) (a * lam) := by
  have hpois := besselJ_eq_poisson_integral (by linarith : -1 / 2 < β - 1 / 2) (mul_pos ha hlam)
  rw [show β - 1 / 2 + 1 / 2 = β by ring, show β - 1 / 2 - 1 / 2 = β - 1 by ring] at hpois
  have hscale := congrArg (a * ·) (intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ (a ^ 2 - x ^ 2) ^ (β - 1) * cos (lam * x)) ha.ne' (a := -1) (b := 1))
  rw [mul_neg_one, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hscale
  have hint_t :
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (β - 1) * cos (a * lam * t) =
        sqrt π * Gamma β * (a * lam / 2) ^ (-(β - 1 / 2)) * besselJ (β - 1 / 2) (a * lam) := by
    have hpos : 0 < (a * lam / 2) ^ (β - 1 / 2) := rpow_pos_of_pos (by positivity) _
    have hG : Gamma β ≠ 0 := (Gamma_pos_of_pos hβ).ne'
    have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    rw [rpow_neg (by positivity), hpois]
    field_simp [hpos.ne', hG, hpi]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [show t * a * lam = a * lam * t by ring]
  have heq_t :
      ∫ x in (-a)..a, (a ^ 2 - x ^ 2) ^ (β - 1) * cos (lam * x) =
        a ^ (2 * β - 1) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (β - 1) * cos (a * lam * t) := by
    rw [← hscale, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hrpow : (a ^ 2 - (a * t) ^ 2) ^ (β - 1) = a ^ (2 * β - 2) * (1 - t ^ 2) ^ (β - 1) := by
      rw [show a ^ 2 - (a * t) ^ 2 = a ^ 2 * (1 - t ^ 2) by ring,
        mul_rpow (sq_nonneg a) h1t, ← rpow_two a, ← rpow_mul ha.le,
        show 2 * (β - 1) = 2 * β - 2 by ring]
    have ha_pow : a * a ^ (2 * β - 2) = a ^ (2 * β - 1) := by
      nth_rw 1 [← rpow_one a]
      rw [← rpow_add ha, show 1 + (2 * β - 2) = 2 * β - 1 by ring]
    rw [hrpow, show lam * (a * t) = a * lam * t by ring, ← ha_pow]
    ring
  have hpow_comb : a ^ (2 * β - 1) * (a * lam / 2) ^ (-(β - 1 / 2)) =
      (2 * a / lam) ^ (β - 1 / 2) := by
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity),
      show (a * lam / 2)⁻¹ = 2 / (a * lam) by ring]
    have h1 : a ^ (2 * β - 1) = (a ^ 2) ^ (β - 1 / 2) := by
      rw [← rpow_two a, ← rpow_mul ha.le, show 2 * (β - 1 / 2) = 2 * β - 1 by ring]
    rw [h1, ← mul_rpow (sq_nonneg a) (by positivity)]
    congr 1
    field_simp [ha.ne', hlam.ne']
  rw [heq_t, hint_t, ← hpow_comb]
  ring

/-- **Prudnikov's symmetric Beta–Fourier Bessel transform** for positive frequencies `0 < lam`:
for `0 < a`, `0 < β`, and `0 < lam`,
`∫ x in (-a)..a, ((a ^ 2 - x ^ 2) ^ (β - 1) : ℂ) * exp (I * lam * x) =`
`(√π * Γ(β) * (2 * a / lam) ^ (β - 1 / 2) * J_{β - 1 / 2}(a * lam) : ℝ)`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp {a β lam : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hlam : 0 < lam) :
    ∫ x in (-a)..a, (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) =
      ((sqrt π * Gamma β * (2 * a / lam) ^ (β - 1 / 2) *
        besselJ (β - 1 / 2) (a * lam) : ℝ) : ℂ) := by
  rw [integral_sq_sub_sq_rpow_mul_cexp_regularized ha hβ lam]
  have hbes := besselJ_eq_rpow_mul (β - 1 / 2) (a * lam)
  have him := Complex.regularizedHGFun_zero_singleton_ofReal_im (β + 1 / 2) (-((a * lam / 2) ^ 2))
  have hre :
      ((Complex.regularizedHGFun 0 {((β + 1 / 2 : ℝ) : ℂ)}
        (-((a * lam / 2) ^ 2) : ℝ)).re : ℂ) =
        Complex.regularizedHGFun 0 {(β + 1 / 2 : ℂ)} (-(a * lam / 2 : ℂ) ^ 2) := by
    have harg :
        ((-((a * lam / 2) ^ 2) : ℝ) : ℂ) = -(a * lam / 2 : ℂ) ^ 2 := by
      push_cast
      ring
    have hpar : (((β + 1 / 2 : ℝ) : ℂ)) = (β + 1 / 2 : ℂ) := by
      push_cast
      rfl
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      rw [harg, hpar]
    · simp only [Complex.ofReal_im, ← harg, ← hpar]
      exact him.symm
  have hpow : a ^ (2 * β - 1) = (2 * a / lam) ^ (β - 1 / 2) * (a * lam / 2) ^ (β - 1 / 2) := by
    rw [← mul_rpow (by positivity : 0 ≤ 2 * a / lam) (by positivity : 0 ≤ a * lam / 2),
      show (2 * a / lam) * (a * lam / 2) = a ^ 2 by field_simp [hlam.ne'],
      ← rpow_two a, ← rpow_mul ha.le, show 2 * (β - 1 / 2) = 2 * β - 1 by ring]
  rw [hpow, ← hre, ← Complex.ofReal_mul]
  congr 1
  rw [hbes, show β - 1 / 2 + 1 = β + 1 / 2 by ring]
  ring

/-- **Prudnikov's symmetric Beta–Fourier Bessel transform** for any nonzero frequency `lam ≠ 0`:
for `0 < a`, `0 < β`, and `lam ≠ 0`,
`∫ x in (-a)..a, ((a ^ 2 - x ^ 2) ^ (β - 1) : ℂ) * exp (I * lam * x) =`
`(√π * Γ(β) * (2 * a / |lam|) ^ (β - 1 / 2) * J_{β - 1 / 2}(a * |lam|) : ℝ)`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_abs {a β lam : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hlam : lam ≠ 0) :
    ∫ x in (-a)..a, (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) =
      ((sqrt π * Gamma β * (2 * a / |lam|) ^ (β - 1 / 2) *
        besselJ (β - 1 / 2) (a * |lam|) : ℝ) : ℂ) := by
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a)
      fun x : ℝ ↦ (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ))
    rw [neg_neg] at hcomp
    have hcongr :
        ∫ x in (-a)..a, (((a ^ 2 - (-x) ^ 2) ^ (β - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (lam : ℂ) * ((-x : ℝ) : ℂ)) =
          ∫ x in (-a)..a, (((a ^ 2 - x ^ 2) ^ (β - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((|lam| : ℝ) : ℂ) * (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [neg_sq, abs_of_neg hneg]
      congr 2
      push_cast
      ring
    rw [← hcomp, hcongr]
    exact integral_sq_sub_sq_rpow_mul_cexp ha hβ (abs_pos.mpr hlam)
  · rw [abs_of_pos hpos]
    exact integral_sq_sub_sq_rpow_mul_cexp ha hβ hpos

/-! ### Concrete witnesses and frequency-hypothesis sharpness -/

/-- Concrete evaluation of Prudnikov's transform at `a = 1`, `β = 1`, `lam = 1`:
both the integral and the `J_{1 / 2}(1)` formula equal `2 * sin 1`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_one_one_one :
    ∫ x in (-1 : ℝ)..1, ((((1 : ℝ) ^ 2 - x ^ 2) ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (1 : ℂ) * (x : ℂ)) =
      ((2 * sin 1 : ℝ) : ℂ) ∧
    ((sqrt π * Gamma 1 * (2 * 1 / 1) ^ ((1 : ℝ) - 1 / 2) *
        besselJ ((1 : ℝ) - 1 / 2) (1 * 1) : ℝ) : ℂ) =
      ((2 * sin 1 : ℝ) : ℂ) := by
  have hrhs :
      sqrt π * Gamma 1 * (2 * 1 / 1) ^ ((1 : ℝ) - 1 / 2) * besselJ ((1 : ℝ) - 1 / 2) (1 * 1) =
        2 * sin 1 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_one, mul_one, div_one, Gamma_one, mul_one,
      besselJ_one_half one_pos, ← sqrt_eq_rpow, mul_one]
    have hsqrt : sqrt π * sqrt 2 * sqrt (2 / π) = 2 := by
      rw [← sqrt_mul pi_pos.le, ← sqrt_mul (by positivity),
        show π * 2 * (2 / π) = 2 ^ 2 by field_simp [pi_ne_zero], sqrt_sq zero_le_two]
    calc sqrt π * sqrt 2 * (sqrt (2 / π) * sin 1)
        = (sqrt π * sqrt 2 * sqrt (2 / π)) * sin 1 := by ring
      _ = 2 * sin 1 := by rw [hsqrt]
  have hint := integral_sq_sub_sq_rpow_mul_cexp (a := 1) (β := 1) (lam := 1)
    one_pos one_pos one_pos
  rw [hrhs] at hint
  exact ⟨hint, congrArg Complex.ofReal hrhs⟩

/-- Zero-frequency witness at `a = 1`, `β = 1`, `lam = 0`: the integral and the unconditional
regularized hypergeometric formula `integral_sq_sub_sq_rpow_mul_cexp_regularized` both evaluate
to `2`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_regularized_one_one_zero :
    ∫ x in (-1 : ℝ)..1, ((((1 : ℝ) ^ 2 - x ^ 2) ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) = 2 ∧
    ((sqrt π * Gamma 1 * (1 : ℝ) ^ (2 * (1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.regularizedHGFun 0 {((1 : ℝ) + 1 / 2 : ℂ)} (-(1 * (0 : ℝ) / 2 : ℂ) ^ 2) = 2 := by
  have hrhs :
      ((sqrt π * Gamma 1 * (1 : ℝ) ^ (2 * (1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.regularizedHGFun 0 {((1 : ℝ) + 1 / 2 : ℂ)} (-(1 * (0 : ℝ) / 2 : ℂ) ^ 2) = 2 := by
    rw [show (-(1 * (0 : ℝ) / 2 : ℂ) ^ 2) = 0 by norm_num, Gamma_one, mul_one,
      show 2 * (1 : ℝ) - 1 = 1 by norm_num, rpow_one, mul_one,
      show ((1 : ℝ) + 1 / 2 : ℂ) = (((3 / 2 : ℝ) : ℂ)) by push_cast; norm_num,
      Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff_zero_singleton,
      Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Complex.Gamma_ofReal,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    have hpi : (sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'
    push_cast
    field_simp [hpi]
  have hint := integral_sq_sub_sq_rpow_mul_cexp_regularized (a := 1) (β := 1) one_pos one_pos 0
  rw [show (-(↑(1 : ℝ) * ↑(0 : ℝ) / 2 : ℂ) ^ 2) = (-(1 * (0 : ℝ) / 2 : ℂ) ^ 2) by norm_num,
    hrhs] at hint
  exact ⟨hint, hrhs⟩

/-- Sharpness witness for `lam ≠ 0` in `integral_sq_sub_sq_rpow_mul_cexp_abs`: at `a = 1`,
`β = 1`, `lam = 0`, the integral is `2` whereas the Bessel right-hand side evaluates to `0`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_abs_zero_ne :
    ∫ x in (-1 : ℝ)..1, ((((1 : ℝ) ^ 2 - x ^ 2) ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) ≠
      ((sqrt π * Gamma 1 * (2 * 1 / |(0 : ℝ)|) ^ ((1 : ℝ) - 1 / 2) *
        besselJ ((1 : ℝ) - 1 / 2) (1 * |(0 : ℝ)|) : ℝ) : ℂ) := by
  rw [(integral_sq_sub_sq_rpow_mul_cexp_regularized_one_one_zero).1]
  simp [besselJ_zero, show (1 : ℝ) - 2⁻¹ ≠ 0 by norm_num]

/-- Sharpness witness for `0 < lam` in `integral_sq_sub_sq_rpow_mul_cexp`: at `a = 1`, `β = 1`,
`lam = -1`, the integral equals `2 * sin 1 ≠ 0` whereas the un-absoluted Bessel expression
evaluates to `0` under real principal power branching. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_neg_one_ne :
    ∫ x in (-1 : ℝ)..1, ((((1 : ℝ) ^ 2 - x ^ 2) ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * (x : ℂ)) ≠
      ((sqrt π * Gamma 1 * (2 * 1 / (-1 : ℝ)) ^ ((1 : ℝ) - 1 / 2) *
        besselJ ((1 : ℝ) - 1 / 2) (1 * (-1 : ℝ)) : ℝ) : ℂ) := by
  have hint := integral_sq_sub_sq_rpow_mul_cexp_abs (a := 1) (β := 1) (lam := -1)
    one_pos one_pos (by norm_num)
  rw [abs_neg, abs_one, (integral_sq_sub_sq_rpow_mul_cexp_one_one_one).2] at hint
  have hneg_rpow : (2 * 1 / (-1 : ℝ)) ^ ((1 : ℝ) - 1 / 2) = 0 := by
    rw [show (2 * 1 / (-1 : ℝ)) = -2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      rpow_def_of_neg (by norm_num), show (1 / 2 : ℝ) * π = π / 2 by ring,
      cos_pi_div_two, mul_zero]
  have hsin : sin 1 ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi one_pos (lt_of_lt_of_le one_lt_two two_le_pi)).ne'
  rw [hint, hneg_rpow, mul_zero, zero_mul, Complex.ofReal_zero]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hsin)

/-- Negative-frequency verification of `integral_sq_sub_sq_rpow_mul_cexp_abs`: at `a = 1`,
`β = 1`, `lam = -1`, the `|lam|` formula matches the integral value `2 * sin 1`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_abs_one_one_neg_one :
    ∫ x in (-1 : ℝ)..1, ((((1 : ℝ) ^ 2 - x ^ 2) ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * (x : ℂ)) =
      ((2 * sin 1 : ℝ) : ℂ) := by
  have hint := integral_sq_sub_sq_rpow_mul_cexp_abs (a := 1) (β := 1) (lam := -1)
    one_pos one_pos (by norm_num)
  rw [abs_neg, abs_one, (integral_sq_sub_sq_rpow_mul_cexp_one_one_one).2] at hint
  exact hint

/-- Complex principal-branch evaluation at `a = 1`, `β = 1`, `lam = -1`: because both
`(-2 : ℂ) ^ (1 / 2 : ℂ)` and `Complex.besselJ (1 / 2) (-1)` acquire a factor of `Complex.I`
along the negative real axis, their product flips sign and evaluates to `-2 * sin 1`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_complex_neg_one_eq :
    ((sqrt π * Gamma 1 : ℝ) : ℂ) * ((2 * 1 : ℂ) / (-1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.besselJ (1 / 2) (-1) =
      -((2 * sin 1 : ℝ) : ℂ) := by
  have hcpow_neg (r : ℝ) (hr : 0 ≤ r) :
      ((-r : ℝ) : ℂ) ^ (1 / 2 : ℂ) = Complex.I * ((r : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [Complex.ofReal_cpow_of_nonpos (by linarith), Complex.ofReal_neg, neg_neg,
      show (π : ℂ) * Complex.I * (1 / 2 : ℂ) = (π : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I, mul_comm]
  have h2 : ((2 * 1 : ℂ) / (-1 : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.I * (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show ((2 * 1 : ℂ) / (-1 : ℂ)) = ((-2 : ℝ) : ℂ) by push_cast; norm_num,
      hcpow_neg 2 zero_le_two, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow zero_le_two]
  have hbes : Complex.besselJ (1 / 2) (-1) = Complex.I * (besselJ (1 / 2) 1 : ℂ) := by
    have h1 := ofReal_besselJ_of_pos (1 / 2) one_pos
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; norm_num, Complex.ofReal_one] at h1
    rw [h1, Complex.besselJ_def]
    dsimp only
    rw [show (-1 : ℂ) / 2 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; norm_num,
      hcpow_neg (1 / 2) (by positivity),
      show ((1 / 2 : ℝ) : ℂ) = (1 : ℂ) / 2 by push_cast; norm_num,
      show -((((-(1 / 2) : ℝ) : ℂ)) ^ 2) = -(((1 : ℂ) / 2) ^ 2) by push_cast; norm_num,
      mul_assoc]
  rw [h2, hbes]
  have hrhs := (integral_sq_sub_sq_rpow_mul_cexp_one_one_one).2
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (2 : ℝ) * 1 / 1 = 2 by norm_num,
    mul_one] at hrhs
  calc ((sqrt π * Gamma 1 : ℝ) : ℂ) * (Complex.I * (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (Complex.I * (besselJ (1 / 2) 1 : ℂ))
      = Complex.I ^ 2 * (((sqrt π * Gamma 1 * (2 : ℝ) ^ (1 / 2 : ℝ) *
          besselJ (1 / 2) 1 : ℝ) : ℂ)) := by push_cast; ring
    _ = -((2 * sin 1 : ℝ) : ℂ) := by rw [Complex.I_sq, hrhs]; ring

/-- Complex principal-branch sharpness witness at `a = 1`, `β = 1`, `lam = -1`: the integral
equals `2 * sin 1`, whereas the un-absoluted complex formula with principal-branch `cpow` and
`Complex.besselJ` evaluates to `-2 * sin 1 ≠ 2 * sin 1`. -/
theorem integral_sq_sub_sq_rpow_mul_cexp_complex_neg_one_ne :
    ∫ x in (-1 : ℝ)..1, ((((1 : ℝ) ^ 2 - x ^ 2) ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * (x : ℂ)) ≠
      ((sqrt π * Gamma 1 : ℝ) : ℂ) * ((2 * 1 : ℂ) / (-1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.besselJ (1 / 2) (-1) := by
  rw [integral_sq_sub_sq_rpow_mul_cexp_abs_one_one_neg_one,
    integral_sq_sub_sq_rpow_mul_cexp_complex_neg_one_eq]
  have hsin : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (lt_of_lt_of_le one_lt_two two_le_pi)
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re] at hre
  linarith

end Real

end

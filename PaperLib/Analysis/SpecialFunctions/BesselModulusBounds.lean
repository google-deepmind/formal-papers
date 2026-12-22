/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind

import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotics, Nonvanishing, and Two-Sided Bounds for `Real.besselY`

Asymptotic, Wronskian, positivity, and Sonin–Pólya theory for the canonical real Bessel function
of the second kind `Real.besselY` (`PaperLib.Analysis.SpecialFunctions.BesselSecondKind`):

1. **Integer-order formula, Lommel Wronskian, and strict positivity**:
   `Real.besselY_intCast` expressing `Y_k(x)` in terms of order derivatives of `J_κ(x)` at `±k`,
   the derivative Wronskian `J_ν(x) Y_ν'(x) - J_ν'(x) Y_ν(x) = 2 / (π x)` on `(0, ∞)`, and strict
   nonvanishing `0 < J_ν(x)^2 + Y_ν(x)^2` for all `ν : ℝ` and `0 < x`.
2. **Small-argument pole asymptotics (`0 < ν`)**:
   `x^ν * Y_ν(x) → -(2^ν * Γ(ν) / π)` as `x → 0⁺` (handling non-integer orders via Euler's
   reflection formula and positive integer orders via `OrderAsymptotics`), yielding two-sided
   small-argument bounds `c * x^(-2 ν) ≤ J_ν(x)^2 + Y_ν(x)^2 ≤ C * x^(-2 ν)` on `(0, 1]`.
3. **Sonin–Pólya large-argument upper and lower bounds (all `ν : ℝ`)**: Liouville energy bounds
   giving `|u(x)| ≤ M` and `|u'(x)| ≤ M` on `[1, ∞)` for both `u_J(x) = √x * J_ν(x)` and
   `u_Y(x) = √x * Y_ν(x)`, the `O(x^(-1/2))` decay bound for `Y_ν`, and Cauchy–Schwarz on the
   Liouville Wronskian `u_J u_Y' - u_J' u_Y = 2 / π` yielding two-sided bounds
   `c * x⁻¹ ≤ J_ν(x)^2 + Y_ν(x)^2 ≤ C * x⁻¹` on `[1, ∞)`.
4. **Spherical half-integer modulus identity**: `J_{1/2}(x)^2 + Y_{1/2}(x)^2 = 2 / (π x)` for
   `0 < x`.

## Main declarations

* `Real.besselY_intCast`, `Real.wronskian_besselJ_besselY`, `Real.besselJ_sq_add_besselY_sq_pos`.
* `Real.tendsto_rpow_mul_besselY_nhdsGT_zero`, `Real.exists_bounds_besselJ_sq_add_besselY_sq_Ioc`.
* `Real.exists_abs_sqrt_mul_besselJ_and_deriv_le`,
  `Real.exists_abs_sqrt_mul_besselY_and_deriv_le`,
  `Real.exists_abs_besselY_le_rpow_neg_half`, `Real.exists_bounds_besselJ_sq_add_besselY_sq_Ici`.
* `Real.besselJ_sq_add_besselY_sq_one_half`.

## References

* Evgeny Spodarev, *A Fubini-type limit theorem for the integrated hyperuniform infinitely
  divisible moving averages*, arXiv:2407.06806 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real

namespace Real

/-! ### Integer-order formula, Lommel Wronskian, and strict positivity on `(0, ∞)` -/

private lemma eq_intCast_of_sin_pi_mul_eq_zero {x : ℝ} (hx : sin (π * x) = 0) :
    ∃ k : ℤ, x = k := by
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hx
  rw [mul_comm (k : ℝ) π] at hk
  exact ⟨k, mul_left_cancel₀ pi_ne_zero hk.symm⟩

/-- Evaluation of `Real.besselY` at integer order `k : ℤ` and `0 < x` in terms of real-variable
order derivatives of `Real.besselJ`. -/
theorem besselY_intCast (k : ℤ) {x : ℝ} (hx : 0 < x) :
    besselY (k : ℝ) x =
      1 / π * (deriv (fun κ : ℝ ↦ besselJ κ x) k +
        (-1 : ℝ) ^ k * deriv (fun κ : ℝ ↦ besselJ κ x) (-k)) := by
  apply Complex.ofReal_injective
  rw [ofReal_besselY_of_pos (k : ℝ) hx, Complex.ofReal_intCast,
    Complex.besselY_intCast k (Complex.ofReal_ne_zero.mpr hx.ne')]
  have hd1 := deriv_besselJ_order_ofReal hx (k : ℝ)
  have hd2 := deriv_besselJ_order_ofReal hx (-(k : ℝ))
  rw [Complex.ofReal_intCast] at hd1
  rw [Complex.ofReal_neg, Complex.ofReal_intCast] at hd2
  rw [← hd1, ← hd2]
  push_cast
  rfl

/-- **Lommel's derivative Wronskian identity**:
`J_ν(x) Y_ν'(x) - J_ν'(x) Y_ν(x) = 2 / (π x)` for all `ν : ℝ` and `0 < x`. -/
theorem wronskian_besselJ_besselY (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJ ν x * deriv (besselY ν) x - deriv (besselJ ν) x * besselY ν x = 2 / (π * x) := by
  rw [deriv_besselY ν hx, deriv_besselJ ν hx]
  linear_combination -(besselJ_mul_besselY_sub ν hx)

/-- Strict nonvanishing `0 < J_ν(x)^2 + Y_ν(x)^2` for all `ν : ℝ` and `0 < x`. -/
theorem besselJ_sq_add_besselY_sq_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < besselJ ν x ^ 2 + besselY ν x ^ 2 := by
  by_contra h
  have h0 : besselJ ν x ^ 2 + besselY ν x ^ 2 = 0 := le_antisymm (not_lt.mp h) (by positivity)
  have hJ : besselJ ν x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (besselY ν x)])
  have hY : besselY ν x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (besselJ ν x)])
  have hw := wronskian_besselJ_besselY ν hx
  rw [hJ, hY, zero_mul, mul_zero, sub_zero] at hw
  linarith [div_pos two_pos (mul_pos pi_pos hx)]

/-! ### Small-argument pole asymptotics and bounds on `(0, 1]` for `0 < ν` -/

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]; push_cast
    linarith [inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)]

private lemma harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_succ]; push_cast; exact add_nonneg ih (by positivity)

private lemma tendsto_mul_abs_log_div_two_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * |log (x / 2)|) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ |log u * u|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
  have h0 : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ x / 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, eventually_mem_nhdsWithin.mono fun _ hx ↦ half_pos hx⟩
  simpa only [mul_zero] using ((h1.comp hhalf).const_mul 2).congr'
    (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      dsimp only [Function.comp_apply]
      rw [abs_mul, abs_of_pos (half_pos hx)]
      ring)

private lemma tendsto_pow_mul_deriv_order_series_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) (c : ℕ)
    (S : ℝ → ℝ)
    (hS : ∀ {x : ℝ}, 0 < x →
      HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (x / 2) ^ (2 * m + k) /
          ((m.factorial : ℝ) * (m + k).factorial) *
          (log (x / 2) + eulerMascheroniConstant - harmonic (m + c)))
        (S x)) :
    Tendsto (fun x : ℝ ↦ x ^ k * S x) (𝓝[>] 0) (𝓝 0) := by
  have hsum0 : Summable fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ :=
    (summable_pow_div_factorial (1 : ℝ)).congr fun m ↦ by simp [one_div]
  have hsum1 : Summable fun m : ℕ ↦ (m : ℝ) / m.factorial := by
    rw [← summable_nat_add_iff 1]
    refine hsum0.congr fun m ↦ ?_
    rw [Nat.factorial_succ]; push_cast; field_simp
  set E₀ : ℝ := ∑' m : ℕ, (m.factorial : ℝ)⁻¹
  set E₁ : ℝ := ∑' m : ℕ, (m : ℝ) / m.factorial
  have hE₀ : 0 ≤ E₀ := tsum_nonneg fun _ ↦ by positivity
  have hE₁ : 0 ≤ E₁ := tsum_nonneg fun _ ↦ by positivity
  have hγ : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have hbound : ∀ {x : ℝ}, 0 < x → x ≤ 2 →
      |S x| ≤ (x / 2) ^ k * ((|log (x / 2)| + eulerMascheroniConstant + c) * E₀ + E₁) := by
    intro x hx hx2
    have hx2_le1 : x / 2 ≤ 1 := by linarith
    have hx2_pos : 0 < x / 2 := half_pos hx
    have hdom : HasSum (fun m : ℕ ↦ (x / 2) ^ k *
        ((|log (x / 2)| + eulerMascheroniConstant + c) * (m.factorial : ℝ)⁻¹ +
          (m : ℝ) / m.factorial))
        ((x / 2) ^ k * ((|log (x / 2)| + eulerMascheroniConstant + c) * E₀ + E₁)) :=
      ((hsum0.hasSum.mul_left (|log (x / 2)| + eulerMascheroniConstant + c)).add
        hsum1.hasSum).mul_left _
    have hterm (m : ℕ) :
        ‖(-1 : ℝ) ^ m * (x / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * (m + k).factorial) *
            (log (x / 2) + eulerMascheroniConstant - harmonic (m + c))‖ ≤
          (x / 2) ^ k * ((|log (x / 2)| + eulerMascheroniConstant + c) * (m.factorial : ℝ)⁻¹ +
            (m : ℝ) / m.factorial) := by
      have hpow : (x / 2) ^ (2 * m + k) ≤ (x / 2) ^ k := by
        rw [add_comm (2 * m) k, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hx2_pos.le _)
          (pow_le_one₀ hx2_pos.le hx2_le1)
      have hfac1 : (1 : ℝ) ≤ ((m + k).factorial : ℝ) :=
        Nat.one_le_cast.mpr (m + k).factorial_pos
      have hharm : |log (x / 2) + eulerMascheroniConstant - (harmonic (m + c) : ℝ)| ≤
          |log (x / 2)| + eulerMascheroniConstant + c + m := by
        have hm := harmonic_le_nat (m + c); push_cast at hm
        calc |log (x / 2) + eulerMascheroniConstant - (harmonic (m + c) : ℝ)|
            ≤ |log (x / 2) + eulerMascheroniConstant| + |(harmonic (m + c) : ℝ)| := abs_sub _ _
          _ ≤ |log (x / 2)| + |eulerMascheroniConstant| + (harmonic (m + c) : ℝ) := by
              rw [abs_of_nonneg (harmonic_nonneg_real (m + c))]; gcongr; exact abs_add_le _ _
          _ ≤ |log (x / 2)| + eulerMascheroniConstant + c + m := by
              rw [abs_of_nonneg hγ]; linarith
      rw [norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hx2_pos _), abs_of_pos (by positivity : (0 : ℝ) < _)]
      have hdiv_le : (x / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * (m + k).factorial) ≤
          (x / 2) ^ k * (m.factorial : ℝ)⁻¹ :=
        (div_le_div₀ (pow_nonneg hx2_pos.le _) hpow (by positivity)
          (mul_le_mul_of_nonneg_left hfac1 (Nat.cast_nonneg _))).trans_eq (by
            rw [mul_one, div_eq_mul_inv])
      calc (x / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * (m + k).factorial) *
            |log (x / 2) + eulerMascheroniConstant - (harmonic (m + c) : ℝ)|
          ≤ ((x / 2) ^ k * (m.factorial : ℝ)⁻¹) *
              (|log (x / 2)| + eulerMascheroniConstant + c + m) := by gcongr
        _ = (x / 2) ^ k * ((|log (x / 2)| + eulerMascheroniConstant + c) * (m.factorial : ℝ)⁻¹ +
              (m : ℝ) / m.factorial) := by ring
    have hsumm : Summable fun m : ℕ ↦ ‖(-1 : ℝ) ^ m * (x / 2) ^ (2 * m + k) /
        ((m.factorial : ℝ) * (m + k).factorial) *
        (log (x / 2) + eulerMascheroniConstant - harmonic (m + c))‖ :=
      hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    rw [← (hS hx).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm).trans
      ((hsumm.tsum_le_tsum hterm hdom.summable).trans hdom.tsum_eq.le)
  have hmaj : Tendsto (fun x : ℝ ↦
      (x ^ (2 * k - 1) / (2 : ℝ) ^ k) * (x * |log (x / 2)|) * E₀ +
        (x ^ (2 * k) / (2 : ℝ) ^ k) * ((eulerMascheroniConstant + c) * E₀ + E₁))
      (𝓝[>] 0) (𝓝 0) := by
    have hp1 : Tendsto (fun x : ℝ ↦ x ^ (2 * k - 1) / (2 : ℝ) ^ k) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun x : ℝ ↦ x ^ (2 * k - 1) / (2 : ℝ) ^ k := by fun_prop
      simpa [zero_pow (by omega : 2 * k - 1 ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hp2 : Tendsto (fun x : ℝ ↦ x ^ (2 * k) / (2 : ℝ) ^ k) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun x : ℝ ↦ x ^ (2 * k) / (2 : ℝ) ^ k := by fun_prop
      simpa [zero_pow (by omega : 2 * k ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ((hp1.mul tendsto_mul_abs_log_div_two_nhdsGT_zero).mul_const E₀).add
      (hp2.mul_const ((eulerMascheroniConstant + c) * E₀ + E₁))
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with x ⟨hx0, hx2⟩
  rw [norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 k)]
  have hpow1 : x ^ k * (x / 2) ^ k = x ^ (2 * k) / (2 : ℝ) ^ k := by
    rw [div_pow, mul_div_assoc', ← pow_add, show k + k = 2 * k by omega]
  have hpow2 : x ^ (2 * k) = x ^ (2 * k - 1) * x := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
  calc x ^ k * |S x|
      ≤ x ^ k * ((x / 2) ^ k * ((|log (x / 2)| + eulerMascheroniConstant + c) * E₀ + E₁)) :=
        mul_le_mul_of_nonneg_left (hbound hx0 hx2.le) (pow_nonneg hx0.le k)
    _ = (x ^ (2 * k - 1) / (2 : ℝ) ^ k) * (x * |log (x / 2)|) * E₀ +
          (x ^ (2 * k) / (2 : ℝ) ^ k) * ((eulerMascheroniConstant + c) * E₀ + E₁) := by
        rw [← mul_assoc, hpow1, hpow2]; ring

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun x : ℝ ↦ x ^ p := continuous_id.rpow_const fun _ ↦ Or.inr hp.le
  simpa [zero_rpow hp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_rpow_mul_besselY_nhdsGT_zero_of_sin_ne_zero {ν : ℝ} (hν : 0 < ν)
    (hsin : sin (π * ν) ≠ 0) :
    Tendsto (fun x : ℝ ↦ x ^ ν * besselY ν x) (𝓝[>] 0) (𝓝 (-((2 : ℝ) ^ ν * Gamma ν / π))) := by
  have hev : (fun x : ℝ ↦ x ^ ν * besselY ν x) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦
        (cos (π * ν) / sin (π * ν)) * (x ^ (2 * ν) * (x ^ (-ν) * besselJ ν x)) -
          (sin (π * ν))⁻¹ * (x ^ (-(-ν)) * besselJ (-ν) x) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [besselY_of_sin_ne_zero hsin hx.ne', neg_neg]
    have hpow : x ^ (2 * ν) * x ^ (-ν) = x ^ ν := by
      rw [← rpow_add hx, show 2 * ν + -ν = ν by ring]
    linear_combination (cos (π * ν) / sin (π * ν) * besselJ ν x) * hpow.symm
  rw [tendsto_congr' hev]
  have hlim := (((tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 * ν)).mul
    (tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν)).const_mul
    (cos (π * ν) / sin (π * ν))).sub
    ((tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (-ν)).const_mul (sin (π * ν))⁻¹)
  have hGν : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
  have href' : sin (π * ν) * Gamma ν * Gamma (1 - ν) = π := by
    rw [mul_assoc, Gamma_mul_Gamma_one_sub, mul_div_cancel₀ _ hsin]
  have hG1ν : Gamma (1 - ν) ≠ 0 := fun h0 ↦ pi_ne_zero (by simpa [h0] using href'.symm)
  have hval : cos (π * ν) / sin (π * ν) * (0 * ((2 : ℝ) ^ ν * Gamma (ν + 1))⁻¹) -
      (sin (π * ν))⁻¹ * ((2 : ℝ) ^ (-ν) * Gamma (-ν + 1))⁻¹ = -((2 : ℝ) ^ ν * Gamma ν / π) := by
    rw [zero_mul, mul_zero, zero_sub, show -ν + 1 = 1 - ν by ring, rpow_neg zero_le_two,
      mul_inv, inv_inv]
    calc -((sin (π * ν))⁻¹ * (2 ^ ν * (Gamma (1 - ν))⁻¹))
        = -(2 ^ ν / (sin (π * ν) * Gamma (1 - ν))) := by ring
      _ = -(2 ^ ν * Gamma ν / (sin (π * ν) * Gamma ν * Gamma (1 - ν))) := by field_simp [hGν]
      _ = -((2 : ℝ) ^ ν * Gamma ν / π) := by rw [href']
  rwa [hval] at hlim

private lemma tendsto_pow_mul_besselY_natCast_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ x ^ k * besselY (k : ℝ) x) (𝓝[>] 0)
      (𝓝 (-((2 : ℝ) ^ k * ((k - 1).factorial : ℝ) / π))) := by
  set S₁ : ℝ → ℝ := fun x ↦ deriv (fun κ : ℝ ↦ besselJ κ x) k
  set S₂ : ℝ → ℝ := fun x ↦
    (-1 : ℝ) ^ k * deriv (fun κ : ℝ ↦ besselJ κ x) (-(k : ℝ)) +
      ∑ j ∈ Finset.range k,
        ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - k)
  have hS₁ : Tendsto (fun x : ℝ ↦ x ^ k * S₁ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pow_mul_deriv_order_series_nhdsGT_zero hk k S₁
      fun hx ↦ hasSum_deriv_order_besselJ_natCast hx k
  have hS₂ : Tendsto (fun x : ℝ ↦ x ^ k * S₂ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pow_mul_deriv_order_series_nhdsGT_zero hk 0 S₂ fun hx ↦ by
      simpa using hasSum_deriv_order_besselJ_neg_natCast hx k
  let P : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.range k, ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) *
      2 ^ k * (x / 2) ^ (2 * j)
  have hP : Tendsto P (𝓝[>] 0) (𝓝 (2 ^ k * ((k - 1).factorial : ℝ))) := by
    have hc : Continuous P := by dsimp [P]; fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rwa [show P 0 = (2 : ℝ) ^ (m + 1) * ((m + 1 - 1).factorial : ℝ) by
      dsimp [P]
      rw [Finset.sum_range_succ' _ m, Finset.sum_eq_zero fun i _ ↦ by
        simp [zero_pow (by omega : 2 * (i + 1) ≠ 0)], zero_add, Nat.factorial_zero, Nat.cast_one,
        div_one, Nat.sub_zero, pow_zero, mul_one, mul_comm]] at ht
  have hev : (fun x : ℝ ↦ x ^ k * besselY (k : ℝ) x) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ 1 / π * (x ^ k * S₁ x + x ^ k * S₂ x - P x) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hY := besselY_intCast (k : ℤ) hx
    rw [Int.cast_natCast, zpow_natCast] at hY
    have hsing : x ^ k * ∑ j ∈ Finset.range k,
        ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - k) = P x := by
      dsimp [P]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hz : (x / 2) ^ (k : ℤ) * (x / 2) ^ (2 * (j : ℤ) - k) = (x / 2) ^ (2 * j) := by
        rw [← zpow_add₀ (half_pos hx).ne',
          show (k : ℤ) + (2 * (j : ℤ) - k) = ((2 * j : ℕ) : ℤ) by omega, zpow_natCast]
      rw [show x ^ k = 2 ^ k * (x / 2) ^ (k : ℤ) by
        rw [zpow_natCast, div_pow, mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero)]]
      linear_combination (((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * 2 ^ k) * hz
    have hY' : besselY (k : ℝ) x = 1 / π * (S₁ x + S₂ x -
        ∑ j ∈ Finset.range k,
          ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - k)) := by
      dsimp only [S₁, S₂]; linarith [hY]
    rw [hY', mul_left_comm, mul_sub, mul_add, hsing]
  rw [tendsto_congr' hev]
  have hlim := ((hS₁.add hS₂).sub hP).const_mul (1 / π)
  rwa [show 1 / π * (0 + 0 - (2 : ℝ) ^ k * ((k - 1).factorial : ℝ)) =
      -((2 : ℝ) ^ k * ((k - 1).factorial : ℝ) / π) by ring] at hlim

/-- **Small-argument pole asymptotic** for `Real.besselY` at positive order `0 < ν`:
`x ^ ν * Y_ν(x) → -(2^ν * Γ(ν) / π)` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_besselY_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x : ℝ ↦ x ^ ν * besselY ν x) (𝓝[>] 0)
      (𝓝 (-((2 : ℝ) ^ ν * Gamma ν / π))) := by
  by_cases hsin : sin (π * ν) = 0
  · obtain ⟨m, hνm⟩ := eq_intCast_of_sin_pi_mul_eq_zero hsin
    have hm_pos : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
    let k : ℕ := m.toNat
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hνk : ν = (k : ℝ) := by
      rw [hνm]; exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
    rw [hνk, show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by push_cast [hk1]; ring, Gamma_nat_eq_factorial,
      show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by push_cast [hk1]; ring, rpow_natCast]
    refine (tendsto_pow_mul_besselY_natCast_nhdsGT_zero hk1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [rpow_natCast]
  · exact tendsto_rpow_mul_besselY_nhdsGT_zero_of_sin_ne_zero hν hsin

/-- Two-sided small-argument bounds on `(0, 1]` for `0 < ν`:
`c * x ^ (-2 ν) ≤ J_ν(x)^2 + Y_ν(x)^2 ≤ C * x ^ (-2 ν)`. -/
theorem exists_bounds_besselJ_sq_add_besselY_sq_Ioc {ν : ℝ} (hν : 0 < ν) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      c * x ^ (-(2 * ν)) ≤ besselJ ν x ^ 2 + besselY ν x ^ 2 ∧
        besselJ ν x ^ 2 + besselY ν x ^ 2 ≤ C * x ^ (-(2 * ν)) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (2 * ν) * (besselJ ν x ^ 2 + besselY ν x ^ 2)
  let L : ℝ := ((2 : ℝ) ^ ν * Gamma ν / π) ^ 2
  have hL : 0 < L := by positivity [Gamma_pos_of_pos hν]
  have hJ0 : Tendsto (fun x : ℝ ↦ x ^ ν * besselJ ν x) (𝓝[>] 0) (𝓝 0) := by
    have hlim := (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 * ν)).mul
      (tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν)
    rw [zero_mul] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
    dsimp only; rw [← mul_assoc, ← rpow_add hx, show 2 * ν + -ν = ν by ring]
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 L) := by
    have hlim := (hJ0.pow 2).add ((tendsto_rpow_mul_besselY_nhdsGT_zero hν).pow 2)
    rw [show (0 : ℝ) ^ 2 + (-((2 : ℝ) ^ ν * Gamma ν / π)) ^ 2 = L by dsimp [L]; ring] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
    dsimp only [g]; rw [show x ^ (2 * ν) = (x ^ ν) ^ 2 by
      rw [← rpow_two, ← rpow_mul hx.le, mul_comm]]; ring
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_lim (L / 2) (half_pos hL)
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul
      ((ContinuousOn.pow
        (fun _ hx ↦ (hasDerivAt_besselJ ν hx).continuousAt.continuousWithinAt) 2).add
        ((contDiffOn_besselY_Ioi ν).continuousOn.pow 2))
  have hIcc_ne : (Icc δ₀ 1).Nonempty := ⟨1, right_mem_Icc.mpr (min_le_right _ _)⟩
  have hsub : Icc δ₀ 1 ⊆ Ioi 0 := fun _ hx ↦ hδ₀.trans_le hx.1
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne (hg_cont.mono hsub)
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne (hg_cont.mono hsub)
  let c : ℝ := min (L / 2) (g x_min)
  let C : ℝ := max (3 * L / 2) (g x_max)
  have hg_min_pos : 0 < g x_min :=
    mul_pos (rpow_pos_of_pos (hδ₀.trans_le hx_min_mem.1) _)
      (besselJ_sq_add_besselY_sq_pos ν (hδ₀.trans_le hx_min_mem.1))
  refine ⟨c, C, lt_min (half_pos hL) hg_min_pos,
    (min_le_left _ _).trans ((by linarith : L / 2 ≤ 3 * L / 2).trans (le_max_left _ _)),
    fun x ⟨hx0, hx1⟩ ↦ ?_⟩
  have hg_bd : c ≤ g x ∧ g x ≤ C := by
    by_cases hxδ : x < δ₀
    · have hdist : |g x - L| < L / 2 := by
        simpa [Real.dist_eq] using hδ_bd hx0
          (by simpa [Real.dist_eq, sub_zero, abs_of_pos hx0] using hxδ.trans_le (min_le_left _ _))
      exact ⟨(min_le_left _ _).trans (by linarith [(abs_lt.mp hdist).1]),
        (by linarith [(abs_lt.mp hdist).2] : g x ≤ 3 * L / 2).trans (le_max_left _ _)⟩
    · push Not at hxδ
      exact ⟨(min_le_right _ _).trans (hx_min ⟨hxδ, hx1⟩),
        (hx_max ⟨hxδ, hx1⟩).trans (le_max_right _ _)⟩
  have hinv_pos : 0 < x ^ (-(2 * ν)) := rpow_pos_of_pos hx0 _
  have hmul : x ^ (-(2 * ν)) * g x = besselJ ν x ^ 2 + besselY ν x ^ 2 := by
    dsimp only [g]; rw [← mul_assoc, ← rpow_add hx0, neg_add_cancel, rpow_zero, one_mul]
  rw [← hmul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hg_bd.1 hinv_pos.le],
    by linarith [mul_le_mul_of_nonneg_left hg_bd.2 hinv_pos.le]⟩

/-! ### Sonin–Pólya large-argument upper and lower bounds for all `ν : ℝ` -/

private lemma hasDerivAt_deriv_of_sub_div {f fm fp : ℝ → ℝ}
    (hf : ∀ {x : ℝ}, 0 < x → deriv f x = (fm x - fp x) / 2)
    (hm : ∀ {x : ℝ}, 0 < x → HasDerivAt fm (deriv fm x) x)
    (hp : ∀ {x : ℝ}, 0 < x → HasDerivAt fp (deriv fp x) x)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ deriv f y) (deriv (deriv f) x) x := by
  have hev : deriv f =ᶠ[𝓝 x] fun y ↦ (fm y - fp y) / 2 :=
    eventually_gt_nhds hx |>.mono fun _ hy ↦ hf hy
  have hd := (((hm hx).sub (hp hx)).div_const 2).congr_of_eventuallyEq hev
  simpa only [hd.deriv] using hd

private lemma liouville_ode_sqrt_mul_of_bessel_ode (ν : ℝ) (f : ℝ → ℝ)
    (hf1 : ∀ {x : ℝ}, 0 < x → HasDerivAt f (deriv f x) x)
    (hf2 : ∀ {x : ℝ}, 0 < x → HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hode : ∀ {x : ℝ}, 0 < x →
      x ^ 2 * deriv (deriv f) x + x * deriv f x + (x ^ 2 - ν ^ 2) * f x = 0)
    {x : ℝ} (hx : 0 < x) :
    let u : ℝ → ℝ := fun y ↦ √y * f y
    let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * f y + √y * deriv f y
    HasDerivAt u (u' x) x ∧
      HasDerivAt u' (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * u x) x := by
  intro u u'
  have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hu : HasDerivAt u (u' x) x := (hasDerivAt_sqrt hx.ne').mul (hf1 hx)
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * x * √x))) x := by
    have h := ((hasDerivAt_sqrt hx.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
    refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  refine ⟨hu, ((hd_inv.mul (hf1 hx)).add ((hasDerivAt_sqrt hx.ne').mul (hf2 hx))).congr_deriv ?_⟩
  have hode_x := hode hx
  dsimp only [u]; field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; linear_combination 8 * x * hode_x

private lemma sonin_polya_bound_of_bessel_ode (ν : ℝ) (f : ℝ → ℝ)
    (hf1 : ∀ {x : ℝ}, 0 < x → HasDerivAt f (deriv f x) x)
    (hf2 : ∀ {x : ℝ}, 0 < x → HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hode : ∀ {x : ℝ}, 0 < x →
      x ^ 2 * deriv (deriv f) x + x * deriv f x + (x ^ 2 - ν ^ 2) * f x = 0) :
    ∃ M > 0, ∀ x : ℝ, 1 ≤ x →
      |√x * f x| ≤ M ∧ |1 / (2 * √x) * f x + √x * deriv f x| ≤ M := by
  let a : ℝ := ν ^ 2 - 1 / 4
  let u : ℝ → ℝ := fun y ↦ √y * f y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * f y + √y * deriv f y
  let q : ℝ → ℝ := fun y ↦ 1 - a / y ^ 2
  have hf_cont : ContinuousOn f (Ioi 0) := fun _ hx ↦ (hf1 hx).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn (deriv f) (Ioi 0) :=
    fun _ hx ↦ (hf2 hx).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Ioi 0) := continuous_sqrt.continuousOn.mul hf_cont
  have hu'_cont : ContinuousOn u' (Ioi 0) :=
    ((ContinuousOn.div continuousOn_const (continuousOn_const.mul continuous_sqrt.continuousOn)
      fun _ hy ↦ mul_ne_zero two_ne_zero (sqrt_pos.mpr hy).ne').mul hf_cont).add
      (continuous_sqrt.continuousOn.mul hf'_cont)
  have hq_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt q (2 * a / y ^ 3) y := fun {y} hy ↦ by
    have hd := (((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy.ne')).const_mul a).congr_of_eventuallyEq
      (.of_forall fun t ↦ div_eq_mul_inv a (t ^ 2)) |>.const_sub 1
    refine hd.congr_deriv ?_; field_simp [hy.ne']; ring
  have hd_u : ∀ {y : ℝ}, 0 < y → HasDerivAt (fun t ↦ (u t) ^ 2) (2 * u y * u' y) y :=
    fun {y} hy ↦ by
      convert ((liouville_ode_sqrt_mul_of_bessel_ode ν f hf1 hf2 hode hy).1.pow 2) using 1
      dsimp [u, u']; ring
  have hd_u' : ∀ {y : ℝ}, 0 < y → HasDerivAt (fun t ↦ (u' t) ^ 2) (2 * u' y * (-q y * u y)) y :=
    fun {y} hy ↦ by
      convert ((liouville_ode_sqrt_mul_of_bessel_ode ν f hf1 hf2 hode hy).2.pow 2) using 1
      dsimp [q, u, u', a]; ring
  by_cases ha : a ≤ 0
  · let E₁ : ℝ → ℝ := fun y ↦ q y * (u y) ^ 2 + (u' y) ^ 2
    have hE₁_deriv : ∀ y ∈ Ici (1 : ℝ), HasDerivAt E₁ ((2 * a / y ^ 3) * (u y) ^ 2) y :=
      fun y hy ↦ by
        have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
        exact (((hq_deriv hy0).mul (hd_u hy0)).add (hd_u' hy0)).congr_deriv (by ring)
    have hE₁_anti : AntitoneOn E₁ (Ici 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
        (((continuousOn_const.sub (continuousOn_const.div (by fun_prop)
          fun _ hy ↦ pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hy).ne')).mul
          ((hu_cont.mono fun _ hy ↦ lt_of_lt_of_le zero_lt_one hy).pow 2)).add
          ((hu'_cont.mono fun _ hy ↦ lt_of_lt_of_le zero_lt_one hy).pow 2))
        (fun y hy ↦ (hE₁_deriv y (interior_subset hy)).hasDerivWithinAt)
        (fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (pow_nonneg (lt_of_lt_of_le zero_lt_one (interior_subset hy)).le _)) (sq_nonneg _))
    let M : ℝ := √(max (E₁ 1) 1)
    refine ⟨M, sqrt_pos.mpr (lt_max_of_lt_right zero_lt_one), fun x hx1 ↦ ?_⟩
    have hq_ge : 1 ≤ q x := by dsimp [q]; linarith [div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg x)]
    have hE_le : E₁ x ≤ M ^ 2 := by
      rw [sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
      exact (hE₁_anti (mem_Ici.mpr le_rfl) hx1 hx1).trans (le_max_left _ _)
    have hu_sq : (u x) ^ 2 ≤ M ^ 2 :=
      ((le_mul_of_one_le_left (sq_nonneg _) hq_ge).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans hE_le
    have hu'_sq : (u' x) ^ 2 ≤ M ^ 2 :=
      (le_add_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _))).trans hE_le
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hu_sq (sqrt_nonneg _)),
      abs_le.mpr (abs_le_of_sq_le_sq' hu'_sq (sqrt_nonneg _))⟩
  · push Not at ha
    let x₀ : ℝ := max 1 (√(2 * a))
    have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
    have hq_bounds : ∀ {y : ℝ}, x₀ ≤ y → 1 / 2 ≤ q y ∧ q y ≤ 1 := fun {y} hy ↦ by
      have hsq : 2 * a ≤ y ^ 2 := (sq_sqrt (by linarith)).symm.le.trans
        (sq_le_sq' (by linarith [sqrt_nonneg (2 * a)]) ((le_max_right _ _).trans hy))
      have hdiv_le : a / y ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos (hx₀_pos.trans_le hy))]; linarith
      have hdiv_nn : 0 ≤ a / y ^ 2 := div_nonneg ha.le (sq_nonneg _)
      dsimp [q]; exact ⟨by linarith, by linarith⟩
    let E₂ : ℝ → ℝ := fun y ↦ (u y) ^ 2 + (u' y) ^ 2 / q y
    have hE₂_deriv : ∀ y ∈ Ici x₀,
        HasDerivAt E₂ (-((u' y) ^ 2 * (2 * a / y ^ 3) / (q y) ^ 2)) y := fun y hy ↦ by
      have hy0 : 0 < y := hx₀_pos.trans_le hy
      have hqy : 0 < q y := lt_of_lt_of_le (by norm_num) (hq_bounds hy).1
      refine ((hd_u hy0).add ((hd_u' hy0).div (hq_deriv hy0) hqy.ne')).congr_deriv ?_
      field_simp [hqy.ne']; ring
    have hE₂_anti : AntitoneOn E₂ (Ici x₀) := by
      have hq_cont : ContinuousOn q (Ici x₀) := continuousOn_const.sub (continuousOn_const.div
        (by fun_prop) fun _ hy ↦ pow_ne_zero 2 (hx₀_pos.trans_le (mem_Ici.mp hy)).ne')
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀)
        (((hu_cont.mono fun _ hy ↦ hx₀_pos.trans_le hy).pow 2).add
          (((hu'_cont.mono fun _ hy ↦ hx₀_pos.trans_le hy).pow 2).div hq_cont
            fun _ hy ↦ (lt_of_lt_of_le (by norm_num) (hq_bounds hy).1).ne'))
        (fun y hy ↦ (hE₂_deriv y (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ by
          have hy0 : 0 < y := hx₀_pos.trans_le (interior_subset hy)
          have hqy : 0 < q y := lt_of_lt_of_le (by norm_num) (hq_bounds (interior_subset hy)).1
          exact neg_nonpos.mpr (by positivity)
    have hIcc_ne : (Icc (1 : ℝ) x₀).Nonempty := ⟨1, left_mem_Icc.mpr hx₀_ge1⟩
    obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
      ((hu_cont.mono fun _ (hy : _ ∈ Icc 1 x₀) ↦ lt_of_lt_of_le zero_lt_one hy.1).abs)
    obtain ⟨xm', _, hxm'⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
      ((hu'_cont.mono fun _ (hy : _ ∈ Icc 1 x₀) ↦ lt_of_lt_of_le zero_lt_one hy.1).abs)
    let C₁ : ℝ := max (max |u xm| |u' xm'|) 1
    let C₂ : ℝ := √(max (E₂ x₀) 1)
    refine ⟨max C₁ C₂, lt_max_of_lt_left (lt_max_of_lt_right zero_lt_one), fun x hx1 ↦ ?_⟩
    by_cases hxx₀ : x ≤ x₀
    · exact ⟨(hxm ⟨hx1, hxx₀⟩).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _))),
        (hxm' ⟨hx1, hxx₀⟩).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _)))⟩
    · push Not at hxx₀
      obtain ⟨hq_half, hq_le1⟩ := hq_bounds hxx₀.le
      have hqx : 0 < q x := lt_of_lt_of_le (by norm_num) hq_half
      have hE_le : E₂ x ≤ C₂ ^ 2 := by
        rw [sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
        exact (hE₂_anti (mem_Ici.mpr le_rfl) hxx₀.le hxx₀.le).trans (le_max_left _ _)
      have hu_sq : (u x) ^ 2 ≤ C₂ ^ 2 :=
        (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hqx.le)).trans hE_le
      have hu'_sq : (u' x) ^ 2 ≤ C₂ ^ 2 :=
        (((le_div_iff₀ hqx).mpr (mul_le_of_le_one_right (sq_nonneg _) hq_le1)).trans
          (le_add_of_nonneg_left (sq_nonneg _))).trans hE_le
      exact ⟨(abs_le.mpr (abs_le_of_sq_le_sq' hu_sq (sqrt_nonneg _))).trans (le_max_right _ _),
        (abs_le.mpr (abs_le_of_sq_le_sq' hu'_sq (sqrt_nonneg _))).trans (le_max_right _ _)⟩

/-- **Sonin–Pólya Liouville energy bound** for `Real.besselJ`: for every `ν : ℝ`, both
`u_J(x) = √x * J_ν(x)` and its derivative `u_J'(x)` are uniformly bounded on `[1, ∞)`. -/
theorem exists_abs_sqrt_mul_besselJ_and_deriv_le (ν : ℝ) :
    ∃ M > 0, ∀ x : ℝ, 1 ≤ x →
      |√x * besselJ ν x| ≤ M ∧ |1 / (2 * √x) * besselJ ν x + √x * deriv (besselJ ν) x| ≤ M :=
  sonin_polya_bound_of_bessel_ode ν (besselJ ν)
    (fun hx ↦ (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_of_sub_div (deriv_besselJ_eq_sub_div ν)
      (fun hx ↦ (hasDerivAt_besselJ_div (ν - 1) hx).differentiableAt.hasDerivAt)
      (fun hx ↦ (hasDerivAt_besselJ_div (ν + 1) hx).differentiableAt.hasDerivAt))
    (fun hx ↦ sq_mul_deriv_deriv_besselJ_add ν hx)

/-- **Sonin–Pólya Liouville energy bound** for `Real.besselY`: for every `ν : ℝ`, both
`u_Y(x) = √x * Y_ν(x)` and its derivative `u_Y'(x)` are uniformly bounded on `[1, ∞)`. -/
theorem exists_abs_sqrt_mul_besselY_and_deriv_le (ν : ℝ) :
    ∃ M > 0, ∀ x : ℝ, 1 ≤ x →
      |√x * besselY ν x| ≤ M ∧ |1 / (2 * √x) * besselY ν x + √x * deriv (besselY ν) x| ≤ M :=
  sonin_polya_bound_of_bessel_ode ν (besselY ν)
    (fun hx ↦ (hasDerivAt_besselY ν hx).differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_of_sub_div (deriv_besselY_eq_sub_div ν)
      (fun hx ↦ (hasDerivAt_besselY_div (ν - 1) hx).differentiableAt.hasDerivAt)
      (fun hx ↦ (hasDerivAt_besselY_div (ν + 1) hx).differentiableAt.hasDerivAt))
    (fun hx ↦ sq_mul_deriv_deriv_besselY_add ν hx)

private lemma abs_le_mul_rpow_neg_half_of_sqrt_mul_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hbd : ∀ x : ℝ, 1 ≤ x → |√x * f x| ≤ M) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |f x| ≤ C * x ^ (-(1 / 2 : ℝ)) :=
  ⟨M, hM, fun x hx1 ↦ by
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [rpow_neg hx.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀' (sqrt_pos.mpr hx)]
    simpa [abs_mul, abs_of_nonneg (sqrt_nonneg x)] using hbd x hx1⟩

/-- **Sonin–Pólya large-argument bound** for `Real.besselY`: for every `ν : ℝ`, there exists
`C > 0` such that `|Y_ν(x)| ≤ C * x ^ (-1 / 2)` for all `1 ≤ x`. -/
theorem exists_abs_besselY_le_rpow_neg_half (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |besselY ν x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨M, hM, hbd⟩ := exists_abs_sqrt_mul_besselY_and_deriv_le ν
  exact abs_le_mul_rpow_neg_half_of_sqrt_mul_le hM fun x hx ↦ (hbd x hx).1

/-- **Sonin–Pólya two-sided large-argument bounds** for all `ν : ℝ`: there exist `0 < c ≤ C` such
that `c * x⁻¹ ≤ J_ν(x)^2 + Y_ν(x)^2 ≤ C * x⁻¹` for all `1 ≤ x`. -/
theorem exists_bounds_besselJ_sq_add_besselY_sq_Ici (ν : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      c * x⁻¹ ≤ besselJ ν x ^ 2 + besselY ν x ^ 2 ∧
        besselJ ν x ^ 2 + besselY ν x ^ 2 ≤ C * x⁻¹ := by
  obtain ⟨MJ, hMJ, hJ⟩ := exists_abs_sqrt_mul_besselJ_and_deriv_le ν
  obtain ⟨MY, hMY, hY⟩ := exists_abs_sqrt_mul_besselY_and_deriv_le ν
  let D : ℝ := MJ ^ 2 + MY ^ 2
  have hD : 0 < D := by positivity
  let c : ℝ := (2 / π) ^ 2 / D
  let C : ℝ := max D c
  have hc : 0 < c := by positivity
  refine ⟨c, C, hc, le_max_right D c, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsx : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  set a : ℝ := √x * besselJ ν x
  set b : ℝ := √x * besselY ν x
  set a' : ℝ := 1 / (2 * √x) * besselJ ν x + √x * deriv (besselJ ν) x
  set b' : ℝ := 1 / (2 * √x) * besselY ν x + √x * deriv (besselY ν) x
  have hwr : a * b' - a' * b = 2 / π := by
    have hw := wronskian_besselJ_besselY ν hx
    have hcalc : a * b' - a' * b =
        x * (besselJ ν x * deriv (besselY ν) x - deriv (besselJ ν) x * besselY ν x) := by
      dsimp only [a, b, a', b']
      field_simp [hsx]
      rw [sq_sqrt hx.le]
      ring
    rw [hcalc, hw]
    field_simp [pi_ne_zero, hx.ne']
  have hcs : (a * b' - a' * b) ^ 2 ≤ (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) := by
    nlinarith [sq_nonneg (a * a' + b * b')]
  have hsum_ab : a ^ 2 + b ^ 2 = x * (besselJ ν x ^ 2 + besselY ν x ^ 2) := by
    dsimp only [a, b]
    rw [mul_pow, mul_pow, sq_sqrt hx.le]
    ring
  have hsum_uv : a ^ 2 + b ^ 2 ≤ D := add_le_add
    ((sq_abs a).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hJ x hx1).1 2))
    ((sq_abs b).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hY x hx1).1 2))
  have hsum_uv' : a' ^ 2 + b' ^ 2 ≤ D := add_le_add
    ((sq_abs a').symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hJ x hx1).2 2))
    ((sq_abs b').symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hY x hx1).2 2))
  have hlo : (2 / π) ^ 2 ≤ (a ^ 2 + b ^ 2) * D := by
    rw [← hwr]; exact hcs.trans (mul_le_mul_of_nonneg_left hsum_uv' (by positivity))
  have hlo_ab : c ≤ a ^ 2 + b ^ 2 := (div_le_iff₀ hD).mpr hlo
  have hx_inv_pos : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  constructor
  · calc c * x⁻¹ ≤ (a ^ 2 + b ^ 2) * x⁻¹ := mul_le_mul_of_nonneg_right hlo_ab hx_inv_pos
      _ = besselJ ν x ^ 2 + besselY ν x ^ 2 := by
          rw [hsum_ab, mul_comm x _, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
  · calc besselJ ν x ^ 2 + besselY ν x ^ 2
        = (a ^ 2 + b ^ 2) * x⁻¹ := by
          rw [hsum_ab, mul_comm x _, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
      _ ≤ D * x⁻¹ := mul_le_mul_of_nonneg_right hsum_uv hx_inv_pos
      _ ≤ C * x⁻¹ := mul_le_mul_of_nonneg_right (le_max_left D c) hx_inv_pos

/-! ### Spherical half-integer modulus identity -/

/-- Exact spherical modulus identity `J_{1/2}(x)^2 + Y_{1/2}(x)^2 = 2 / (π x)` for `0 < x`. -/
theorem besselJ_sq_add_besselY_sq_one_half {x : ℝ} (hx : 0 < x) :
    besselJ (1 / 2) x ^ 2 + besselY (1 / 2) x ^ 2 = 2 / (π * x) := by
  rw [besselY_one_half hx, besselJ_one_half hx, neg_mul, neg_sq, mul_pow, mul_pow,
    sq_sqrt (by positivity)]
  linear_combination (2 / (π * x)) * sin_sq_add_cos_sq x

end Real

end

module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Modified Bessel–Ordinary Bessel Bridge and Parseval Integral Representations

Analytic bridge between the integer-order complex modified Bessel function `Complex.besselI` and
the ordinary Bessel function `Complex.besselJ`, Parseval / Schläfli cosine-exponential integral
representations on `[0, π]` for complex and real `besselI` and `besselJ` at integer and zero
orders, uniform exponential bounds in terms of `|z.re|`, and Schwarz reflection for integer-order
`Complex.besselI`.

## Main declarations

* `Complex.besselI_nat_eq_besselJ`, `Complex.besselI_int_eq_besselJ`,
  `Complex.besselI_zero_eq_besselJ_zero`, `Complex.besselI_zero_neg`: analytic bridge
  `I_n(z) = i^{-n} J_n(i z)` for natural, integer, and zero orders, and evenness of `I_0`.
* `Complex.besselI_int_eq_integral`, `Complex.besselI_nat_eq_integral`,
  `Complex.besselI_zero_eq_integral`, `Complex.besselI_zero_eq_integral_neg`,
  `Complex.besselI_zero_eq_integral_cosh`: Parseval / Schläfli integral representations of
  `Complex.besselI` on `[0, π]`.
* `Real.besselI_int_eq_integral`, `Real.besselI_zero_eq_integral`,
  `Real.besselI_zero_eq_integral_cosh`: real Parseval / Schläfli integral representations of
  `Real.besselI` on `[0, π]` for all `n : ℤ` and `x : ℝ`.
* `Complex.besselJ_zero_eq_integral_cos`, `Real.besselJ_zero_eq_integral_cos_sin`,
  `Real.besselJ_zero_eq_integral_cos_cos`: complex and real cosine/sine integral representations
  of `J_0` on `[0, π]`.
* `Complex.norm_besselI_int_le_exp_abs_re`, `Complex.norm_besselI_zero_le_exp_abs_re`,
  `Real.abs_besselI_int_le_exp_abs`, `Real.abs_besselI_zero_le_exp_abs`,
  `Complex.besselI_int_conj`, `Complex.besselI_zero_conj`: uniform exponential bounds and Schwarz
  reflection for integer-order `besselI`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

/-! ### Analytic bridge between `Complex.besselI` and `Complex.besselJ` -/

namespace Complex

/-- Analytic bridge `I_n(z) = (-i)^n J_n(i z)` for natural order `n : ℕ` and `z : ℂ`. -/
theorem besselI_nat_eq_besselJ (n : ℕ) (z : ℂ) :
    besselI (n : ℂ) z = (-I) ^ n * besselJ n (I * z) := by
  refine (hasSum_besselI_natCast n z).unique ?_
  refine ((hasSum_besselJ_natCast n (I * z)).mul_left ((-I) ^ n)).congr_fun fun j ↦ ?_
  have hmul : I * z / 2 = I * (z / 2) := by ring
  have hI2 : (-1 : ℂ) ^ j * I ^ (2 * j) = 1 := by
    rw [pow_mul, I_sq, ← mul_pow]; norm_num
  have hIn : (-I) ^ n * I ^ n = 1 := by
    rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  rw [hmul, mul_pow, pow_add I]
  calc (z / 2) ^ (2 * j + n) / ((j.factorial : ℂ) * (j + n).factorial)
      = ((-I) ^ n * I ^ n) * ((-1 : ℂ) ^ j * I ^ (2 * j)) *
        ((z / 2) ^ (2 * j + n) / ((j.factorial : ℂ) * (j + n).factorial)) := by
        rw [hIn, hI2, one_mul, one_mul]
    _ = (-I) ^ n * ((-1 : ℂ) ^ j * (I ^ (2 * j) * I ^ n * (z / 2) ^ (2 * j + n)) /
        ((j.factorial : ℂ) * (j + n).factorial)) := by ring

/-- Analytic bridge `I_n(z) = i^{-n} J_n(i z)` for integer order `n : ℤ` and `z : ℂ`. -/
theorem besselI_int_eq_besselJ (n : ℤ) (z : ℂ) :
    besselI (n : ℂ) z = I ^ (-n) * besselJ n (I * z) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_I]
    exact besselI_nat_eq_besselJ m z
  · rw [Int.cast_neg, besselI_neg_int, besselJ_neg_int, Int.cast_natCast, neg_neg,
      zpow_natCast, zpow_natCast, ← mul_assoc, ← mul_pow, mul_neg_one]
    exact besselI_nat_eq_besselJ m z

/-- Order-zero analytic bridge `I_0(z) = J_0(i z)` for every `z : ℂ`. -/
theorem besselI_zero_eq_besselJ_zero (z : ℂ) :
    besselI 0 z = besselJ 0 (I * z) := by
  simpa using besselI_nat_eq_besselJ 0 z

/-- Evenness of the order-zero complex modified Bessel function: `I_0(-z) = I_0(z)`. -/
@[simp]
theorem besselI_zero_neg (z : ℂ) : besselI 0 (-z) = besselI 0 z := by
  simpa using besselI_int_neg 0 z

/-! ### Parseval / Schläfli integral representations for `Complex.besselI` and `Complex.besselJ` -/

/-- **Parseval / Schläfli integral representation** for `Complex.besselI` at integer order:
`I_n(z) = (1 / π) ∫_0^π exp(z cos θ) cos(n θ) dθ`. -/
theorem besselI_int_eq_integral (n : ℤ) (z : ℂ) :
    besselI (n : ℂ) z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, exp (z * cos θ) * cos (n * θ) := by
  rw [besselI_int_eq_besselJ, besselJ_int_eq_integral]
  let f : ℝ → ℂ := fun θ ↦ exp (I * (I * z * Real.sin θ - n * θ))
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    intro θ
    dsimp [f]
    rw [Real.sin_add_two_pi, ofReal_add, ofReal_mul, ofReal_ofNat]
    have harg : I * (I * z * Real.sin θ - n * (θ + 2 * Real.pi)) =
        I * (I * z * Real.sin θ - n * θ) + (-n : ℤ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [harg, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : ∫ θ in (-Real.pi)..Real.pi, f θ =
      ∫ φ in (-Real.pi)..Real.pi, f (φ - Real.pi / 2) := by
    have h1 := hf_per.intervalIntegral_add_eq (-Real.pi) (-Real.pi - Real.pi / 2)
    have h2 : (-Real.pi : ℝ) + 2 * Real.pi = Real.pi := by ring
    have h3 : (-Real.pi - Real.pi / 2 : ℝ) + 2 * Real.pi = Real.pi - Real.pi / 2 := by ring
    rw [h2, h3] at h1
    rw [h1, ← intervalIntegral.integral_comp_sub_right f (Real.pi / 2)]
  change I ^ (-n) * ((2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, f θ) = _
  rw [hshift, mul_left_comm, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℂ := fun φ ↦ exp (z * cos φ) * exp (-(I * n * φ))
  have hfg : ∫ φ in (-Real.pi)..Real.pi, I ^ (-n) * f (φ - Real.pi / 2) =
      ∫ φ in (-Real.pi)..Real.pi, g φ := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp [f, g]
    rw [Real.sin_sub_pi_div_two, ofReal_neg, ofReal_cos, ofReal_sub, ofReal_div, ofReal_ofNat]
    have harg : I * (I * z * -cos (φ : ℂ) - n * (φ - Real.pi / 2)) =
        z * cos (φ : ℂ) + -(I * n * φ) + n * (Real.pi / 2 * I) := by
      linear_combination -z * cos (φ : ℂ) * I_sq
    rw [harg, exp_add, exp_add, exp_intCast_mul, exp_pi_div_two_mul_I]
    have hcancel : I ^ (-n) * I ^ n = 1 := by
      rw [← zpow_add₀ I_ne_zero, neg_add_cancel, zpow_zero]
    calc I ^ (-n) * (exp (z * cos (φ : ℂ)) * exp (-(I * n * φ)) * I ^ n)
        = (I ^ (-n) * I ^ n) * (exp (z * cos (φ : ℂ)) * exp (-(I * n * φ))) := by ring
      _ = exp (z * cos (φ : ℂ)) * exp (-(I * n * φ)) := by rw [hcancel, one_mul]
  rw [hfg]
  have hg_cont : Continuous g := by fun_prop
  have hsplit : ∫ φ in (-Real.pi)..Real.pi, g φ =
      (∫ φ in (-Real.pi)..0, g φ) + ∫ φ in (0 : ℝ)..Real.pi, g φ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)).symm
  have hneg : ∫ φ in (-Real.pi)..0, g φ =
      ∫ φ in (0 : ℝ)..Real.pi, exp (z * cos φ) * exp (I * n * φ) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g).symm
    rw [neg_zero] at h
    rw [h]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp [g]
    rw [ofReal_neg, cos_neg, mul_neg, neg_neg]
  rw [hsplit, hneg, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun φ : ℝ ↦
      exp (z * cos φ) * exp (I * n * φ)).intervalIntegrable 0 Real.pi)
    (hg_cont.intervalIntegrable 0 Real.pi)]
  have hcomb : ∫ φ in (0 : ℝ)..Real.pi,
        (exp (z * cos φ) * exp (I * n * φ) + g φ) =
      2 * ∫ φ in (0 : ℝ)..Real.pi, exp (z * cos φ) * cos (n * φ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp [g]
    have hcos : cos ((n : ℂ) * φ) = (exp (I * n * φ) + exp (-(I * n * φ))) / 2 := by
      rw [Complex.cos, show (n : ℂ) * φ * I = I * n * φ by ring,
        show -((n : ℂ) * φ) * I = -(I * n * φ) by ring]
    rw [hcos]
    ring
  rw [hcomb, ← mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  field_simp [hpi]

/-- Parseval / Schläfli integral representation for `Complex.besselI` at natural order `n : ℕ`:
`I_n(z) = (1 / π) ∫_0^π exp(z cos θ) cos(n θ) dθ`. -/
theorem besselI_nat_eq_integral (n : ℕ) (z : ℂ) :
    besselI (n : ℂ) z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, exp (z * cos θ) * cos (n * θ) := by
  simpa using besselI_int_eq_integral (n : ℤ) z

/-- Parseval integral representation `I_0(z) = (1 / π) ∫_0^π exp(z cos θ) dθ`. -/
theorem besselI_zero_eq_integral (z : ℂ) :
    besselI 0 z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, exp (z * cos θ) := by
  simpa using besselI_nat_eq_integral 0 z

/-- Negated-argument Parseval integral `I_0(z) = (1 / π) ∫_0^π exp(-z cos θ) dθ`. -/
theorem besselI_zero_eq_integral_neg (z : ℂ) :
    besselI 0 z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, exp (-z * cos θ) := by
  rw [← besselI_zero_neg z, besselI_zero_eq_integral (-z)]

/-- Hyperbolic-cosine integral representation `I_0(z) = (1 / π) ∫_0^π cosh(z cos θ) dθ`. -/
theorem besselI_zero_eq_integral_cosh (z : ℂ) :
    besselI 0 z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, cosh (z * cos θ) := by
  have h1 := besselI_zero_eq_integral z
  have h2 := besselI_zero_eq_integral_neg z
  have hadd : 2 * besselI 0 z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, (exp (z * cos θ) + exp (-z * cos θ)) := by
    rw [two_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦ exp (z * cos θ)).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun θ : ℝ ↦ exp (-z * cos θ)).intervalIntegrable 0 Real.pi),
      mul_add, ← h1, ← h2]
  have hcosh : ∫ θ in (0 : ℝ)..Real.pi, (exp (z * cos θ) + exp (-z * cos θ)) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, cosh (z * cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Complex.cosh, neg_mul]
    ring
  rw [hcosh] at hadd
  linear_combination hadd / 2

/-- Cosine integral representation `J_0(z) = (1 / π) ∫_0^π cos(z cos θ) dθ` for `z : ℂ`. -/
theorem besselJ_zero_eq_integral_cos (z : ℂ) :
    besselJ 0 z = (1 / (Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..Real.pi, cos (z * cos θ) := by
  have hbridge : besselJ 0 z = besselI 0 (-I * z) := by
    rw [besselI_zero_eq_besselJ_zero]
    congr 1
    linear_combination z * I_sq
  rw [hbridge, besselI_zero_eq_integral_cosh]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show -I * z * cos (θ : ℂ) = -(z * cos (θ : ℂ) * I) by ring, cosh_neg, cosh_mul_I]

/-! ### Uniform exponential bounds and Schwarz reflection for `Complex.besselI` -/

/-- Uniform exponential bound `‖I_n(z)‖ ≤ exp |z.re|` for every `n : ℤ` and `z : ℂ`. -/
theorem norm_besselI_int_le_exp_abs_re (n : ℤ) (z : ℂ) :
    ‖besselI (n : ℂ) z‖ ≤ Real.exp |z.re| := by
  rw [besselI_int_eq_integral, norm_mul, one_div, norm_inv, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hbound : ‖∫ θ in (0 : ℝ)..Real.pi, exp (z * cos θ) * cos (n * θ)‖ ≤
      Real.exp |z.re| * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_mul, norm_exp, ← ofReal_cos, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      show (n : ℂ) * (θ : ℂ) = ((n * θ : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      norm_real, Real.norm_eq_abs]
    have hre : z.re * Real.cos θ ≤ |z.re| := by
      calc z.re * Real.cos θ ≤ |z.re * Real.cos θ| := le_abs_self _
        _ = |z.re| * |Real.cos θ| := abs_mul _ _
        _ ≤ |z.re| * 1 := by gcongr; exact Real.abs_cos_le_one θ
        _ = |z.re| := mul_one _
    calc Real.exp (z.re * Real.cos θ) * |Real.cos (n * θ)|
        ≤ Real.exp |z.re| * 1 :=
          mul_le_mul (Real.exp_le_exp.mpr hre) (Real.abs_cos_le_one _)
            (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp |z.re| := mul_one _
  calc Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, exp (z * cos θ) * cos (n * θ)‖
      ≤ Real.pi⁻¹ * (Real.exp |z.re| * |Real.pi - 0|) := by gcongr
    _ = Real.exp |z.re| := by
        rw [sub_zero, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]

/-- Uniform exponential bound `‖I_0(z)‖ ≤ exp |z.re|` for every `z : ℂ`. -/
theorem norm_besselI_zero_le_exp_abs_re (z : ℂ) :
    ‖besselI 0 z‖ ≤ Real.exp |z.re| := by
  simpa using norm_besselI_int_le_exp_abs_re 0 z

/-- Schwarz reflection `conj (I_n(z)) = I_n(conj z)` for every `n : ℤ` and `z : ℂ`. -/
theorem besselI_int_conj (n : ℤ) (z : ℂ) :
    starRingEnd ℂ (besselI (n : ℂ) z) = besselI (n : ℂ) (starRingEnd ℂ z) := by
  wlog! hn : 0 ≤ n
  · specialize this (-n) z (by omega)
    simpa only [Int.cast_neg, besselI_neg_int] using this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [Int.cast_natCast]
  have hconj : HasSum (fun j : ℕ ↦
      starRingEnd ℂ ((z / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)))
      (starRingEnd ℂ (besselI (m : ℂ) z)) :=
    (hasSum_besselI_natCast m z).map (starRingEnd ℂ) conjCLE.continuous
  refine hconj.unique ((hasSum_besselI_natCast m (starRingEnd ℂ z)).congr_fun fun j ↦ ?_)
  simp [map_div₀, map_pow, map_mul, map_ofNat]

/-- Schwarz reflection `conj (I_0(z)) = I_0(conj z)` for every `z : ℂ`. -/
theorem besselI_zero_conj (z : ℂ) :
    starRingEnd ℂ (besselI 0 z) = besselI 0 (starRingEnd ℂ z) := by
  simpa using besselI_int_conj 0 z

end Complex

/-! ### Real Parseval / Schläfli integral representations and bounds -/

namespace Real

private lemma re_one_div_pi_mul_integral {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : Continuous f)
    (hfg : ∀ θ, (f θ).re = g θ) :
    ((1 / (Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..Real.pi, f θ).re =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  have hpi : (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re (hf.intervalIntegrable 0 Real.pi)]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by simpa [RCLike.re_to_complex] using hfg θ

/-- Real Parseval / Schläfli integral representation for integer order `n : ℤ` and `x : ℝ`:
`I_n(x) = (1 / π) ∫_0^π exp(x cos θ) cos(n θ) dθ`. -/
theorem besselI_int_eq_integral (n : ℤ) (x : ℝ) :
    besselI n x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, exp (x * cos θ) * cos (n * θ) := by
  have hc := congrArg Complex.re (Complex.besselI_int_eq_integral n (x : ℂ))
  rw [Complex.besselI_intCast_ofReal_re] at hc
  refine hc.trans (re_one_div_pi_mul_integral (by fun_prop) fun θ ↦ ?_)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    show (n : ℂ) * (θ : ℂ) = ((n * θ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real Parseval integral representation `I_0(x) = (1 / π) ∫_0^π exp(x cos θ) dθ`
for `x : ℝ`. -/
theorem besselI_zero_eq_integral (x : ℝ) :
    besselI 0 x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, exp (x * cos θ) := by
  simpa using besselI_int_eq_integral 0 x

/-- Real hyperbolic-cosine integral `I_0(x) = (1 / π) ∫_0^π cosh(x cos θ) dθ`
for `x : ℝ`. -/
theorem besselI_zero_eq_integral_cosh (x : ℝ) :
    besselI 0 x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, cosh (x * cos θ) := by
  have hc := congrArg Complex.re (Complex.besselI_zero_eq_integral_cosh (x : ℂ))
  rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) by simp, Complex.besselI_intCast_ofReal_re,
    Int.cast_zero] at hc
  refine hc.trans (re_one_div_pi_mul_integral (by fun_prop) fun θ ↦ ?_)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.ofReal_re]

/-- Sine-phase cosine integral `J_0(x) = (1 / π) ∫_0^π cos(x sin θ) dθ` for `x : ℝ`. -/
theorem besselJ_zero_eq_integral_cos_sin (x : ℝ) :
    besselJ 0 x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, cos (x * sin θ) := by
  simpa [one_div] using besselJ_int_eq_integral 0 x

/-- Cosine-phase cosine integral `J_0(x) = (1 / π) ∫_0^π cos(x cos θ) dθ` for `x : ℝ`. -/
theorem besselJ_zero_eq_integral_cos_cos (x : ℝ) :
    besselJ 0 x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, cos (x * cos θ) := by
  have hc := congrArg Complex.re (Complex.besselJ_zero_eq_integral_cos (x : ℂ))
  rw [show (Complex.besselJ 0 (x : ℂ)).re = besselJ 0 x by simpa using (besselJ_eq_re 0 x).symm]
    at hc
  refine hc.trans (re_one_div_pi_mul_integral (by fun_prop) fun θ ↦ ?_)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]

/-- Uniform exponential bound `|I_n(x)| ≤ exp |x|` for every `n : ℤ` and `x : ℝ`. -/
theorem abs_besselI_int_le_exp_abs (n : ℤ) (x : ℝ) :
    |besselI n x| ≤ exp |x| := by
  simpa [← ofReal_besselI_intCast] using Complex.norm_besselI_int_le_exp_abs_re n (x : ℂ)

/-- Uniform exponential bound `|I_0(x)| ≤ exp |x|` for every `x : ℝ`. -/
theorem abs_besselI_zero_le_exp_abs (x : ℝ) :
    |besselI 0 x| ≤ exp |x| := by
  simpa using abs_besselI_int_le_exp_abs 0 x

end Real

end

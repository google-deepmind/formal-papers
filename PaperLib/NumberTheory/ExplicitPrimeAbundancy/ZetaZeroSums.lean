module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannExplicitFormula
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Explicit Zero-Ordinate Sums and Chebyshev `ψ - θ` Bounds

This module provides the analytic summation-by-parts bounds over nontrivial zeros of the Riemann
zeta function together with elementary `exp`/`log` bounds and an explicit `ψ(x) - θ(x)` estimate
for `x ≥ 750000`:

- `ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt`:
  `Chebyshev.psi x - Chebyshev.theta x ≤ (22 / 10 : ℝ) * Real.sqrt x` for `750000 ≤ x`.
- `ExplicitPrimeAbundancy.zetaZeroPowSum_one_le`, `zetaZeroPowSum_four_le`,
  `zetaZeroPowSum_four_tail_le`, `zetaZeroPowSum_13_9019_le`: Abel summation bounds for
  `∑_{a < γ ≤ b} m_ρ / γ^p` (`p = 1, 4`).
- `ExplicitPrimeAbundancy.zetaZeroBandSum_add`, `zetaZeroSum_le_bandSum`,
  `zetaZeroBandSum_le_powSum`, `zetaZeroSum_one_one_le`: band decomposition of `zetaZeroSum`
  and the constant-term bound `B₁ = 1 / 2`.
-/

open Complex Real MeasureTheory Set Filter Topology

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Elementary `exp` / `log` bounds and `ψ - θ` estimate -/

/-- Zero-calculus monotonicity of `log x / x ^ α` once `1 / α ≤ log x₀`. -/
theorem log_div_rpow_le {α x₀ x : ℝ} (hα : 0 < α) (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) (hlog : 1 / α ≤ Real.log x₀) :
    Real.log x / x ^ α ≤ Real.log x₀ / x₀ ^ α := by
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hr_pos : 0 < x / x₀ := div_pos hx_pos hx₀
  set t : ℝ := (x / x₀) ^ α
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos α
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow ((one_le_div hx₀).mpr hx) hα.le
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlogt_eq : Real.log t = α * (Real.log x - Real.log x₀) := by
    rw [show t = (x / x₀) ^ α from rfl, Real.log_rpow hr_pos,
      Real.log_div hx_pos.ne' hx₀.ne']
  have hsub : Real.log x - Real.log x₀ ≤ (t - 1) / α := by
    rw [le_div_iff₀ hα]
    linarith [hlogt, hlogt_eq]
  have hdiv_le : (t - 1) / α ≤ (t - 1) * Real.log x₀ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hlog (by linarith)
  have hlogx : Real.log x ≤ t * Real.log x₀ := by linarith
  have ht_eq : t = x ^ α / x₀ ^ α := Real.div_rpow hx_pos.le hx₀.le α
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx_pos α)]
  calc Real.log x ≤ (x ^ α / x₀ ^ α) * Real.log x₀ := by rwa [← ht_eq]
    _ = Real.log x₀ / x₀ ^ α * x ^ α := by ring

/-- Lower bound on `Real.exp y` via the degree-6 Taylor polynomial of `Real.exp (y / m)`. -/
theorem exp_ge_pow_of_le {y a : ℝ} {m : ℕ} (hy : 0 ≤ y) (hm : 0 < m)
    (ha0 : 0 ≤ a)
    (ha : a ≤ 1 + (y / m) + (y / m) ^ 2 / 2 + (y / m) ^ 3 / 6 + (y / m) ^ 4 / 24 +
      (y / m) ^ 5 / 120 + (y / m) ^ 6 / 720) :
    a ^ m ≤ Real.exp y := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hy hm_pos.le) 7
  have hexp7 : ∑ i ∈ Finset.range 7, (y / m) ^ i / (i.factorial : ℝ) =
      1 + (y / m) + (y / m) ^ 2 / 2 + (y / m) ^ 3 / 6 + (y / m) ^ 4 / 24 +
        (y / m) ^ 5 / 120 + (y / m) ^ 6 / 720 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hstep : a ≤ Real.exp (y / m) := ha.trans (hexp7 ▸ hsum)
  have hpow : a ^ m ≤ Real.exp (y / m) ^ m := pow_le_pow_left₀ ha0 hstep m
  rw [← Real.exp_natCast_mul] at hpow
  have hmul : (m : ℝ) * (y / m) = y := mul_div_cancel₀ y hm_pos.ne'
  rwa [hmul] at hpow

/-- Upper bound on `Real.exp y` via `Real.exp_bound'` of degree 7 on `y / m`. -/
theorem exp_le_pow_of_le {y b : ℝ} {m : ℕ} (hy : 0 ≤ y) (hym : y ≤ m) (hm : 0 < m)
    (hb : 1 + (y / m) + (y / m) ^ 2 / 2 + (y / m) ^ 3 / 6 + (y / m) ^ 4 / 24 +
      (y / m) ^ 5 / 120 + (y / m) ^ 6 / 720 + (y / m) ^ 7 / 4410 ≤ b) :
    Real.exp y ≤ b ^ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv1 : y / m ≤ 1 := (div_le_one hm_pos).mpr hym
  have hbd := Real.exp_bound' (div_nonneg hy hm_pos.le) hdiv1 (n := 7) (by norm_num)
  have hexp7 : (∑ i ∈ Finset.range 7, (y / m) ^ i / (i.factorial : ℝ)) +
      (y / m) ^ 7 * ((7 : ℕ) + 1) / ((Nat.factorial 7 : ℝ) * 7) =
      1 + (y / m) + (y / m) ^ 2 / 2 + (y / m) ^ 3 / 6 + (y / m) ^ 4 / 24 +
        (y / m) ^ 5 / 120 + (y / m) ^ 6 / 720 + (y / m) ^ 7 / 4410 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  have hstep : Real.exp (y / m) ≤ b := (hexp7 ▸ hbd).trans hb
  have hpow : Real.exp (y / m) ^ m ≤ b ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hstep m
  rw [← Real.exp_natCast_mul] at hpow
  have hmul : (m : ℝ) * (y / m) = y := mul_div_cancel₀ y hm_pos.ne'
  rwa [hmul] at hpow

theorem log_two_pi_gt : (183787 / 100000 : ℝ) < Real.log (2 * π) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h1 : Real.exp (183787 / 100000 : ℝ) ≤ (1583231 / 1000000 : ℝ) ^ 4 :=
    exp_le_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1583231 / 1000000 : ℝ) ^ 4 < 6283184 / 1000000 := by norm_num
  linarith [Real.pi_gt_d6]

theorem log_two_pi_lt : Real.log (2 * π) < (183788 / 100000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have h1 : (15832337 / 10000000 : ℝ) ^ 4 ≤ Real.exp (183788 / 100000 : ℝ) :=
    exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (6283186 / 1000000 : ℝ) < (15832337 / 10000000 : ℝ) ^ 4 := by norm_num
  linarith [Real.pi_lt_d6]

theorem log_13_gt : (25649 / 10000 : ℝ) < Real.log 13 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (25649 / 10000 : ℝ) ≤ (189881 / 100000 : ℝ) ^ 4 :=
    exp_le_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (189881 / 100000 : ℝ) ^ 4 < 13 by norm_num]

theorem log_13_lt : Real.log 13 < (2565 / 1000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (47471 / 25000 : ℝ) ^ 4 ≤ Real.exp (2565 / 1000 : ℝ) :=
    exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (13 : ℝ) < (47471 / 25000 : ℝ) ^ 4 by norm_num]

theorem log_9019_gt : (9107 / 1000 : ℝ) < Real.log 9019 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (9107 / 1000 : ℝ) ≤ (44171 / 25000 : ℝ) ^ 16 :=
    exp_le_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (44171 / 25000 : ℝ) ^ 16 < 9019 by norm_num]

theorem log_9019_lt : Real.log 9019 < (91072 / 10000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (27607 / 15625 : ℝ) ^ 16 ≤ Real.exp (91072 / 10000 : ℝ) :=
    exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (9019 : ℝ) < (27607 / 15625 : ℝ) ^ 16 by norm_num]

theorem log_750000_gt : (1352 / 100 : ℝ) < Real.log 750000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (1352 / 100 : ℝ) ≤ (291 / 125 : ℝ) ^ 16 :=
    exp_le_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (291 / 125 : ℝ) ^ 16 < 750000 by norm_num]

theorem log_750000_lt : Real.log 750000 < (1353 / 100 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (23293 / 10000 : ℝ) ^ 16 ≤ Real.exp (1353 / 100 : ℝ) :=
    exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (750000 : ℝ) < (23293 / 10000 : ℝ) ^ 16 by norm_num]

theorem exp_13_gt : (400000 : ℝ) < Real.exp 13 := by
  have h1 : (9 / 4 : ℝ) ^ 16 ≤ Real.exp 13 :=
    exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (400000 : ℝ) < (9 / 4 : ℝ) ^ 16 by norm_num]

theorem exp_15_2_gt : (3600000 : ℝ) < Real.exp (152 / 10 : ℝ) := by
  have h1 : (517 / 200 : ℝ) ^ 16 ≤ Real.exp (152 / 10 : ℝ) :=
    exp_ge_pow_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [show (3600000 : ℝ) < (517 / 200 : ℝ) ^ 16 by norm_num]

/-- Explicit upper bound `ψ(x) - θ(x) ≤ 2.2 * √x` for all `x ≥ 750000`. -/
theorem psi_sub_theta_le_two_point_two_sqrt {x : ℝ} (hx : 750000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (22 / 10 : ℝ) * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hlog4 : Real.log 4 < 13863 / 10000 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hpsi_y : ∀ y : ℝ, 1 ≤ y →
      Chebyshev.psi y ≤ (13863 / 10000 : ℝ) * y + 2 * Real.sqrt y * Real.log y := by
    intro y hy
    have h1 := Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ y)
    have h2 := Chebyshev.psi_sub_theta_le hy
    have h3 : Real.log 4 * y ≤ (13863 / 10000 : ℝ) * y :=
      mul_le_mul_of_nonneg_right hlog4.le (by linarith)
    linarith
  have hpow_ge : ∀ (α : ℝ) (a : ℝ) (p q : ℕ), 0 < a → 0 < q → α = (p : ℝ) / q →
      a ^ q ≤ (750000 : ℝ) ^ p → a ≤ (750000 : ℝ) ^ α := by
    intro α a p q _ hq hα hle
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : a ^ q ≤ ((750000 : ℝ) ^ α) ^ q := by
      rw [← Real.rpow_natCast ((750000 : ℝ) ^ α),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 750000),
        hα, div_mul_cancel₀ _ hq_pos.ne', Real.rpow_natCast]
      exact hle
    exact le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg (by norm_num) α) h1
  have h750_14 : (29 : ℝ) ≤ (750000 : ℝ) ^ (1 / 4 : ℝ) :=
    hpow_ge (1 / 4) 29 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h750_16 : (9 : ℝ) ≤ (750000 : ℝ) ^ (1 / 6 : ℝ) :=
    hpow_ge (1 / 6) 9 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h750_13 : (90 : ℝ) ≤ (750000 : ℝ) ^ (1 / 3 : ℝ) :=
    hpow_ge (1 / 3) 90 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h750_310 : (50 : ℝ) ≤ (750000 : ℝ) ^ (3 / 10 : ℝ) :=
    hpow_ge (3 / 10) 50 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h750_25 : (200 : ℝ) ≤ (750000 : ℝ) ^ (2 / 5 : ℝ) :=
    hpow_ge (2 / 5) 200 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlr_14 : Real.log x / x ^ (1 / 4 : ℝ) ≤ (1353 / 100 : ℝ) / 29 := by
    calc Real.log x / x ^ (1 / 4 : ℝ)
        ≤ Real.log 750000 / (750000 : ℝ) ^ (1 / 4 : ℝ) :=
          log_div_rpow_le (by norm_num) (by norm_num) hx (by linarith [log_750000_gt])
      _ ≤ (1353 / 100 : ℝ) / 29 :=
          div_le_div₀ (by norm_num) log_750000_lt.le (by norm_num) h750_14
  have hlr_13 : Real.log x / x ^ (1 / 3 : ℝ) ≤ (1353 / 100 : ℝ) / 90 := by
    calc Real.log x / x ^ (1 / 3 : ℝ)
        ≤ Real.log 750000 / (750000 : ℝ) ^ (1 / 3 : ℝ) :=
          log_div_rpow_le (by norm_num) (by norm_num) hx (by linarith [log_750000_gt])
      _ ≤ (1353 / 100 : ℝ) / 90 :=
          div_le_div₀ (by norm_num) log_750000_lt.le (by norm_num) h750_13
  have hlr_25 : Real.log x / x ^ (2 / 5 : ℝ) ≤ (1353 / 100 : ℝ) / 200 := by
    calc Real.log x / x ^ (2 / 5 : ℝ)
        ≤ Real.log 750000 / (750000 : ℝ) ^ (2 / 5 : ℝ) :=
          log_div_rpow_le (by norm_num) (by norm_num) hx (by linarith [log_750000_gt])
      _ ≤ (1353 / 100 : ℝ) / 200 :=
          div_le_div₀ (by norm_num) log_750000_lt.le (by norm_num) h750_25
  have hterm2 : Chebyshev.psi (x ^ (2 : ℝ)⁻¹) ≤
      ((13863 / 10000 : ℝ) + (1353 / 100 : ℝ) / 29) * Real.sqrt x := by
    have h1 := hpsi_y (x ^ (2 : ℝ)⁻¹) (Real.one_le_rpow (by linarith) (by norm_num))
    have heq1 : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by
      rw [hsqrt]; norm_num
    have heq2 : Real.sqrt (x ^ (2 : ℝ)⁻¹) * Real.log (x ^ (2 : ℝ)⁻¹) =
        (1 / 2 : ℝ) * (Real.log x / x ^ (1 / 4 : ℝ)) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, Real.log_rpow hx_pos, hsqrt]
      have hmul : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx14 : x ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      rw [show ((2 : ℝ)⁻¹ * (1 / 2 : ℝ)) = 1 / 4 by norm_num]
      field_simp [hx14]
      rw [← hmul]; ring
    rw [mul_assoc 2, heq2, heq1] at h1
    rw [heq1]
    nlinarith [h1, hlr_14, hsqrt_pos]
  have hterm3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤
      ((13863 / 10000 : ℝ) / 9 + (2 / 3 : ℝ) * ((1353 / 100 : ℝ) / 90)) * Real.sqrt x := by
    have h1 := hpsi_y (x ^ (3 : ℝ)⁻¹) (Real.one_le_rpow (by linarith) (by norm_num))
    have hx16 : (9 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
      h750_16.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
    have hy3 : x ^ (3 : ℝ)⁻¹ ≤ (1 / 9 : ℝ) * Real.sqrt x := by
      rw [hsqrt]
      have hmul : x ^ (3 : ℝ)⁻¹ * x ^ (1 / 6 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx3_nn : 0 ≤ x ^ (3 : ℝ)⁻¹ := Real.rpow_nonneg hx_pos.le _
      nlinarith [hx16, hmul, hx3_nn]
    have heq2 : Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹) =
        (1 / 3 : ℝ) * (Real.log x / x ^ (1 / 3 : ℝ)) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, Real.log_rpow hx_pos, hsqrt]
      have hmul : x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx13 : x ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      rw [show ((3 : ℝ)⁻¹ * (1 / 2 : ℝ)) = 1 / 6 by norm_num]
      field_simp [hx13]
      rw [← hmul]; ring
    rw [mul_assoc 2, heq2] at h1
    nlinarith [h1, hy3, hlr_13, hsqrt_pos]
  have hterm5 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤
      ((13863 / 10000 : ℝ) / 50 + (2 / 5 : ℝ) * ((1353 / 100 : ℝ) / 200)) * Real.sqrt x := by
    have h1 := hpsi_y (x ^ (5 : ℝ)⁻¹) (Real.one_le_rpow (by linarith) (by norm_num))
    have hx310 : (50 : ℝ) ≤ x ^ (3 / 10 : ℝ) :=
      h750_310.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
    have hy5 : x ^ (5 : ℝ)⁻¹ ≤ (1 / 50 : ℝ) * Real.sqrt x := by
      rw [hsqrt]
      have hmul : x ^ (5 : ℝ)⁻¹ * x ^ (3 / 10 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx5_nn : 0 ≤ x ^ (5 : ℝ)⁻¹ := Real.rpow_nonneg hx_pos.le _
      nlinarith [hx310, hmul, hx5_nn]
    have heq2 : Real.sqrt (x ^ (5 : ℝ)⁻¹) * Real.log (x ^ (5 : ℝ)⁻¹) =
        (1 / 5 : ℝ) * (Real.log x / x ^ (2 / 5 : ℝ)) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, Real.log_rpow hx_pos, hsqrt]
      have hmul : x ^ (1 / 10 : ℝ) * x ^ (2 / 5 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx25 : x ^ (2 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      rw [show ((5 : ℝ)⁻¹ * (1 / 2 : ℝ)) = 1 / 10 by norm_num]
      field_simp [hx25]
      rw [← hmul]; ring
    rw [mul_assoc 2, heq2] at h1
    nlinarith [h1, hy5, hlr_25, hsqrt_pos]
  have hsum := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  nlinarith [hsum, hterm2, hterm3, hterm5, hsqrt_pos]

/-! ### 2. Abel summation bounds for reciprocal powers of zero ordinates -/

private theorem analyticOrderNatAt_xi_eq_zero {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ ≠ 0) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
  have hanal : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion ρ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableOn.analyticOnNhd
      isOpen_univ ρ (Set.mem_univ ρ)
  rw [analyticOrderNatAt, hanal.analyticOrderAt_eq_zero.mpr hρ, ENat.toNat_zero]

/-- Sum of `m_ρ / (Im ρ)^p` over zeros `ρ` of `zetaEntireCompletion` with `a < Im ρ ≤ b`. -/
noncomputable def zetaZeroPowSum (p : ℕ) (a b : ℝ) : ℝ :=
  ∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / ρ.im ^ p else 0

@[simp]
theorem zetaZeroPowSum_self (p : ℕ) (a : ℝ) : zetaZeroPowSum p a a = 0 := by
  unfold zetaZeroPowSum
  have h : (fun ρ : ℂ ↦ if a < ρ.im ∧ ρ.im ≤ a then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / ρ.im ^ p else 0) =
      fun _ ↦ 0 := by
    ext ρ; simp [not_le]
  rw [h, finsum_zero]

/-- Band-restricted upper-half-plane zero sum for the Hann-smoothed explicit formula. -/
noncomputable def zetaZeroBandSum (L x a b : ℝ) : ℝ :=
  ∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
      x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
  else 0

@[simp]
theorem zetaZeroBandSum_self (L x a : ℝ) : zetaZeroBandSum L x a a = 0 := by
  unfold zetaZeroBandSum
  have h : (fun ρ : ℂ ↦ if a < ρ.im ∧ ρ.im ≤ a then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        x ^ ρ.re * ‖hannLaplace L ρ / ρ‖ else 0) = fun _ ↦ 0 := by
    ext ρ; simp [not_le]
  rw [h, finsum_zero]

private theorem support_zero_term_subset {a b : ℝ} (ha : 0 ≤ a) {g : ℂ → ℝ} :
    (Function.support fun ρ : ℂ ↦ if a < ρ.im ∧ ρ.im ≤ b then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * g ρ else 0) ⊆
      ((finite_zeros_zetaEntireCompletion_strip b).toFinset : Set ℂ) := by
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  split_ifs at hρ with hcond
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · by_contra hne
      rw [analyticOrderNatAt_xi_eq_zero hne, Nat.cast_zero, zero_mul] at hρ
      exact hρ rfl
    · rw [abs_of_pos (lt_of_le_of_lt ha hcond.1)]
      exact hcond.2
  · exact (hρ rfl).elim

private theorem zetaZeroCount_sub_eq_sum {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (htb : t ≤ b) :
    (zetaZeroCount t : ℝ) - (zetaZeroCount a : ℝ) =
      ∑ ρ ∈ (finite_zeros_zetaEntireCompletion_strip b).toFinset,
        if a < ρ.im ∧ ρ.im ≤ t then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
        else 0 := by
  set S : Finset ℂ := (finite_zeros_zetaEntireCompletion_strip b).toFinset
  have hsub : ∀ u : ℝ, u ≤ b →
      (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ u then
        analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ else 0) ⊆
          (S : Set ℂ) := by
    intro u hub ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · by_contra hne; exact hρ (analyticOrderNatAt_xi_eq_zero hne)
      · rw [abs_of_pos hcond.1]; exact hcond.2.trans hub
    · exact (hρ rfl).elim
  rw [zetaZeroCount_eq t, zetaZeroCount_eq a,
    finsum_eq_sum_of_support_subset _ (hsub t htb),
    finsum_eq_sum_of_support_subset _ (hsub a (hat.trans htb))]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases h1 : a < ρ.im ∧ ρ.im ≤ t
  · have ht1 : 0 < ρ.im ∧ ρ.im ≤ t := ⟨lt_of_le_of_lt ha h1.1, h1.2⟩
    simp [h1, ht1]
  · by_cases h2 : 0 < ρ.im ∧ ρ.im ≤ a
    · have ht2 : 0 < ρ.im ∧ ρ.im ≤ t := ⟨h2.1, h2.2.trans hat⟩
      simp [h2, ht2]
    · have ht3 : ¬(0 < ρ.im ∧ ρ.im ≤ t) := fun h ↦ by
        rcases le_or_gt ρ.im a with hle | hgt
        · exact h2 ⟨h.1, hle⟩
        · exact h1 ⟨hgt, h.2⟩
      simp [h1, h2, ht3]

private theorem abel_zero_sum_le {a b : ℝ} {f f' : ℝ → ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf_b : 0 ≤ f b)
    (hf'_nonpos : ∀ t ∈ Icc a b, f' t ≤ 0) :
    (∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) * f ρ.im else 0) ≤
      (∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * f t) +
        2 * (4 * Real.log a + 21) * f a + ∫ t in a..b, (4 / t) * f t := by
  set S : Finset ℂ := (finite_zeros_zetaEntireCompletion_strip b).toFinset
  set m : ℂ → ℝ := fun ρ ↦
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦
    (hf t ht).continuousAt.continuousWithinAt
  have hsum_eq :
      (∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f ρ.im else 0) =
        ∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f ρ.im else 0 :=
    finsum_eq_sum_of_support_subset _ (support_zero_term_subset (by linarith))
  have hstep_int : ∀ γ : ℝ, a < γ → γ ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ if γ ≤ t then -f' t else 0) volume a b ∧
        f γ = f b + ∫ t in a..b, if γ ≤ t then -f' t else 0 := by
    intro γ hγ1 hγ2
    have hi_left :
        IntervalIntegrable (fun t : ℝ ↦ if γ ≤ t then -f' t else 0) volume a γ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (uIoc a γ), _
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hγ1.le]
      have hne : ∀ᵐ t ∂volume, t ≠ γ := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      have hlt : t < γ := lt_of_le_of_ne hmem.2 ht
      simp [not_le.mpr hlt]
    have hi_right :
        IntervalIntegrable (fun t : ℝ ↦ if γ ≤ t then -f' t else 0) volume γ b := by
      have hcont_r : ContinuousOn (fun t : ℝ ↦ -f' t) (Icc γ b) :=
        hf'_cont.neg.mono (Icc_subset_Icc hγ1.le le_rfl)
      refine (hcont_r.intervalIntegrable_of_Icc hγ2).congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (uIoc γ b), _
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hγ2]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [ht.1.le]
    refine ⟨hi_left.trans hi_right, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
    have hzero : ∫ t in a..γ, (if γ ≤ t then -f' t else 0) = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := γ)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ γ := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le hγ1.le] at hmem
      have hlt : t < γ := lt_of_le_of_ne hmem.2 ht
      simp [not_le.mpr hlt]
    have hright : ∫ t in γ..b, (if γ ≤ t then -f' t else 0) = ∫ t in γ..b, -f' t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hγ2] at ht
      simp [ht.1.le]
    have hftc : ∫ t in γ..b, -f' t = f γ - f b := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hf t (by rw [uIcc_of_le hγ2] at ht; exact ⟨hγ1.le.trans ht.1, ht.2⟩))
          ((hf'_cont.mono (Icc_subset_Icc hγ1.le le_rfl)).intervalIntegrable_of_Icc hγ2)]
      ring
    rw [hzero, zero_add, hright, hftc]
    ring
  have hint_term : ∀ ρ ∈ S,
      IntervalIntegrable
        (fun t : ℝ ↦ if a < ρ.im ∧ ρ.im ≤ b then
          m ρ * (if ρ.im ≤ t then -f' t else 0) else 0) volume a b := by
    intro ρ _
    by_cases hcond : a < ρ.im ∧ ρ.im ≤ b
    · simp only [hcond]
      exact (hstep_int ρ.im hcond.1 hcond.2).1.const_mul (m ρ)
    · simp only [hcond]
      exact intervalIntegrable_const
  have hstep_sum :
      (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f ρ.im else 0) =
        ((zetaZeroCount b : ℝ) - (zetaZeroCount a : ℝ)) * f b +
          ∫ t in a..b, ((zetaZeroCount t : ℝ) - (zetaZeroCount a : ℝ)) * (-f' t) := by
    have h1 : (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f ρ.im else 0) =
        (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f b else 0) +
          ∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then
            ∫ t in a..b, m ρ * (if ρ.im ≤ t then -f' t else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      split_ifs with hcond
      · rw [intervalIntegral.integral_const_mul, ← mul_add,
          (hstep_int ρ.im hcond.1 hcond.2).2]
      · simp
    rw [h1]
    have hfirst : (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then m ρ * f b else 0) =
        ((zetaZeroCount b : ℝ) - (zetaZeroCount a : ℝ)) * f b := by
      rw [zetaZeroCount_sub_eq_sum (by linarith) hab le_rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      split_ifs <;> simp [m]
    have hsecond : (∑ ρ ∈ S, if a < ρ.im ∧ ρ.im ≤ b then
          ∫ t in a..b, m ρ * (if ρ.im ≤ t then -f' t else 0) else 0) =
        ∫ t in a..b, ((zetaZeroCount t : ℝ) - (zetaZeroCount a : ℝ)) * (-f' t) := by
      have hite : ∀ ρ ∈ S,
          (if a < ρ.im ∧ ρ.im ≤ b then
            ∫ t in a..b, m ρ * (if ρ.im ≤ t then -f' t else 0) else 0) =
          ∫ t in a..b, if a < ρ.im ∧ ρ.im ≤ b then
            m ρ * (if ρ.im ≤ t then -f' t else 0) else 0 := by
        intro ρ _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hite, ← intervalIntegral.integral_finsetSum hint_term]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      rw [zetaZeroCount_sub_eq_sum (by linarith) ht.1 ht.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      by_cases hlt : a < ρ.im ∧ ρ.im ≤ t
      · have hlb : a < ρ.im ∧ ρ.im ≤ b := ⟨hlt.1, hlt.2.trans ht.2⟩
        simp [hlt, hlb, m]
      · by_cases hlb : a < ρ.im ∧ ρ.im ≤ b
        · have hnot : ¬(ρ.im ≤ t) := fun hle ↦ hlt ⟨hlb.1, hle⟩
          simp [hlb, hnot]
        · simp [hlt, hlb]
    rw [hfirst, hsecond]
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ((zetaZeroCount t : ℝ) - (zetaZeroCount a : ℝ)) * (-f' t))
        volume a b := by
    refine (IntervalIntegrable.sum S hint_term).congr fun t ht ↦ ?_
    rw [uIoc_of_le hab] at ht
    rw [Finset.sum_apply, zetaZeroCount_sub_eq_sum (by linarith) ht.1.le ht.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    by_cases hlt : a < ρ.im ∧ ρ.im ≤ t
    · have hlb : a < ρ.im ∧ ρ.im ≤ b := ⟨hlt.1, hlt.2.trans ht.2⟩
      simp [hlt, hlb, m]
    · by_cases hlb : a < ρ.im ∧ ρ.im ≤ b
      · have hnot : ¬(ρ.im ≤ t) := fun hle ↦ hlt ⟨hlb.1, hle⟩
        simp [hlb, hnot]
      · simp [hlt, hlb]
  set M : ℝ → ℝ := fun t ↦ (t / (2 * π)) * Real.log (t / (2 * π)) - t / (2 * π) + 7 / 8
  set G : ℝ → ℝ := fun t ↦ (M t - M a) + (4 * Real.log t + 21) + (4 * Real.log a + 21)
  have hM_deriv : ∀ t ∈ Icc a b, HasDerivAt M (Real.log (t / (2 * π)) / (2 * π)) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / (2 * π)) (1 / (2 * π)) t :=
      (hasDerivAt_id t).div_const (2 * π)
    have hlog :
        HasDerivAt (fun s : ℝ ↦ Real.log (s / (2 * π))) ((1 / (2 * π)) / (t / (2 * π))) t :=
      hdiv.log (div_pos ht_pos (by positivity)).ne'
    have hprod := hdiv.mul hlog
    have hsub := (hprod.sub hdiv).add_const (7 / 8 : ℝ)
    convert hsub using 1
    field_simp [ht_pos.ne', h2pi_ne]
    ring
  have hG_deriv : ∀ t ∈ Icc a b,
      HasDerivAt G (Real.log (t / (2 * π)) / (2 * π) + 4 / t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ M s - M a) (Real.log (t / (2 * π)) / (2 * π)) t :=
      (hM_deriv t ht).sub_const (M a)
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * Real.log s + 21) (4 / t) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ 4 * Real.log s) (4 * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').const_mul 4
      convert hl.add_const (21 : ℝ) using 1
      ring
    exact (h1.add h2).add_const (4 * Real.log a + 21)
  have hN_le_G : ∀ t ∈ Icc a b, (zetaZeroCount t : ℝ) - (zetaZeroCount a : ℝ) ≤ G t := by
    intro t ht
    have hEt := (abs_le.mp (abs_zetaZeroCount_sub_main_le (T := t) (by linarith [ht.1]))).2
    have hEa := (abs_le.mp (abs_zetaZeroCount_sub_main_le (T := a) ha)).1
    simp only [G, M] at *
    linarith
  have hG_cont : ContinuousOn G (Icc a b) := fun t ht ↦
    (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG'_cont :
      ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * π)) / (2 * π) + 4 / t) (Icc a b) := by
    refine ContinuousOn.add ?_ ?_
    · refine (ContinuousOn.log ?_ fun t ht ↦
        (div_pos (by linarith [ht.1]) (by positivity)).ne').div_const _
      exact continuousOn_id.div_const _
    · exact continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [ht.1]
  have hint_G_f' : IntervalIntegrable (fun t : ℝ ↦ G t * (-f' t)) volume a b :=
    (hG_cont.mul hf'_cont.neg).intervalIntegrable_of_Icc hab
  have hint_mono :
      ∫ t in a..b, ((zetaZeroCount t : ℝ) - (zetaZeroCount a : ℝ)) * (-f' t) ≤
        ∫ t in a..b, G t * (-f' t) := by
    refine intervalIntegral.integral_mono_on hab hint_lhs hint_G_f' fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_right (hN_le_G t ht) (by linarith [hf'_nonpos t ht])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := G) (u' := fun t : ℝ ↦ Real.log (t / (2 * π)) / (2 * π) + 4 / t)
    (v := f) (v' := f')
    (by rwa [uIcc_of_le hab])
    (by rwa [uIcc_of_le hab])
    (fun t ht ↦
      hG_deriv t (by rw [min_eq_left hab, max_eq_right hab] at ht; exact Ioo_subset_Icc_self ht))
    (fun t ht ↦
      hf t (by rw [min_eq_left hab, max_eq_right hab] at ht; exact Ioo_subset_Icc_self ht))
    (hG'_cont.intervalIntegrable_of_Icc hab)
    (hf'_cont.intervalIntegrable_of_Icc hab)
  have hGa : G a = 2 * (4 * Real.log a + 21) := by simp only [G]; ring
  have hint_G'_split :
      ∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π) + 4 / t) * f t =
        (∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * f t) +
          ∫ t in a..b, (4 / t) * f t := by
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ (Real.log (t / (2 * π)) / (2 * π)) * f t) volume a b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      refine ContinuousOn.mul ?_ hf_cont
      exact (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (by dsimp; linarith [ht.1]) (by positivity)).ne').div_const _
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (4 / t) * f t) volume a b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      exact (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1]).mul
        hf_cont
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hneg : ∫ t in a..b, G t * (-f' t) = -(∫ t in a..b, G t * f' t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hbd_b : ((zetaZeroCount b : ℝ) - (zetaZeroCount a : ℝ)) * f b ≤ G b * f b :=
    mul_le_mul_of_nonneg_right (hN_le_G b ⟨hab, le_rfl⟩) hf_b
  rw [hsum_eq, hstep_sum]
  linarith [hbd_b, hint_mono, hibp, hGa, hint_G'_split, hneg]

/-- Abel-summation upper bound on `∑_{a < γ ≤ b} m_ρ / γ` for `10 ≤ a ≤ b`. -/
theorem zetaZeroPowSum_one_le {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    zetaZeroPowSum 1 a b ≤
      ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) +
        2 * (4 * Real.log a + 21) / a + 4 * (1 / a - 1 / b) := by
  have hb_pos : 0 < b := by linarith
  have habel := abel_zero_sum_le ha hab (f := fun t ↦ 1 / t) (f' := fun t ↦ -1 / t ^ 2)
    (fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      simpa [one_div, neg_div] using hasDerivAt_inv ht0)
    (continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1]))
    (by positivity)
    (fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg t))
  have hlhs : zetaZeroPowSum 1 a b =
      ∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          (1 / ρ.im) else 0 := by
    unfold zetaZeroPowSum
    congr 1; ext ρ; split_ifs <;> simp [div_eq_mul_inv]
  have hint1 : ∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * (1 / t) =
      ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ (Real.log (s / (2 * π))) ^ 2 / (4 * π))
          ((Real.log (t / (2 * π)) / (2 * π)) * (1 / t)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / (2 * π)) (1 / (2 * π)) t :=
        (hasDerivAt_id t).div_const (2 * π)
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (s / (2 * π)))
          ((1 / (2 * π)) / (t / (2 * π))) t :=
        hdiv.log (div_pos ht_pos (by positivity)).ne'
      have hsq : HasDerivAt (fun s : ℝ ↦ (Real.log (s / (2 * π))) ^ 2)
          (2 * Real.log (t / (2 * π)) ^ 1 * ((1 / (2 * π)) / (t / (2 * π)))) t := hl.pow 2
      convert hsq.div_const (4 * π) using 1
      have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
      field_simp [ht_pos.ne', hpi]
      ring
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (Real.log (t / (2 * π)) / (2 * π)) * (1 / t)) (Icc a b) := by
      refine ContinuousOn.mul ?_
        (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1])
      exact (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (by dsimp; linarith [ht.1]) (by positivity)).ne').div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    ring
  have hint2 : ∫ t in a..b, (4 / t) * (1 / t) = 4 * (1 / a - 1 / b) := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -4 / s) ((4 / t) * (1 / t)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ (-4 : ℝ) * s⁻¹) ((-4 : ℝ) * -(t ^ 2)⁻¹) t :=
        (hasDerivAt_inv ht0).const_mul (-4)
      convert h1 using 1
      · ext s; ring
      · field_simp [ht0]
    have hcont : ContinuousOn (fun t : ℝ ↦ (4 / t) * (1 / t)) (Icc a b) :=
      (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1]).mul
        (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    ring
  rw [hlhs]
  rw [hint1, hint2] at habel
  have hrhs : ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) +
      2 * (4 * Real.log a + 21) * (1 / a) + 4 * (1 / a - 1 / b) =
      ((Real.log (b / (2 * π))) ^ 2 - (Real.log (a / (2 * π))) ^ 2) / (4 * π) +
        2 * (4 * Real.log a + 21) / a + 4 * (1 / a - 1 / b) := by ring
  exact hrhs ▸ habel

/-- Abel-summation upper bound on `∑_{a < γ ≤ b} m_ρ / γ^4` for `10 ≤ a ≤ b`. -/
theorem zetaZeroPowSum_four_le {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    zetaZeroPowSum 4 a b ≤
      ((3 * Real.log (a / (2 * π)) + 1) / a ^ 3 - (3 * Real.log (b / (2 * π)) + 1) / b ^ 3) /
          (18 * π) +
        2 * (4 * Real.log a + 21) / a ^ 4 + (1 / a ^ 4 - 1 / b ^ 4) := by
  have hb_pos : 0 < b := by linarith
  have habel := abel_zero_sum_le ha hab (f := fun t ↦ 1 / t ^ 4) (f' := fun t ↦ -4 / t ^ 5)
    (fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 4)⁻¹) (-(4 * t ^ 3) / (t ^ 4) ^ 2) t :=
        (hasDerivAt_pow 4 t).inv (pow_ne_zero 4 ht0)
      convert h1 using 1
      · ext s; simp [one_div]
      · field_simp [ht0])
    (continuousOn_const.div (continuousOn_id.pow 5) fun t ht ↦ pow_ne_zero 5 (by linarith [ht.1]))
    (by positivity)
    (fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ht_pos.le 5))
  have hlhs : zetaZeroPowSum 4 a b =
      ∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          (1 / ρ.im ^ 4) else 0 := by
    unfold zetaZeroPowSum
    congr 1; ext ρ; split_ifs <;> simp [div_eq_mul_inv]
  have hint1 : ∫ t in a..b, (Real.log (t / (2 * π)) / (2 * π)) * (1 / t ^ 4) =
      ((3 * Real.log (a / (2 * π)) + 1) / a ^ 3 -
        (3 * Real.log (b / (2 * π)) + 1) / b ^ 3) / (18 * π) := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -(3 * Real.log (s / (2 * π)) + 1) / (18 * π * s ^ 3))
          ((Real.log (t / (2 * π)) / (2 * π)) * (1 / t ^ 4)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / (2 * π)) (1 / (2 * π)) t :=
        (hasDerivAt_id t).div_const (2 * π)
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (s / (2 * π)))
          ((1 / (2 * π)) / (t / (2 * π))) t :=
        hdiv.log (div_pos ht_pos (by positivity)).ne'
      have hnum : HasDerivAt (fun s : ℝ ↦ -(3 * Real.log (s / (2 * π)) + 1))
          (-(3 * ((1 / (2 * π)) / (t / (2 * π))))) t :=
        ((hl.const_mul 3).add_const 1).neg
      have hden : HasDerivAt (fun s : ℝ ↦ 18 * π * s ^ 3) (18 * π * (3 * t ^ 2)) t :=
        (hasDerivAt_pow 3 t).const_mul (18 * π)
      have hq := hnum.div hden (mul_ne_zero (by positivity) (pow_ne_zero 3 ht_pos.ne'))
      convert hq using 1
      have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
      field_simp [ht_pos.ne', hpi]
      ring
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (Real.log (t / (2 * π)) / (2 * π)) * (1 / t ^ 4)) (Icc a b) := by
      refine ContinuousOn.mul ?_ (continuousOn_const.div (continuousOn_id.pow 4)
        fun t ht ↦ pow_ne_zero 4 (by linarith [ht.1]))
      exact (ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
        (div_pos (by dsimp; linarith [ht.1]) (by positivity)).ne').div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    field_simp [hpi, ha0, hb0]
    ring
  have hint2 : ∫ t in a..b, (4 / t) * (1 / t ^ 4) = 1 / a ^ 4 - 1 / b ^ 4 := by
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -(1 / s ^ 4)) ((4 / t) * (1 / t ^ 4)) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ -((s ^ 4)⁻¹)) (-(-(4 * t ^ 3) / (t ^ 4) ^ 2)) t :=
        ((hasDerivAt_pow 4 t).inv (pow_ne_zero 4 ht0)).neg
      convert h1 using 1
      · ext s; simp [one_div]
      · field_simp [ht0]
    have hcont : ContinuousOn (fun t : ℝ ↦ (4 / t) * (1 / t ^ 4)) (Icc a b) :=
      (continuousOn_const.div continuousOn_id fun t ht ↦ by dsimp; linarith [ht.1]).mul
        (continuousOn_const.div (continuousOn_id.pow 4) fun t ht ↦
          pow_ne_zero 4 (by linarith [ht.1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
    ring
  rw [hlhs]
  rw [hint1, hint2] at habel
  have hrhs : ((3 * Real.log (a / (2 * π)) + 1) / a ^ 3 -
      (3 * Real.log (b / (2 * π)) + 1) / b ^ 3) / (18 * π) +
      2 * (4 * Real.log a + 21) * (1 / a ^ 4) + (1 / a ^ 4 - 1 / b ^ 4) =
      ((3 * Real.log (a / (2 * π)) + 1) / a ^ 3 - (3 * Real.log (b / (2 * π)) + 1) / b ^ 3) /
        (18 * π) + 2 * (4 * Real.log a + 21) / a ^ 4 + (1 / a ^ 4 - 1 / b ^ 4) := by ring
  exact hrhs ▸ habel

/-- Uniform tail bound on `∑_{a < γ ≤ b} m_ρ / γ^4` independent of `b`. -/
theorem zetaZeroPowSum_four_tail_le {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    zetaZeroPowSum 4 a b ≤
      (3 * Real.log (a / (2 * π)) + 1) / (18 * π * a ^ 3) + (8 * Real.log a + 43) / a ^ 4 := by
  have hb_pos : 0 < b := by linarith
  have h1 := zetaZeroPowSum_four_le ha hab
  have hb_gt : 1 ≤ b / (2 * π) := by
    rw [one_le_div (by positivity)]
    linarith [Real.pi_lt_d2]
  have hlogb_nn : 0 ≤ Real.log (b / (2 * π)) := Real.log_nonneg hb_gt
  have hdrop1 : 0 ≤ (3 * Real.log (b / (2 * π)) + 1) / b ^ 3 / (18 * π) := by positivity
  have hdrop2 : 0 ≤ 1 / b ^ 4 := by positivity
  have hsub_eq :
      ((3 * Real.log (a / (2 * π)) + 1) / a ^ 3 - (3 * Real.log (b / (2 * π)) + 1) / b ^ 3) /
          (18 * π) =
        (3 * Real.log (a / (2 * π)) + 1) / (18 * π * a ^ 3) -
          (3 * Real.log (b / (2 * π)) + 1) / b ^ 3 / (18 * π) := by
    rw [sub_div, div_div]; ring
  have hcomb : 2 * (4 * Real.log a + 21) / a ^ 4 + 1 / a ^ 4 = (8 * Real.log a + 43) / a ^ 4 := by
    ring
  linarith [h1, hdrop1, hdrop2, hsub_eq, hcomb]

/-- Explicit bound on `∑_{13 < γ ≤ 9019} m_ρ / γ`. -/
theorem zetaZeroPowSum_13_9019_le : zetaZeroPowSum 1 13 9019 ≤ 93 / 10 := by
  have h1 := zetaZeroPowSum_one_le (a := 13) (b := 9019) (by norm_num) (by norm_num)
  have hlog9019_sub : Real.log (9019 / (2 * π)) < 726933 / 100000 := by
    rw [Real.log_div (by norm_num) (by positivity)]
    linarith [log_9019_lt, log_two_pi_gt]
  have hlog13_sub : (727 / 1000 : ℝ) < Real.log (13 / (2 * π)) := by
    rw [Real.log_div (by norm_num) (by positivity)]
    linarith [log_13_gt, log_two_pi_lt]
  have hnum : (Real.log (9019 / (2 * π))) ^ 2 - (Real.log (13 / (2 * π))) ^ 2 ≤ 5232 / 100 := by
    have hlog9019_nn : 0 ≤ Real.log (9019 / (2 * π)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_d2]))
    nlinarith [hlog9019_sub, hlog13_sub, hlog9019_nn]
  have h4pi : (12566 / 1000 : ℝ) ≤ 4 * π := by linarith [Real.pi_gt_d6]
  have ht1 : ((Real.log (9019 / (2 * π))) ^ 2 - (Real.log (13 / (2 * π))) ^ 2) / (4 * π) ≤
      (5232 / 100 : ℝ) / (12566 / 1000) :=
    div_le_div₀ (by norm_num) hnum (by norm_num) h4pi
  have ht2 : 2 * (4 * Real.log 13 + 21) / 13 ≤ 2 * (4 * (2565 / 1000 : ℝ) + 21) / 13 := by
    linarith [log_13_lt]
  have ht3 : (4 : ℝ) * (1 / 13 - 1 / 9019) ≤ 4 / 13 := by norm_num
  linarith [h1, ht1, ht2, ht3]

/-! ### 3. Band decomposition of `zetaZeroSum` and the `B₁` bound -/

theorem zetaZeroBandSum_add {L x a c b : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) :
    zetaZeroBandSum L x a b = zetaZeroBandSum L x a c + zetaZeroBandSum L x c b := by
  set S : Finset ℂ := (finite_zeros_zetaEntireCompletion_strip b).toFinset
  have hsub1 : (Function.support fun ρ : ℂ ↦ if a < ρ.im ∧ ρ.im ≤ c then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0) ⊆ (S : Set ℂ) := by
    refine (support_zero_term_subset ha).trans ?_
    intro ρ hρ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hρ ⊢
    exact ⟨hρ.1, hρ.2.trans hcb⟩
  have hsub2 : (Function.support fun ρ : ℂ ↦ if c < ρ.im ∧ ρ.im ≤ b then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0) ⊆ (S : Set ℂ) :=
    support_zero_term_subset (ha.trans hac)
  have hsub3 : (Function.support fun ρ : ℂ ↦ if a < ρ.im ∧ ρ.im ≤ b then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0) ⊆ (S : Set ℂ) :=
    support_zero_term_subset ha
  have hrewrite : ∀ u v : ℝ, zetaZeroBandSum L x u v =
      ∑ᶠ ρ : ℂ, if u < ρ.im ∧ ρ.im ≤ v then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0 := by
    intro u v; unfold zetaZeroBandSum; congr 1; ext ρ; split_ifs <;> ring
  rw [hrewrite a b, hrewrite a c, hrewrite c b,
    finsum_eq_sum_of_support_subset _ hsub3,
    finsum_eq_sum_of_support_subset _ hsub1,
    finsum_eq_sum_of_support_subset _ hsub2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases h1 : a < ρ.im ∧ ρ.im ≤ c
  · have h3 : a < ρ.im ∧ ρ.im ≤ b := ⟨h1.1, h1.2.trans hcb⟩
    simp [h1, h3]
  · by_cases h2 : c < ρ.im ∧ ρ.im ≤ b
    · have h3 : a < ρ.im ∧ ρ.im ≤ b := ⟨lt_of_le_of_lt hac h2.1, h2.2⟩
      simp [h2, h3]
    · have h3 : ¬(a < ρ.im ∧ ρ.im ≤ b) := fun h ↦ by
        rcases le_or_gt ρ.im c with hle | hgt
        · exact h1 ⟨h.1, hle⟩
        · exact h2 ⟨hgt, h.2⟩
      simp [h1, h2, h3]

theorem zetaZeroSum_le_bandSum {L x T T' : ℝ} (hx : 0 < x) (hT : T ≤ T') (_h13 : 13 ≤ T') :
    zetaZeroSum L x T ≤ zetaZeroBandSum L x 13 T' := by
  set S : Finset ℂ := (finite_zeros_zetaEntireCompletion_strip T').toFinset
  have hsub1 : (Function.support fun ρ : ℂ ↦ if 0 < ρ.im ∧ ρ.im ≤ T then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0) ⊆ (S : Set ℂ) := by
    refine (support_zero_term_subset le_rfl).trans ?_
    intro ρ hρ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hρ ⊢
    exact ⟨hρ.1, hρ.2.trans hT⟩
  have hsub2 : (Function.support fun ρ : ℂ ↦ if 13 < ρ.im ∧ ρ.im ≤ T' then
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
        (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0) ⊆ (S : Set ℂ) :=
    support_zero_term_subset (by norm_num)
  have hrew1 : zetaZeroSum L x T =
      ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0 := by
    rw [zetaZeroSum_eq]; congr 1; ext ρ; split_ifs <;> ring
  have hrew2 : zetaZeroBandSum L x 13 T' =
      ∑ᶠ ρ : ℂ, if 13 < ρ.im ∧ ρ.im ≤ T' then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0 := by
    unfold zetaZeroBandSum; congr 1; ext ρ; split_ifs <;> ring
  rw [hrew1, hrew2, finsum_eq_sum_of_support_subset _ hsub1,
    finsum_eq_sum_of_support_subset _ hsub2]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨hre0, _, hζ0⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ.1
  by_cases h1 : 0 < ρ.im ∧ ρ.im ≤ T
  · have him13 : 13 < ρ.im := by
      by_contra hle
      push Not at hle
      have habs : |ρ.im| ≤ 9019 := by rw [abs_of_pos h1.1]; linarith
      have hrh := (riemannHypothesis_9019 hζ0 hre0 habs).2
      rw [abs_of_pos h1.1] at hrh
      linarith
    have h2 : 13 < ρ.im ∧ ρ.im ≤ T' := ⟨him13, h1.2.trans hT⟩
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hx.le _) (norm_nonneg _))
    · exact le_rfl

theorem zetaZeroBandSum_le_powSum {L x a b C : ℝ} {p : ℕ} (ha : 0 ≤ a)
    (hpt : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 →
      a < ρ.im → ρ.im ≤ b →
      x ^ ρ.re * ‖hannLaplace L ρ / ρ‖ ≤ C / ρ.im ^ p) :
    zetaZeroBandSum L x a b ≤ C * zetaZeroPowSum p a b := by
  set S : Finset ℂ := (finite_zeros_zetaEntireCompletion_strip b).toFinset
  have hrew1 : zetaZeroBandSum L x a b =
      ∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) else 0 := by
    unfold zetaZeroBandSum; congr 1; ext ρ; split_ifs <;> ring
  have hrew2 : zetaZeroPowSum p a b =
      ∑ᶠ ρ : ℂ, if a < ρ.im ∧ ρ.im ≤ b then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          (1 / ρ.im ^ p) else 0 := by
    unfold zetaZeroPowSum; congr 1; ext ρ; split_ifs <;> simp [div_eq_mul_inv]
  rw [hrew1, hrew2, finsum_eq_sum_of_support_subset _ (support_zero_term_subset ha),
    finsum_eq_sum_of_support_subset _ (support_zero_term_subset ha), Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [Set.Finite.mem_toFinset] at hρ
  split_ifs with hcond
  · have hbd := hpt ρ hρ.1 hcond.1 hcond.2
    have hmul := mul_le_mul_of_nonneg_left hbd
      (Nat.cast_nonneg (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ))
    calc (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            (x ^ ρ.re * ‖hannLaplace L ρ / ρ‖)
        ≤ (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            (C / ρ.im ^ p) := hmul
      _ = C * ((analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
            (1 / ρ.im ^ p)) := by ring
  · simp

theorem norm_hannLaplace_div_le_one_div_im {L : ℝ} (hL : 0 < L) {ρ : ℂ}
    (hre : 0 ≤ ρ.re) (him : 0 < ρ.im) :
    ‖hannLaplace L ρ / ρ‖ ≤ 1 / ρ.im := by
  rw [norm_div]
  have h1 : ‖hannLaplace L ρ‖ ≤ 1 := norm_hannLaplace_le_of_re_nonneg hL hre
  have h2 : ρ.im ≤ ‖ρ‖ := (le_abs_self ρ.im).trans (Complex.abs_im_le_norm ρ)
  exact div_le_div₀ zero_le_one h1 him h2

theorem norm_hannLaplace_div_le_four_pow {L a : ℝ} (hL : 0 < L) (hω : 2 * π / L < a)
    {ρ : ℂ} (hre : 0 ≤ ρ.re) (him : a < ρ.im) :
    ‖hannLaplace L ρ / ρ‖ ≤
      ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * a)) ^ 2)) / ρ.im ^ 4 := by
  have ha_pos : 0 < a := lt_trans (by positivity) hω
  have him_pos : 0 < ρ.im := lt_trans ha_pos him
  have hω_im : 2 * π / L < |ρ.im| := by rw [abs_of_pos him_pos]; exact hω.trans him
  have hdec := norm_hannLaplace_div_le_of_re_nonneg hL hre hω_im
  have hratio : 2 * π / (L * a) < 1 := by
    rw [div_lt_one (by positivity)]
    rw [div_lt_iff₀ hL] at hω
    linarith
  have hfac_pos : 0 < 1 - (2 * π / (L * a)) ^ 2 := by
    have h0 : 0 < 2 * π / (L * a) := by positivity
    nlinarith
  have hden_le : ρ.im ^ 2 * (1 - (2 * π / (L * a)) ^ 2) ≤ ρ.im ^ 2 - (2 * π / L) ^ 2 := by
    have h1 : (2 * π / L) ^ 2 = (2 * π / (L * a)) ^ 2 * a ^ 2 := by
      field_simp [hL.ne', ha_pos.ne']
    have h2 : a ^ 2 ≤ ρ.im ^ 2 := pow_le_pow_left₀ ha_pos.le him.le 2
    have h3 : (2 * π / (L * a)) ^ 2 * a ^ 2 ≤ (2 * π / (L * a)) ^ 2 * ρ.im ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    linarith
  calc ‖hannLaplace L ρ / ρ‖
      ≤ (8 * π ^ 2 / L ^ 3) / (ρ.im ^ 2 * (ρ.im ^ 2 - (2 * π / L) ^ 2)) := hdec
    _ ≤ (8 * π ^ 2 / L ^ 3) / (ρ.im ^ 2 * (ρ.im ^ 2 * (1 - (2 * π / (L * a)) ^ 2))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hden_le (sq_nonneg _))
    _ = ((8 * π ^ 2 / L ^ 3) / (1 - (2 * π / (L * a)) ^ 2)) / ρ.im ^ 4 := by
        field_simp [hL.ne', hfac_pos.ne', him_pos.ne']

/-- Constant-term zero sum bound at `L = 1, x = 1`: `zetaZeroSum 1 1 T ≤ 1 / 2`. -/
theorem zetaZeroSum_one_one_le (T : ℝ) : zetaZeroSum 1 1 T ≤ 1 / 2 := by
  set T' : ℝ := max 13 T
  have hstep1 : zetaZeroSum 1 1 T ≤ zetaZeroBandSum 1 1 13 T' :=
    zetaZeroSum_le_bandSum zero_lt_one (le_max_right 13 T) (le_max_left 13 T)
  have hω : 2 * π / 1 < 13 := by linarith [Real.pi_lt_d2]
  have hC : (8 * π ^ 2 / 1 ^ 3) / (1 - (2 * π / (1 * 13)) ^ 2) ≤ 106 := by
    have hpi_le : 2 * π / (1 * 13) ≤ 629 / 1300 := by linarith [Real.pi_lt_d4]
    have hden_ge : (3 / 4 : ℝ) ≤ 1 - (2 * π / (1 * 13)) ^ 2 := by
      have hnn : 0 ≤ 2 * π / (1 * 13) := by positivity
      nlinarith
    have hnum_le : 8 * π ^ 2 / 1 ^ 3 ≤ 8 * (315 / 100 : ℝ) ^ 2 := by
      have hpi_lt : π ≤ 315 / 100 := by linarith [Real.pi_lt_d2]
      nlinarith [Real.pi_pos]
    calc (8 * π ^ 2 / 1 ^ 3) / (1 - (2 * π / (1 * 13)) ^ 2)
        ≤ (8 * (315 / 100 : ℝ) ^ 2) / (3 / 4) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ ≤ 106 := by norm_num
  have hstep2 : zetaZeroBandSum 1 1 13 T' ≤ 106 * zetaZeroPowSum 4 13 T' := by
    refine zetaZeroBandSum_le_powSum (by norm_num) fun ρ hρ h13 _ ↦ ?_
    obtain ⟨hre0, _, _⟩ := zero_strip_of_zetaEntireCompletion_eq_zero hρ
    rw [Real.one_rpow, one_mul]
    have hdec := norm_hannLaplace_div_le_four_pow zero_lt_one hω hre0.le h13
    exact hdec.trans (div_le_div_of_nonneg_right hC (pow_nonneg (by linarith) 4))
  have hpow4 : zetaZeroPowSum 4 13 T' ≤ 23 / 10000 := by
    have htail := zetaZeroPowSum_four_tail_le (a := 13) (b := T') (by norm_num) (le_max_left 13 T)
    have hlog13_sub : Real.log (13 / (2 * π)) < 73 / 100 := by
      rw [Real.log_div (by norm_num) (by positivity)]
      linarith [log_13_lt, log_two_pi_gt]
    have h1 : (3 * Real.log (13 / (2 * π)) + 1) / (18 * π * 13 ^ 3) ≤
        (3 * (73 / 100 : ℝ) + 1) / (18 * (314 / 100) * 13 ^ 3) := by
      refine div_le_div₀ (by norm_num) (by linarith) (by positivity) ?_
      have := Real.pi_gt_d2
      nlinarith
    have h2 : (8 * Real.log 13 + 43) / 13 ^ 4 ≤ (8 * (2565 / 1000 : ℝ) + 43) / 13 ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [log_13_lt]
    linarith [htail, h1, h2]
  calc zetaZeroSum 1 1 T
      ≤ zetaZeroBandSum 1 1 13 T' := hstep1
    _ ≤ 106 * zetaZeroPowSum 4 13 T' := hstep2
    _ ≤ 106 * (23 / 10000) := by linarith
    _ ≤ 1 / 2 := by norm_num

end

end ExplicitPrimeAbundancy

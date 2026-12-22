module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Continuity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Dimension-Linear Lower Bounds on the Sharp `p = 2` Euclidean Sobolev Constant

This module proves an elementary strict upper bound on the Gamma ratio `Γ(N) / Γ(N / 2)` for
every integer `N ≥ 2`, deduces the dimension-linear lower bound `π (N - 2) < S_{N,2}^{-2}` for
the sharp Euclidean `W^{1,2}` Sobolev constant of Aubin (1976) and Talenti (1976), evaluates
`S_{N,2}^{-2}` explicitly at `N = 3` and `N = 4`, and establishes the uniform strict lower bound
`2 N - 1 < S_{N,2}^{-2}` for every integer `N ≥ 3`. All results are proved under standard Lean
axioms.

## Main declarations

* `Sobolev.gamma_div_gamma_half_lt_rpow`: the strict Gamma-ratio bound
  `Γ(N) / Γ(N / 2) < N ^ (N / 2)` for every `2 ≤ N`.
* `Sobolev.pi_mul_sub_two_lt_sharpSobolevConst_two_rpow_neg_two`: the dimension-linear lower
  bound `π (N - 2) < S_{N,2}^{-2}` for every `3 ≤ N`.
* `Sobolev.sharpSobolevConst_three_two_rpow_neg_two`: exact evaluation
  `S_{3,2}^{-2} = 3 (π / 2) ^ (4 / 3)`.
* `Sobolev.sharpSobolevConst_four_two_rpow_neg_two`: exact evaluation
  `S_{4,2}^{-2} = 8 π / √6`.
* `Sobolev.two_mul_sub_one_lt_sharpSobolevConst_two_rpow_neg_two`: uniform strict lower bound
  `2 N - 1 < S_{N,2}^{-2}` for every `3 ≤ N`.

## References

* Chao Ji, Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal functions on the
  lattice graph $\mathbb Z^N$*, arXiv:2609.18142 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sobolev

open TauCeti
open scoped Nat

/-! ### 1. Gamma-ratio upper bound -/

private theorem gamma_add_div_gamma {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ,
      Real.Gamma ((m + k : ℕ) : ℝ) / Real.Gamma (m : ℝ) =
        ∏ i ∈ Finset.range k, ((m + i : ℕ) : ℝ)
  | 0 => by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    simp [div_self (Real.Gamma_pos_of_pos hm0).ne']
  | k + 1 => by
    have hpos : (0 : ℝ) < (m + k : ℕ) := by exact_mod_cast (by omega : 0 < m + k)
    have hstep : Real.Gamma ((m + (k + 1) : ℕ) : ℝ) =
        ((m + k : ℕ) : ℝ) * Real.Gamma ((m + k : ℕ) : ℝ) := by
      rw [show ((m + (k + 1) : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_add_one hpos.ne']
    rw [hstep, mul_div_assoc, gamma_add_div_gamma hm k, Finset.prod_range_succ, mul_comm]

private theorem gamma_even_div_gamma_half {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma ((2 * m : ℕ) : ℝ) / Real.Gamma (((2 * m : ℕ) : ℝ) / 2) <
      ((2 * m : ℕ) : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) := by
  have hhalf : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hhalf, Real.rpow_natCast, show 2 * m = m + m by omega, gamma_add_div_gamma hm m]
  have hrhs : ((m + m : ℕ) : ℝ) ^ m = ∏ _i ∈ Finset.range m, ((m + m : ℕ) : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hrhs]
  refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ by positivity) ?_
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  intro i hi
  rw [Finset.mem_range] at hi
  exact_mod_cast (by omega : m + i < m + m)

private theorem gamma_odd_div_gamma_half (m : ℕ) :
    Real.Gamma (2 * (m : ℝ) + 1) / Real.Gamma ((m : ℝ) + 1 / 2) =
      (4 : ℝ) ^ m * (m ! : ℝ) / √Real.pi := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_add, zero_add, Real.Gamma_one, Real.Gamma_one_half_eq]
    simp
  | succ m ih =>
    have h1 : Real.Gamma (2 * ((m + 1 : ℕ) : ℝ) + 1) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * Real.Gamma (2 * (m : ℝ) + 1) := by
      have ha : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have hb : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      rw [show 2 * ((m + 1 : ℕ) : ℝ) + 1 = (2 * (m : ℝ) + 2) + 1 by push_cast; ring,
        Real.Gamma_add_one ha,
        show (2 * (m : ℝ) + 2) = (2 * (m : ℝ) + 1) + 1 by ring,
        Real.Gamma_add_one hb, mul_assoc]
    have h2 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
      have hc : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
      rw [show ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one hc]
    have hΓpos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hratio : Real.Gamma (2 * ((m + 1 : ℕ) : ℝ) + 1) /
        Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        4 * ((m : ℝ) + 1) * (Real.Gamma (2 * (m : ℝ) + 1) / Real.Gamma ((m : ℝ) + 1 / 2)) := by
      rw [h1, h2]
      have hm12 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hΓne : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 := hΓpos.ne'
      field_simp
      ring
    rw [hratio, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private theorem factorial_le_half_succ_pow (m : ℕ) :
    (m ! : ℝ) ≤ (((m : ℝ) + 1) / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hbern : (2 : ℝ) ≤ (1 + 1 / ((m : ℝ) + 1)) ^ (m + 1) := by
      have ha : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      have h := one_add_mul_le_pow (a := 1 / ((m : ℝ) + 1)) (by linarith) (m + 1)
      have hlhs : 1 + ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 2 := by
        push_cast
        field_simp
        ring
      rwa [hlhs] at h
    have hstep : ((m : ℝ) + 1) * (((m : ℝ) + 1) / 2) ^ m ≤
        ((((m + 1 : ℕ) : ℝ) + 1) / 2) ^ (m + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hbern (by positivity :
        (0 : ℝ) ≤ (((m : ℝ) + 1) / 2) ^ (m + 1))
      have hlhs : 2 * (((m : ℝ) + 1) / 2) ^ (m + 1) =
          ((m : ℝ) + 1) * (((m : ℝ) + 1) / 2) ^ m := by
        rw [pow_succ]
        ring
      have hrhs : (1 + 1 / ((m : ℝ) + 1)) ^ (m + 1) * (((m : ℝ) + 1) / 2) ^ (m + 1) =
          ((((m + 1 : ℕ) : ℝ) + 1) / 2) ^ (m + 1) := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp
      rwa [hlhs, hrhs] at hmul
    calc
      (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) / 2) ^ m :=
        mul_le_mul_of_nonneg_left ih hm1.le
      _ ≤ ((((m + 1 : ℕ) : ℝ) + 1) / 2) ^ (m + 1) := hstep

private theorem gamma_odd_div_gamma_half_lt_rpow {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma ((2 * m + 1 : ℕ) : ℝ) / Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) <
      ((2 * m + 1 : ℕ) : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  set a : ℝ := 2 * (m : ℝ) + 1
  have ha_cast : ((2 * m + 1 : ℕ) : ℝ) = a := by
    dsimp [a]
    push_cast
    ring
  have ha3 : 3 ≤ a := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [a]
    linarith
  have ha0 : 0 < a := by linarith
  have hsqrtπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hhalf : a / 2 = (m : ℝ) + 1 / 2 := by
    dsimp [a]
    ring
  rw [ha_cast, hhalf, gamma_odd_div_gamma_half m]
  have hfac : (4 : ℝ) ^ m * (m ! : ℝ) ≤ a ^ m * (1 + 1 / a) ^ m := by
    have h1 : (4 : ℝ) ^ m * (m ! : ℝ) ≤ (4 : ℝ) ^ m * (((m : ℝ) + 1) / 2) ^ m :=
      mul_le_mul_of_nonneg_left (factorial_le_half_succ_pow m) (by positivity)
    have h2 : (4 : ℝ) ^ m * (((m : ℝ) + 1) / 2) ^ m = a ^ m * (1 + 1 / a) ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      have ha_ne : a ≠ 0 := ha0.ne'
      dsimp [a]
      field_simp
      ring
    rwa [h2] at h1
  have hexp_bound : (1 + 1 / a) ^ m < Real.exp (1 / 2) := by
    have h1 : (1 + 1 / a) ^ m ≤ Real.exp (1 / a) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / a)]) m
    have h2 : Real.exp (1 / a) ^ m = Real.exp ((m : ℝ) * (1 / a)) := by
      rw [← Real.exp_natCast_mul]
    have h3 : (m : ℝ) * (1 / a) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ ha0 (by norm_num : (0 : ℝ) < 2)]
      dsimp [a]
      linarith
    exact lt_of_le_of_lt (h2 ▸ h1) (Real.exp_lt_exp.mpr h3)
  have hsqrt_bound : Real.exp (1 / 2) < √Real.pi * √a := by
    have hsq : Real.exp (1 / 2) ^ 2 < Real.pi * a := by
      have he : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [he]
      have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    rw [← Real.sqrt_mul Real.pi_pos.le]
    exact Real.lt_sqrt_of_sq_lt hsq
  have hlt : (a ^ m * (1 + 1 / a) ^ m) / √Real.pi < a ^ m * √a := by
    rw [div_lt_iff₀ hsqrtπ]
    calc
      a ^ m * (1 + 1 / a) ^ m < a ^ m * (√Real.pi * √a) :=
        mul_lt_mul_of_pos_left (hexp_bound.trans hsqrt_bound) (by positivity)
      _ = a ^ m * √a * √Real.pi := by ring
  have hrhs : a ^ m * √a = a ^ ((m : ℝ) + 1 / 2) := by
    rw [Real.rpow_add ha0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  calc
    (4 : ℝ) ^ m * (m ! : ℝ) / √Real.pi ≤ (a ^ m * (1 + 1 / a) ^ m) / √Real.pi :=
      div_le_div_of_nonneg_right hfac hsqrtπ.le
    _ < a ^ m * √a := hlt
    _ = a ^ ((m : ℝ) + 1 / 2) := hrhs

/-- Strict elementary upper bound `Γ(N) / Γ(N / 2) < N ^ (N / 2)` for every integer `N ≥ 2`. -/
theorem gamma_div_gamma_half_lt_rpow {N : ℕ} (hN : 2 ≤ N) :
    Real.Gamma (N : ℝ) / Real.Gamma ((N : ℝ) / 2) < (N : ℝ) ^ ((N : ℝ) / 2) := by
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    exact gamma_even_div_gamma_half (by omega)
  · exact gamma_odd_div_gamma_half_lt_rpow (by omega)

/-! ### 2. Dimension-linear lower bound `π (N - 2) < S_{N,2}^{-2}` -/

/-- Dimension-linear lower bound `π (N - 2) < sharpSobolevConst N 2 ^ (-2)` for `3 ≤ N`. -/
theorem pi_mul_sub_two_lt_sharpSobolevConst_two_rpow_neg_two {N : ℕ} (hN : 3 ≤ N) :
    Real.pi * ((N : ℝ) - 2) < sharpSobolevConst N 2 ^ (-2 : ℝ) := by
  rw [sharpSobolevConst_two_rpow_neg_two hN]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
    linarith
  have hΓhalf : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hΓN : 0 < Real.Gamma (N : ℝ) := Real.Gamma_pos_of_pos hN0
  have hratio : Real.Gamma (N : ℝ) / Real.Gamma ((N : ℝ) / 2) < (N : ℝ) ^ ((N : ℝ) / 2) :=
    gamma_div_gamma_half_lt_rpow (by omega)
  have hinv : ((N : ℝ) ^ ((N : ℝ) / 2))⁻¹ < Real.Gamma ((N : ℝ) / 2) / Real.Gamma (N : ℝ) := by
    have := inv_strictAnti₀ (div_pos hΓN hΓhalf) hratio
    rwa [inv_div] at this
  have hrpow : (((N : ℝ) ^ ((N : ℝ) / 2))⁻¹) ^ (2 / (N : ℝ)) <
      (Real.Gamma ((N : ℝ) / 2) / Real.Gamma (N : ℝ)) ^ (2 / (N : ℝ)) :=
    Real.rpow_lt_rpow (by positivity) hinv (by positivity)
  have hlhs_rpow : (((N : ℝ) ^ ((N : ℝ) / 2))⁻¹) ^ (2 / (N : ℝ)) = (N : ℝ)⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hN0.le,
      show (N : ℝ) / 2 * (2 / (N : ℝ)) = 1 by field_simp, Real.rpow_one]
  rw [hlhs_rpow] at hrpow
  have hmul := mul_lt_mul_of_pos_left hrpow
    (show 0 < (N : ℝ) * ((N : ℝ) - 2) * Real.pi by positivity)
  have hlhs : (N : ℝ) * ((N : ℝ) - 2) * Real.pi * (N : ℝ)⁻¹ = Real.pi * ((N : ℝ) - 2) := by
    field_simp
  rwa [hlhs] at hmul

/-! ### 3. Exact evaluations at `N = 3` and `N = 4` -/

/-- Exact evaluation `sharpSobolevConst 3 2 ^ (-2) = 3 * (π / 2) ^ (4 / 3)` in dimension `3`. -/
theorem sharpSobolevConst_three_two_rpow_neg_two :
    sharpSobolevConst 3 2 ^ (-2 : ℝ) = 3 * (Real.pi / 2) ^ ((4 : ℝ) / 3) := by
  rw [sharpSobolevConst_two_rpow_neg_two (by decide : 3 ≤ 3)]
  have hΓ32 : Real.Gamma ((3 : ℝ) / 2) = √Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hΓ3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  norm_num only [Nat.cast_ofNat]
  rw [hΓ32, hΓ3]
  have hkey : Real.pi * (√Real.pi / 2 / 2) ^ ((2 : ℝ) / 3) =
      (Real.pi / 2) ^ ((4 : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← Real.rpow_natCast ((√Real.pi / 2 / 2) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_natCast ((Real.pi / 2) ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
    rw [div_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  calc
    3 * Real.pi * (√Real.pi / 2 / 2) ^ ((2 : ℝ) / 3) =
        3 * (Real.pi * (√Real.pi / 2 / 2) ^ ((2 : ℝ) / 3)) := by ring
    _ = 3 * (Real.pi / 2) ^ ((4 : ℝ) / 3) := by rw [hkey]

/-- Exact evaluation `sharpSobolevConst 4 2 ^ (-2) = 8 * π / √6` in dimension `4`. -/
theorem sharpSobolevConst_four_two_rpow_neg_two :
    sharpSobolevConst 4 2 ^ (-2 : ℝ) = 8 * Real.pi / √6 := by
  rw [sharpSobolevConst_two_rpow_neg_two (by decide : 3 ≤ 4)]
  have hΓ2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hΓ4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  norm_num only [Nat.cast_ofNat]
  rw [hΓ2, hΓ4, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
  ring

/-! ### 4. Uniform strict lower bound `2 N - 1 < S_{N,2}^{-2}` -/

/-- Uniform strict lower bound `2 N - 1 < sharpSobolevConst N 2 ^ (-2)` for every `3 ≤ N`. -/
theorem two_mul_sub_one_lt_sharpSobolevConst_two_rpow_neg_two {N : ℕ} (hN : 3 ≤ N) :
    2 * (N : ℝ) - 1 < sharpSobolevConst N 2 ^ (-2 : ℝ) := by
  rcases (by omega : N = 3 ∨ N = 4 ∨ 5 ≤ N) with rfl | rfl | hN5
  · rw [sharpSobolevConst_three_two_rpow_neg_two]
    norm_num only [Nat.cast_ofNat]
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast ((Real.pi / 2) ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
    have hpow : ((3 : ℝ) / 2) ^ (4 : ℕ) < (Real.pi / 2) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num)
    linarith
  · rw [sharpSobolevConst_four_two_rpow_neg_two]
    norm_num only [Nat.cast_ofNat]
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  · have hbound := pi_mul_sub_two_lt_sharpSobolevConst_two_rpow_neg_two hN
    have hN5r : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith

end Sobolev

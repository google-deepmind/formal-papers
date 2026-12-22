/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PaperLib.NumberTheory.LFunctions.KorobovWeyl

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.LFunctions.PostnikovCharSum

/-!
# Postnikov–Korobov Taylor-Window and Prime-Power Character Sum Bounds

Establishes textbook-general Korobov–Vinogradov–Postnikov bounds for bilinear Weyl sums with
Taylor-phase coordinates and for dyadic twisted character sums `∑_{N < n ≤ M} χ(n) n^{-it}` of
primitive Dirichlet characters modulo prime powers `q = p ^ γ`. Every theorem in this module is
proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.DirichletCharacter.norm_bilinearWeylSum_le_of_taylor_window`: parameterized Korobov
  bilinear Weyl sum bound when the coordinates in a sub-window `w₁ * L ≤ j + 1 ≤ w₂ * L`
  (`L = log |t| / log N`) match the Taylor log-phase.
* `PaperLib.DirichletCharacter.taylor_shift_and_remainder_le`: parameterized bilinear shift and
  Taylor remainder estimates for step `D * X * Y`.
* `PaperLib.DirichletCharacter.exists_norm_sum_mul_cpow_neg_I_le_postnikov_primePow`: uniform
  Vinogradov–Korobov–Postnikov saving bound for primitive characters modulo `p ^ γ` with
  `|t| ≤ (p ^ γ) ^ A` and `exp (C₁ * (log (p ^ γ)) ^ (2 / 3)) ≤ N ≤ (p ^ γ) ^ B`.

## References

* H. Davenport, *Multiplicative Number Theory*, Graduate Texts in Mathematics 74, Springer, 1980,
  DOI `10.1007/978-1-4757-5927-3`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, DOI `10.1017/cbo9780511618314`.
* W. D. Banks and I. E. Shparlinski, *Bounds on short character sums and L-functions with
  characters to a powerful modulus*, J. Anal. Math. (2019), DOI `10.1007/s11854-019-0060-4`.
-/

public section

open Filter Finset Real
open _root_.Complex _root_.DirichletCharacter

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Elementary Analytic and Parameter-Selection Helpers -/

/-- For `x > 0`, `Real.log x ≤ x`. -/
private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

/-- For `u ≥ 0`, `u ^ 2 / 4 ≤ Real.exp u`. -/
private lemma sq_div_four_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 4 ≤ Real.exp u := by
  have h1 : u / 2 ≤ Real.exp (u / 2) := (Real.add_one_le_exp (u / 2)).trans' (by linarith)
  have h2 : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  rw [← Real.exp_natCast_mul] at h2
  have h3 : (2 : ℕ) * (u / 2) = u := by push_cast; ring
  rw [h3] at h2; linarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]

private lemma two_pow_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one n
  rwa [← Real.exp_natCast_mul, mul_one] at h

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) two_le_exp_one
    _ = 1 := Real.log_exp 1

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Counting indices `j : Fin K` with `a ≤ j + 1 ≤ b` when `1 ≤ a`, `b ≤ K`, and `a + 1 ≤ b`. -/
private lemma card_filter_fin_Icc_ge {K : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hbK : b ≤ (K : ℝ))
    (hab : a + 1 ≤ b) :
    b - a - 1 ≤
      ((Finset.univ.filter fun j : Fin K ↦
          a ≤ ((j : ℕ) + 1 : ℝ) ∧ ((j : ℕ) + 1 : ℝ) ≤ b).card : ℝ) := by
  let lo : ℕ := Nat.ceil a
  let hi : ℕ := Nat.floor b
  have hlo_ge1 : 1 ≤ lo := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : a ≤ (lo : ℝ) := Nat.le_ceil a
    rw [h0, Nat.cast_zero] at hle; linarith)
  have hlo_le : (lo : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hhi_gt : b - 1 < (hi : ℝ) := by have := Nat.lt_floor_add_one b; linarith
  have hlo_le_hi : lo ≤ hi := Nat.le_floor (hlo_le.le.trans hab)
  have hhi_le_K : hi ≤ K := Nat.floor_le_of_le hbK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := ha.trans ((by linarith : a ≤ b).trans hbK)
    exact_mod_cast this
  let f : ℕ → Fin K := fun m ↦ ⟨min (m - 1) (K - 1), by omega⟩
  have hinj : Set.InjOn f (Finset.Icc lo hi : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ h
    have h1 := Finset.mem_Icc.mp hm₁
    have h2 := Finset.mem_Icc.mp hm₂
    have hv := congrArg Fin.val h
    dsimp only [f] at hv; omega
  have him_sub : (Finset.Icc lo hi).image f ⊆
      Finset.univ.filter fun j : Fin K ↦
        a ≤ ((j : ℕ) + 1 : ℝ) ∧ ((j : ℕ) + 1 : ℝ) ≤ b := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    have hval : ((f m : Fin K) : ℕ) + 1 = m := by dsimp only [f]; omega
    have hval_r : (((f m : Fin K) : ℕ) + 1 : ℝ) = (m : ℝ) := by exact_mod_cast hval
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hval_r]; exact (Nat.le_ceil a).trans (Nat.cast_le.mpr hm1)
    · rw [hval_r]; exact (Nat.cast_le.mpr hm2).trans (Nat.floor_le (by linarith))
  have hcard_le : (Finset.Icc lo hi).card ≤
      (Finset.univ.filter fun j : Fin K ↦
        a ≤ ((j : ℕ) + 1 : ℝ) ∧ ((j : ℕ) + 1 : ℝ) ≤ b).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card him_sub
  have hcard_icc : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcast : ((Finset.Icc lo hi).card : ℝ) ≤
      ((Finset.univ.filter fun j : Fin K ↦
        a ≤ ((j : ℕ) + 1 : ℝ) ∧ ((j : ℕ) + 1 : ℝ) ≤ b).card : ℝ) :=
    Nat.cast_le.mpr hcard_le
  linarith

/-- From `C * y^(2/3) ≤ x` with `0 ≤ C`, `0 < y`, deduce `C ^ 3 * y ^ 2 ≤ x ^ 3`. -/
private lemma cube_le_of_rpow_two_thirds_le {C x y : ℝ} (hC : 0 ≤ C) (hy : 0 < y)
    (h : C * y ^ (2 / 3 : ℝ) ≤ x) : C ^ 3 * y ^ 2 ≤ x ^ 3 := by
  have h1 : (C * y ^ (2 / 3 : ℝ)) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have h2 : (y ^ (2 / 3 : ℝ)) ^ 3 = y ^ 2 := by
    rw [← Real.rpow_natCast (y ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hy.le]; norm_num
  rwa [mul_pow, h2] at h1

/-- Bounds on `Nat.floor (Real.exp u)` for `u ≥ 2`: `1 ≤ X` and `u - 1 ≤ log X ≤ u`. -/
private lemma log_floor_exp_bounds {u : ℝ} (hu : 2 ≤ u) :
    let X := Nat.floor (Real.exp u)
    1 ≤ X ∧ u - 1 ≤ Real.log (X : ℝ) ∧ Real.log (X : ℝ) ≤ u := by
  intro X
  have hexp_ge : (4 : ℝ) ≤ Real.exp u := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ Real.exp ((2 : ℕ) : ℝ) := two_pow_le_exp_nat 2
      _ ≤ Real.exp u := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : Real.exp u < (X : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
    rw [h0, Nat.cast_zero] at hlt; linarith)
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX1
  have hX_le : (X : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hX_ge : Real.exp u / 2 ≤ (X : ℝ) := by
    have : Real.exp u < (X : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u); linarith
  refine ⟨hX1, ?_, ?_⟩
  · calc u - 1 ≤ u - Real.log 2 := by linarith [log_two_le_one]
      _ = Real.log (Real.exp u / 2) := by
          rw [Real.log_div (Real.exp_pos u).ne' (by norm_num), Real.log_exp]
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (by positivity) hX_ge
  · calc Real.log (X : ℝ) ≤ Real.log (Real.exp u) := Real.log_le_log hX_pos hX_le
      _ = u := Real.log_exp u

/-- For prime `p`, `n₀ ≥ 1`, and `γ ≥ 4 * p ^ 2 + 10 ^ 17 * n₀ ^ 9`, `log (p ^ γ)` satisfies
`6 * 10 ^ 16 * n₀ ^ 9 ≤ log (p ^ γ)`, `(10 ^ 5 * n₀ ^ 3) * (log (p ^ γ))^(2/3) ≤ (3 / 5) * logq`,
and `(10 ^ 5 * n₀ ^ 3) * max 1 (log p) ≤ (10 ^ 5 * n₀ ^ 3) * (log (p ^ γ))^(2/3)`. -/
private lemma primePow_log_lower_bounds {p γ n₀ : ℕ} (hp : p.Prime) (hn₀ : 1 ≤ n₀)
    (hγ : 4 * p ^ 2 + 10 ^ 17 * n₀ ^ 9 ≤ γ) :
    let logq : ℝ := Real.log ((p ^ γ : ℕ) : ℝ)
    (6 * 10 ^ 16 : ℝ) * (n₀ : ℝ) ^ 9 ≤ logq ∧
      ((10 ^ 5 : ℝ) * (n₀ : ℝ) ^ 3) * logq ^ (2 / 3 : ℝ) ≤ (3 / 5 : ℝ) * logq ∧
      ((10 ^ 5 : ℝ) * (n₀ : ℝ) ^ 3) * max 1 (Real.log (p : ℝ)) ≤
        ((10 ^ 5 : ℝ) * (n₀ : ℝ) ^ 3) * logq ^ (2 / 3 : ℝ) := by
  intro logq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  have hlogp_ge : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hp2)
  have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) := log_le_self_of_pos hp_pos
  have hlogq_eq : logq = (γ : ℝ) * Real.log (p : ℝ) := by
    change Real.log ((p ^ γ : ℕ) : ℝ) = _; rw [Nat.cast_pow, Real.log_pow]
  have hγ_r : (4 * (p : ℝ) ^ 2 + 10 ^ 17 * (n₀ : ℝ) ^ 9 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hlogq_ge : (6 * 10 ^ 16 : ℝ) * (n₀ : ℝ) ^ 9 ≤ logq := by
    rw [hlogq_eq]
    have h1 : (10 ^ 17 : ℝ) * (n₀ : ℝ) ^ 9 ≤ (γ : ℝ) := by nlinarith only [hγ_r]
    have hlogp_06 : (0.6 : ℝ) ≤ Real.log (p : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (0.6 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) hp2)
    calc (6 * 10 ^ 16 : ℝ) * (n₀ : ℝ) ^ 9 = ((10 ^ 17 : ℝ) * (n₀ : ℝ) ^ 9) * (0.6 : ℝ) := by ring
      _ ≤ (γ : ℝ) * Real.log (p : ℝ) := mul_le_mul h1 hlogp_06 (by norm_num) (by positivity)
  have hlogq_pos : 0 < logq := lt_of_lt_of_le (by positivity) hlogq_ge
  have hrpow_le : ((10 ^ 5 : ℝ) * (n₀ : ℝ) ^ 3) * logq ^ (2 / 3 : ℝ) ≤ (3 / 5 : ℝ) * logq := by
    have hcube : (((10 ^ 5 : ℝ) * (n₀ : ℝ) ^ 3) * logq ^ (2 / 3 : ℝ)) ^ 3 ≤
        ((3 / 5 : ℝ) * logq) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (logq ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hlogq_pos.le,
        show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num, Real.rpow_two]
      have h1 : (10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9 ≤ (27 / 125 : ℝ) * logq := by
        calc (10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9 ≤
              ((27 / 125 : ℝ) * (6 * 10 ^ 16)) * (n₀ : ℝ) ^ 9 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ (27 / 125 : ℝ) * logq := by nlinarith only [hlogq_ge]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg logq)
      nlinarith only [h2]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
  have hmax_le : max 1 (Real.log (p : ℝ)) ≤ logq ^ (2 / 3 : ℝ) := by
    have hmax_nn : 0 ≤ max 1 (Real.log (p : ℝ)) := by positivity
    have hmax_le_p : max 1 (Real.log (p : ℝ)) ≤ (p : ℝ) := max_le (by linarith) hlogp_le
    have hlogq_p2 : (2 : ℝ) * (p : ℝ) ^ 2 ≤ logq := by
      rw [hlogq_eq]; nlinarith [show (4 * (p : ℝ) ^ 2 : ℝ) ≤ (γ : ℝ) by
        nlinarith only [hγ_r, show (0 : ℝ) ≤ (10 ^ 17 : ℝ) * (n₀ : ℝ) ^ 9 by positivity]]
    have hcube : (max 1 (Real.log (p : ℝ))) ^ 3 ≤ (logq ^ (2 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast (logq ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hlogq_pos.le]; norm_num
      have h1 : (max 1 (Real.log (p : ℝ))) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ hmax_nn hmax_le_p 3
      have h2 : (p : ℝ) ^ 3 ≤ 4 * (p : ℝ) ^ 4 := by
        nlinarith [pow_nonneg hp_pos.le 3, hp2]
      nlinarith only [h1, h2, show 4 * (p : ℝ) ^ 4 ≤ logq ^ 2 by nlinarith only [hlogq_p2]]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
  exact ⟨hlogq_ge, hrpow_le, mul_le_mul_of_nonneg_left hmax_le (by positivity)⟩

/-- Combining bilinear shift, Taylor remainder, and pointwise Weyl bounds into
`4 * N * exp (-E_save)`. -/
private lemma combine_bilinear_errors {S : Finset ℕ} {K X Y D N : ℕ} {t E_save : ℝ}
    {val : ℝ} {θ : ℕ → Fin K → ℝ}
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hY_pos : (0 : ℝ) < (Y : ℝ))
    (hcard : (S.card : ℝ) ≤ (N : ℝ))
    (hbilin : val ≤ 2 * ((D * X * Y : ℕ) : ℝ) +
      |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) +
      (1 / ((X : ℝ) * (Y : ℝ))) * ∑ n ∈ S, ‖bilinearWeylSum K X Y (θ n)‖)
    (hbd : 2 * ((D * X * Y : ℕ) : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-E_save))
    (htay : |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
      (N : ℝ) * Real.exp (-E_save))
    (hweyl : ∀ n ∈ S, ‖bilinearWeylSum K X Y (θ n)‖ ≤ ((X : ℝ) * (Y : ℝ)) * Real.exp (-E_save)) :
    val ≤ 4 * (N : ℝ) * Real.exp (-E_save) := by
  have hXY_pos : (0 : ℝ) < (X : ℝ) * (Y : ℝ) := mul_pos hX_pos hY_pos
  have hsum : (1 / ((X : ℝ) * (Y : ℝ))) * ∑ n ∈ S, ‖bilinearWeylSum K X Y (θ n)‖ ≤
      (N : ℝ) * Real.exp (-E_save) := by
    calc _ ≤ (1 / ((X : ℝ) * (Y : ℝ))) *
            ∑ _n ∈ S, (((X : ℝ) * (Y : ℝ)) * Real.exp (-E_save)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hweyl) (by positivity)
      _ = (S.card : ℝ) * Real.exp (-E_save) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hXY_pos.ne']
      _ ≤ (N : ℝ) * Real.exp (-E_save) := by gcongr
  linarith

/-! ### Section 2: Parameterized Taylor-Window Bilinear Weyl and Remainder Bounds -/

/-- Rational-approximation error for `aj / qj` with `qj = ⌊1 / |θj|⌋₊` in the Taylor window. -/
private lemma taylor_window_rat_approx
    {K Y s m qj C_r : ℕ} {logN L θj R δ₁ b_Y w₁ k_hi M₀ : ℝ}
    (hY1 : 1 ≤ Y) (hs1 : 1 ≤ s) (hm1 : 1 ≤ m) (hqj1 : 1 ≤ qj)
    (hlogN_pos : 0 < logN) (hk_hi : 0 < k_hi) (hM₀ : 0 < M₀)
    (hL_sq_le : L ^ 2 ≤ logN / M₀ ^ 3)
    (hK_le_L : (K : ℝ) ≤ k_hi * L)
    (hs_r : (s : ℝ) = ((2 + C_r : ℕ) : ℝ) * (K : ℝ) ^ 2)
    (hY_le : (Y : ℝ) ≤ Real.exp (b_Y * logN))
    (habs_θ_pos : 0 < |θj|) (hR_def : R = 1 / |θj|)
    (hR_lo : Real.exp (((1 - δ₁) - 1 / w₁) * ((m : ℝ) * logN)) ≤ R)
    (hrat_slack : 24 * ((2 + C_r : ℕ) : ℝ) * k_hi ^ 2 / M₀ ^ 3 + b_Y ≤ (1 - δ₁) - 1 / w₁)
    (hqj_le_R : (qj : ℝ) ≤ R) (hqj_lt : R < (qj : ℝ) + 1)
    (hqj_ge_half : R / 2 ≤ (qj : ℝ)) :
    let aj : ℤ := if 0 ≤ θj then 1 else -1
    |θj - (aj : ℝ) / (qj : ℝ)| ≤
      1 / (4 * (qj : ℝ) * (2 * ((s * Y ^ m : ℕ) : ℝ) + 1)) := by
  intro aj
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hqj_pos : (0 : ℝ) < (qj : ℝ) := Nat.cast_pos.mpr hqj1
  have hdist_sq : |θj - (aj : ℝ) / (qj : ℝ)| ≤ 1 / ((qj : ℝ) * (qj : ℝ)) := by
    have hsign : |θj - (aj : ℝ) / (qj : ℝ)| = |(|θj| - 1 / (qj : ℝ))| := by
      dsimp only [aj]; split_ifs with h0
      · rw [Int.cast_one, abs_of_nonneg h0]
      · rw [Int.cast_neg, Int.cast_one, abs_of_neg (lt_of_not_ge h0), neg_div, sub_neg_eq_add,
          show θj + 1 / (qj : ℝ) = -(-θj - 1 / (qj : ℝ)) by ring, abs_neg]
    have hle1 : |θj| ≤ 1 / (qj : ℝ) := (le_div_iff₀ hqj_pos).mpr
      (by rw [mul_comm]; exact (le_div_iff₀ habs_θ_pos).mp (hR_def ▸ hqj_le_R))
    have hgt1 : 1 / ((qj : ℝ) + 1) < |θj| := (div_lt_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ habs_θ_pos).mp (hR_def ▸ hqj_lt))
    rw [hsign, abs_of_nonpos (by linarith only [hle1])]
    calc -(|θj| - 1 / (qj : ℝ)) = 1 / (qj : ℝ) - |θj| := by ring
      _ ≤ 1 / ((qj : ℝ) * ((qj : ℝ) + 1)) := by
          have := sub_le_sub_left hgt1.le (1 / (qj : ℝ))
          rwa [show 1 / (qj : ℝ) - 1 / ((qj : ℝ) + 1) = 1 / ((qj : ℝ) * ((qj : ℝ) + 1)) by
            field_simp [hqj_pos.ne']; ring] at this
      _ ≤ 1 / ((qj : ℝ) * (qj : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hqj_pos hqj_pos) (by nlinarith only [hqj_pos])
  have h4V_le_qj : 4 * (2 * ((s * Y ^ m : ℕ) : ℝ) + 1) ≤ (qj : ℝ) := by
    let A_r : ℝ := ((2 + C_r : ℕ) : ℝ)
    let η_s : ℝ := 24 * A_r * k_hi ^ 2 / M₀ ^ 3
    have hV_le : 2 * ((s * Y ^ m : ℕ) : ℝ) + 1 ≤ 3 * (s : ℝ) * (Y : ℝ) ^ m := by
      have h1 : (1 : ℝ) ≤ ((s * Y ^ m : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hs1 (pow_pos hY1 m)
      push_cast at h1 ⊢; linarith only [h1]
    have h24s_le : 24 * (s : ℝ) ≤ Real.exp (η_s * logN) := by
      have hK_sq : (K : ℝ) ^ 2 ≤ k_hi ^ 2 * (logN / M₀ ^ 3) := by
        have h1 : (K : ℝ) ^ 2 ≤ (k_hi * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le_L 2
        exact (by linarith only [h1, show (k_hi * L) ^ 2 = k_hi ^ 2 * L ^ 2 by ring] :
          (K : ℝ) ^ 2 ≤ k_hi ^ 2 * L ^ 2).trans
            (mul_le_mul_of_nonneg_left hL_sq_le (sq_nonneg k_hi))
      calc 24 * (s : ℝ) = 24 * A_r * (K : ℝ) ^ 2 := by dsimp only [A_r]; rw [hs_r]; ring
        _ ≤ η_s * logN := by
            rw [show η_s * logN = 24 * A_r * (k_hi ^ 2 * (logN / M₀ ^ 3)) by
              dsimp only [η_s]; ring]
            exact mul_le_mul_of_nonneg_left hK_sq (by dsimp only [A_r]; positivity)
        _ ≤ Real.exp (η_s * logN) := by linarith only [Real.add_one_le_exp (η_s * logN)]
    have hYm_le : (Y : ℝ) ^ m ≤ Real.exp (b_Y * ((m : ℝ) * logN)) := by
      calc (Y : ℝ) ^ m ≤ (Real.exp (b_Y * logN)) ^ m := pow_le_pow_left₀ hY_pos.le hY_le m
        _ = Real.exp (b_Y * ((m : ℝ) * logN)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hlogN_le : logN ≤ (m : ℝ) * logN :=
      (one_mul logN).symm.trans_le
        (mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hm1) hlogN_pos.le)
    have h24sY : 24 * (s : ℝ) * (Y : ℝ) ^ m ≤ R := by
      calc 24 * (s : ℝ) * (Y : ℝ) ^ m
          ≤ Real.exp (η_s * logN) * Real.exp (b_Y * ((m : ℝ) * logN)) :=
            mul_le_mul h24s_le hYm_le (pow_nonneg hY_pos.le m) (Real.exp_pos _).le
        _ ≤ Real.exp (((1 - δ₁) - 1 / w₁) * ((m : ℝ) * logN)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hη_nn : 0 ≤ η_s := by dsimp only [η_s, A_r]; positivity
            have h1 := mul_le_mul_of_nonneg_left hlogN_le hη_nn
            have h2 := mul_le_mul_of_nonneg_right hrat_slack (by positivity : 0 ≤ (m : ℝ) * logN)
            linarith only [h1, h2]
        _ ≤ R := hR_lo
    linarith only [hV_le, h24sY, hqj_ge_half]
  refine hdist_sq.trans ?_
  rw [show 4 * (qj : ℝ) * (2 * ((s * Y ^ m : ℕ) : ℝ) + 1) =
    (qj : ℝ) * (4 * (2 * ((s * Y ^ m : ℕ) : ℝ) + 1)) by ring]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h4V_le_qj hqj_pos.le)

/-- Single-coordinate rational-approximation saving for a Taylor phase `θ j` in the good window
`w₁ * L ≤ j + 1 ≤ w₂ * L` (used inside `norm_bilinearWeylSum_le_of_taylor_window`). -/
private lemma taylor_window_good_coord
    {D K X Y N n s C_r : ℕ}
    {t logN logt L θj Δ β δ₀ δ₁ a_X a_Y b_Y w₁ w₂ k_hi ε_n η_q M₀ logN_min γ_Δ : ℝ}
    {m : ℕ}
    (hn_lo : N < n) (ht_pos : 0 < |t|) (hD_pos : 1 ≤ D) (hX1 : 1 ≤ X) (hY1 : 1 ≤ Y)
    (hs1 : 1 ≤ s) (hm1 : 1 ≤ m) (hmK : m ≤ K)
    (hδ₀1 : δ₀ ≤ 1) (hδ₁ : δ₁ < 1) (hε_n : 0 ≤ ε_n) (ha_X : 0 < a_X) (ha_Y : 0 < a_Y)
    (hw₁ : 1 ≤ w₁) (hk_hi : 0 < k_hi) (hη_q : 0 < η_q) (hM₀ : 0 < M₀)
    (hlogN_pos : 0 < logN) (hlogt_pos : 0 < logt) (hlogt_min : logN_min / β ≤ logt)
    (hL_logN : L * logN = logt) (hL_ge1 : 1 ≤ L) (hL_sq_le : L ^ 2 ≤ logN / M₀ ^ 3)
    (hlogN_hi : logN ≤ β * logt) (hlog_n_ge : logN ≤ Real.log (n : ℝ))
    (hn_log : Real.log (n : ℝ) ≤ (1 + ε_n) * logN)
    (hD_lo : δ₀ * logN ≤ Real.log (D : ℝ)) (hD_hi : Real.log (D : ℝ) ≤ δ₁ * logN)
    (hK_le_L : (K : ℝ) ≤ k_hi * L) (hs_r : (s : ℝ) = ((2 + C_r : ℕ) : ℝ) * (K : ℝ) ^ 2)
    (hlogX_lo : a_X * logN ≤ Real.log (X : ℝ)) (hlogY_lo : a_Y * logN ≤ Real.log (Y : ℝ))
    (hY_le : (Y : ℝ) ≤ Real.exp (b_Y * logN)) (ht_eq : |t| = Real.exp logt)
    (hΔ_ge : Real.exp (-γ_Δ * logt) ≤ Δ) (hγ_nn : 0 ≤ γ_Δ)
    (hrat_slack : 24 * ((2 + C_r : ℕ) : ℝ) * k_hi ^ 2 / M₀ ^ 3 + b_Y ≤ (1 - δ₁) - 1 / w₁)
    (hlog_quad_deriv :
      8 * (7 * k_hi / M₀ ^ 3 * β + (1 + ε_n - δ₀) * w₂ - 1) ≤ η_q ^ 2 * (logN_min / β))
    (hlog_quad_base :
      4 + 4 * (7 * k_hi / M₀ ^ 3 * β + (1 + ε_n - δ₀) * w₂ - 1) * (logN_min / β) ≤
        (η_q * (logN_min / β)) ^ 2 / 4)
    (h1_exp : 4 ≤ ((1 - δ₁) * w₁ - 1 - γ_Δ) * logt) (h2_exp : 4 ≤ (a_X * w₁ - γ_Δ) * logt)
    (h3_slack : η_q ≤ a_Y * w₁ - γ_Δ)
    (h4_slack :
      7 * k_hi / M₀ ^ 3 * β + max 0 ((1 + ε_n - δ₀) - (a_X + a_Y)) * w₂ - (1 - η_q) ≤ -γ_Δ)
    (hm_lo : w₁ * L ≤ (m : ℝ)) (hm_hi : (m : ℝ) ≤ w₂ * L)
    (habs_θ : |θj| = |t| / (2 * π * (m : ℝ)) * ((D : ℝ) / (n : ℝ)) ^ m) :
    ∑ u ∈ Finset.Icc (-((s * X ^ m : ℕ) : ℤ)) ((s * X ^ m : ℕ) : ℤ),
      minInvDist (2 * ((s * Y ^ m : ℕ) : ℝ) + 1) (θj * (u : ℝ)) ≤
    Δ * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ m) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have habs_θ_pos : 0 < |θj| := by rw [habs_θ]; positivity
  let R : ℝ := 1 / |θj|
  have hR_eq : R = (2 * π * (m : ℝ)) / |t| * ((n : ℝ) / (D : ℝ)) ^ m := by
    dsimp only [R]; rw [habs_θ, div_pow, div_pow]
    field_simp [ht_pos.ne', hD_pos_r.ne', hn_pos.ne']
  have hw₁_logt : w₁ * logt ≤ (m : ℝ) * logN := by
    have h1 := mul_le_mul_of_nonneg_right hm_lo hlogN_pos.le; rwa [mul_assoc, hL_logN] at h1
  have hw₂_logt : (m : ℝ) * logN ≤ w₂ * logt := by
    have h1 := mul_le_mul_of_nonneg_right hm_hi hlogN_pos.le; rwa [mul_assoc, hL_logN] at h1
  let e_q : ℝ := (1 - δ₁) * w₁ - 1
  let η_pi : ℝ := 7 * k_hi / M₀ ^ 3
  let E_q : ℝ := η_pi * β + (1 + ε_n - δ₀) * w₂ - 1
  have hR_lo_raw : Real.exp ((1 - δ₁) * ((m : ℝ) * logN) - logt) ≤ R := by
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * π * (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      nlinarith only [Real.pi_gt_three, h1]
    have hratio_ge : Real.exp ((1 - δ₁) * logN) ≤ (n : ℝ) / (D : ℝ) := by
      rw [← Real.exp_log (div_pos hn_pos hD_pos_r), Real.log_div hn_pos.ne' hD_pos_r.ne']
      exact Real.exp_le_exp.mpr (by linarith only [hlog_n_ge, hD_hi])
    have hpow_ge : Real.exp ((1 - δ₁) * ((m : ℝ) * logN)) ≤ ((n : ℝ) / (D : ℝ)) ^ m := by
      calc _ = (Real.exp ((1 - δ₁) * logN)) ^ m := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ ((n : ℝ) / (D : ℝ)) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hratio_ge m
    rw [hR_eq]
    calc Real.exp ((1 - δ₁) * ((m : ℝ) * logN) - logt)
        = 1 / |t| * Real.exp ((1 - δ₁) * ((m : ℝ) * logN)) := by
          rw [ht_eq, one_div_mul_eq_div, ← Real.exp_sub]
      _ ≤ (2 * π * (m : ℝ)) / |t| * ((n : ℝ) / (D : ℝ)) ^ m := by gcongr
  have hR_lo_w : Real.exp (((1 - δ₁) - 1 / w₁) * ((m : ℝ) * logN)) ≤ R := by
    refine (Real.exp_le_exp.mpr ?_).trans hR_lo_raw
    have hw₁_pos : 0 < w₁ := by linarith only [hw₁]
    have h1 : logt ≤ (1 / w₁) * ((m : ℝ) * logN) :=
      (by field_simp [hw₁_pos.ne'] : logt = (1 / w₁) * (w₁ * logt)).symm ▸
        mul_le_mul_of_nonneg_left hw₁_logt (by positivity)
    linarith only [h1]
  have hR_lo_t : Real.exp (e_q * logt) ≤ R := by
    refine (Real.exp_le_exp.mpr ?_).trans hR_lo_raw
    have h1 : e_q * logt = (1 - δ₁) * (w₁ * logt) - logt := by dsimp only [e_q]; ring
    have h2 : (1 - δ₁) * (w₁ * logt) ≤ (1 - δ₁) * ((m : ℝ) * logN) :=
      mul_le_mul_of_nonneg_left hw₁_logt (by linarith only [hδ₁])
    linarith only [h1, h2]
  have hη_pi_nn : 0 ≤ η_pi := by dsimp only [η_pi]; positivity
  have hR_hi : R ≤ Real.exp (η_pi * logN + (1 + ε_n - δ₀) * ((m : ℝ) * logN) - logt) := by
    have h2pi_le : 2 * π * (m : ℝ) ≤ Real.exp (η_pi * logN) := by
      have hm_k : (m : ℝ) ≤ k_hi * L := (Nat.cast_le.mpr hmK).trans hK_le_L
      have hpi : 2 * π ≤ 7 := by linarith only [Real.pi_lt_d2]
      have h1 : 2 * π * (m : ℝ) ≤ 7 * k_hi * L :=
        (mul_le_mul hpi hm_k hm_pos.le (by norm_num)).trans_eq (by ring)
      have h2 : 7 * k_hi * L ≤ 1 + η_pi * logN := by
        have h3 := mul_le_mul_of_nonneg_left ((by nlinarith only [hL_ge1] : L ≤ L ^ 2).trans
          hL_sq_le) (by positivity : 0 ≤ 7 * k_hi)
        linarith only [h3, show 7 * k_hi * (logN / M₀ ^ 3) = η_pi * logN by
          dsimp only [η_pi]; ring]
      exact (h1.trans h2).trans (by linarith only [Real.add_one_le_exp (η_pi * logN)])
    have hratio_le : (n : ℝ) / (D : ℝ) ≤ Real.exp ((1 + ε_n - δ₀) * logN) := by
      rw [← Real.exp_log (div_pos hn_pos hD_pos_r), Real.log_div hn_pos.ne' hD_pos_r.ne']
      exact Real.exp_le_exp.mpr (by linarith only [hn_log, hD_lo])
    have hpow_le : ((n : ℝ) / (D : ℝ)) ^ m ≤ Real.exp ((1 + ε_n - δ₀) * ((m : ℝ) * logN)) := by
      calc _ ≤ (Real.exp ((1 + ε_n - δ₀) * logN)) ^ m :=
            pow_le_pow_left₀ (by positivity) hratio_le m
        _ = Real.exp ((1 + ε_n - δ₀) * ((m : ℝ) * logN)) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hR_eq, ht_eq]
    calc (2 * π * (m : ℝ)) / Real.exp logt * ((n : ℝ) / (D : ℝ)) ^ m
        ≤ Real.exp (η_pi * logN) / Real.exp logt *
            Real.exp ((1 + ε_n - δ₀) * ((m : ℝ) * logN)) := by gcongr
      _ = Real.exp (η_pi * logN + (1 + ε_n - δ₀) * ((m : ℝ) * logN) - logt) := by
          rw [div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_sub]
  let qj : ℕ := Nat.floor R
  have hR_ge4 : (4 : ℝ) ≤ R := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ Real.exp (e_q * logt) := (two_pow_le_exp_nat 2).trans (Real.exp_le_exp.mpr (by
          push_cast; have hγt := mul_nonneg hγ_nn hlogt_pos.le
          dsimp only [e_q]; linarith only [h1_exp, hγt]))
      _ ≤ R := hR_lo_t
  have hqj1 : 1 ≤ qj := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ by
    have hlt := Nat.lt_floor_add_one R; change R < (qj : ℝ) + 1 at hlt
    rw [h0, Nat.cast_zero] at hlt; linarith only [hlt, hR_ge4])
  have hqj_pos : (0 : ℝ) < (qj : ℝ) := Nat.cast_pos.mpr hqj1
  have hqj_le_R : (qj : ℝ) ≤ R := Nat.floor_le (by linarith only [hR_ge4])
  have hqj_ge_half : R / 2 ≤ (qj : ℝ) := by linarith only [Nat.lt_floor_add_one R, hR_ge4]
  let aj : ℤ := if 0 ≤ θj then 1 else -1
  have hcop : Int.gcd aj (qj : ℤ) = 1 := by dsimp only [aj]; split_ifs <;> simp
  have happrox : |θj - (aj : ℝ) / (qj : ℝ)| ≤
      1 / (4 * (qj : ℝ) * (2 * ((s * Y ^ m : ℕ) : ℝ) + 1)) :=
    taylor_window_rat_approx hY1 hs1 hm1 hqj1 hlogN_pos hk_hi hM₀ hL_sq_le hK_le_L hs_r hY_le
      habs_θ_pos rfl hR_lo_w hrat_slack hqj_le_R (Nat.lt_floor_add_one R) hqj_ge_half
  have hlog_qj_le : Real.log (qj : ℝ) ≤ E_q * logt := by
    have h1 : Real.log (qj : ℝ) ≤ Real.log R := Real.log_le_log hqj_pos hqj_le_R
    have h2 : Real.log R ≤ η_pi * logN + (1 + ε_n - δ₀) * ((m : ℝ) * logN) - logt :=
      (Real.log_le_log (by linarith only [hR_ge4]) hR_hi).trans_eq (Real.log_exp _)
    have h3 := mul_le_mul_of_nonneg_left hlogN_hi hη_pi_nn
    have h4 : (1 + ε_n - δ₀) * ((m : ℝ) * logN) ≤ (1 + ε_n - δ₀) * (w₂ * logt) :=
      mul_le_mul_of_nonneg_left hw₂_logt (by linarith only [hε_n, hδ₀1])
    have h5 : η_pi * (β * logt) + (1 + ε_n - δ₀) * (w₂ * logt) - logt = E_q * logt := by
      dsimp only [E_q]; ring
    linarith only [h1, h2, h3, h4, h5]
  have h4log_le : 4 * (1 + Real.log (qj : ℝ)) ≤ Real.exp (η_q * logt) := by
    let x₀ : ℝ := logN_min / β
    have h1 : 4 * (1 + Real.log (qj : ℝ)) ≤ 4 + 4 * E_q * logt := by linarith only [hlog_qj_le]
    have hdiff_id : (η_q * logt) ^ 2 / 4 - (4 + 4 * E_q * logt) =
        ((η_q * x₀) ^ 2 / 4 - (4 + 4 * E_q * x₀)) +
          (logt - x₀) * (η_q ^ 2 * x₀ / 2 - 4 * E_q + (logt - x₀) * η_q ^ 2 / 4) := by ring
    have hbase_nn : 0 ≤ (η_q * x₀) ^ 2 / 4 - (4 + 4 * E_q * x₀) := by linarith only [hlog_quad_base]
    have hdiff_nn : 0 ≤ logt - x₀ := by linarith only [hlogt_min]
    have hη2 : 0 ≤ (logt - x₀) * η_q ^ 2 / 4 :=
      div_nonneg (mul_nonneg hdiff_nn (sq_nonneg η_q)) (by norm_num)
    have hterm_nn : 0 ≤ (logt - x₀) * (η_q ^ 2 * x₀ / 2 - 4 * E_q + (logt - x₀) * η_q ^ 2 / 4) :=
      mul_nonneg hdiff_nn (by linarith only [hlog_quad_deriv, hη2])
    have h2 : 4 + 4 * E_q * logt ≤ (η_q * logt) ^ 2 / 4 := by
      linarith only [hdiff_id, hbase_nn, hterm_nn]
    exact (h1.trans h2).trans (sq_div_four_le_exp (mul_pos hη_q hlogt_pos).le)
  have hXm_ge : Real.exp ((a_X * w₁) * logt) ≤ (X : ℝ) ^ m := by
    rw [← Real.exp_log (pow_pos hX_pos m), Real.log_pow]
    refine Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hlogX_lo hm_pos.le,
        mul_le_mul_of_nonneg_left hw₁_logt ha_X.le])
  have hYm_ge : Real.exp ((a_Y * w₁) * logt) ≤ (Y : ℝ) ^ m := by
    rw [← Real.exp_log (pow_pos hY_pos m), Real.log_pow]
    refine Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hlogY_lo hm_pos.le,
        mul_le_mul_of_nonneg_left hw₁_logt ha_Y.le])
  have hXYm_ge : Real.exp ((a_X + a_Y) * ((m : ℝ) * logN)) ≤ ((X : ℝ) * (Y : ℝ)) ^ m := by
    rw [← Real.exp_log (pow_pos (mul_pos hX_pos hY_pos) m), Real.log_pow]
    have hlogXY_lo : (a_X + a_Y) * logN ≤ Real.log ((X : ℝ) * (Y : ℝ)) := by
      rw [Real.log_mul hX_pos.ne' hY_pos.ne']; linarith only [hlogX_lo, hlogY_lo]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hlogXY_lo hm_pos.le])
  have hqj_ge : Real.exp (e_q * logt) / 2 ≤ (qj : ℝ) := by linarith only [hR_lo_t, hqj_ge_half]
  have hqj_exp := hqj_le_R.trans hR_hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  refine sum_minInvDist_le_saving_of_rat_approx (j := j) hs1 hX1 hY1 hqj1 hcop happrox ?_ ?_ ?_ ?_
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ hqj_pos]
    calc (8 : ℝ) = (2 : ℝ) ^ (4 : ℕ) / 2 := by norm_num
      _ ≤ Real.exp ((e_q - γ_Δ) * logt) / 2 := by
          gcongr
          exact (two_pow_le_exp_nat 4).trans (Real.exp_le_exp.mpr (by push_cast; exact h1_exp))
      _ = Real.exp (-γ_Δ * logt) * (Real.exp (e_q * logt) / 2) := by
          rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-γ_Δ * logt) * (qj : ℝ) := by gcongr
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ (pow_pos hX_pos (j + 1))]
    calc (12 : ℝ) ≤ Real.exp ((a_X * w₁ - γ_Δ) * logt) := by
          calc (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
            _ ≤ Real.exp ((4 : ℕ) : ℝ) := two_pow_le_exp_nat 4
            _ ≤ Real.exp ((a_X * w₁ - γ_Δ) * logt) :=
                Real.exp_le_exp.mpr (by push_cast; exact h2_exp)
      _ = Real.exp (-γ_Δ * logt) * Real.exp ((a_X * w₁) * logt) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-γ_Δ * logt) * (X : ℝ) ^ (j + 1) := by gcongr
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ (pow_pos hY_pos (j + 1))]
    have hlog_nn : 0 ≤ Real.log (qj : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hqj1)
    calc 2 * (1 + Real.log (qj : ℝ)) ≤ 4 * (1 + Real.log (qj : ℝ)) := by linarith only [hlog_nn]
      _ ≤ Real.exp ((a_Y * w₁ - γ_Δ) * logt) :=
          h4log_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3_slack hlogt_pos.le))
      _ = Real.exp (-γ_Δ * logt) * Real.exp ((a_Y * w₁) * logt) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-γ_Δ * logt) * (Y : ℝ) ^ (j + 1) := by gcongr
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ (pow_pos (mul_pos hX_pos hY_pos) (j + 1))]
    have hlog_nn : 0 ≤ Real.log (qj : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hqj1)
    have hcoef : ((1 + ε_n - δ₀) - (a_X + a_Y)) * (((j + 1 : ℕ) : ℝ) * logN) ≤
        max 0 ((1 + ε_n - δ₀) - (a_X + a_Y)) * (w₂ * logt) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hw₂_logt (le_max_left _ _))
    have hη_bd := mul_le_mul_of_nonneg_left hlogN_hi hη_pi_nn
    have hslack_t := mul_le_mul_of_nonneg_right h4_slack hlogt_pos.le
    calc 4 * (qj : ℝ) * (1 + Real.log (qj : ℝ))
        = (qj : ℝ) * (4 * (1 + Real.log (qj : ℝ))) := by ring
      _ ≤ Real.exp (η_pi * logN + (1 + ε_n - δ₀) * (((j + 1 : ℕ) : ℝ) * logN) - logt) *
            Real.exp (η_q * logt) :=
          mul_le_mul hqj_exp h4log_le (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp (-γ_Δ * logt + (a_X + a_Y) * (((j + 1 : ℕ) : ℝ) * logN)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; linarith only [hcoef, hη_bd, hslack_t]
      _ = Real.exp (-γ_Δ * logt) * Real.exp ((a_X + a_Y) * (((j + 1 : ℕ) : ℝ) * logN)) :=
          Real.exp_add _ _
      _ ≤ Real.exp (-γ_Δ * logt) * ((X : ℝ) * (Y : ℝ)) ^ (j + 1) := by gcongr

/-- Parameterized Korobov bilinear Weyl sum bound on a Taylor-phase coordinate window:
given `D, K, X, Y, N, n ≥ 1` with `N < n`, `|t| > 0`, `L = log |t| / log N`, lower and upper
logarithmic bounds on `N`, `D`, `n`, `X`, `Y`, `K`, and admissibility conditions on the
window `[w₁ * L, w₂ * L]` and saving parameters `(C_r, c₁, α, η_q)`, whenever `θ : Fin K → ℝ`
matches the Taylor phase `-(-1)^j t / (2π(j+1)) (D/n)^(j+1)` on `w₁ * L ≤ j + 1 ≤ w₂ * L`,
`‖bilinearWeylSum K X Y θ‖` satisfies the exponential Korobov saving bound. -/
theorem norm_bilinearWeylSum_le_of_taylor_window
    {D K X Y N n C_r : ℕ}
    {t β δ₀ δ₁ a_X a_Y b_Y b_XY w₁ w₂ k_hi c₁ α ε_n η_q M₀ logN_min : ℝ}
    {θ : Fin K → ℝ}
    (hN : 1 ≤ N) (hn_lo : N < n) (ht_pos : 0 < |t|) (hD_pos : 1 ≤ D)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (_hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hδ₁ : δ₁ < 1)
    (hε_n : 0 ≤ ε_n) (ha_X : 0 < a_X) (ha_Y : 0 < a_Y) (_hb_Y : 0 ≤ b_Y) (hb_XY : 0 < b_XY)
    (hw₁ : 1 ≤ w₁) (_hw_win : w₁ < w₂) (hk_hi : 0 < k_hi)
    (hc₁ : 0 < c₁) (hα : 0 < α) (hη_q : 0 < η_q) (hM₀ : 0 < M₀) (hlogN_min : 0 < logN_min)
    (hn_log : Real.log (n : ℝ) ≤ (1 + ε_n) * Real.log (N : ℝ))
    (hlogN_rpow : M₀ * (Real.log |t|) ^ (2 / 3 : ℝ) ≤ Real.log (N : ℝ))
    (hlogN_lo : logN_min ≤ Real.log (N : ℝ))
    (hlogN_hi : Real.log (N : ℝ) ≤ β * Real.log |t|)
    (hD_lo : δ₀ * Real.log (N : ℝ) ≤ Real.log (D : ℝ))
    (hD_hi : Real.log (D : ℝ) ≤ δ₁ * Real.log (N : ℝ))
    (hw₂K : w₂ * (Real.log |t| / Real.log (N : ℝ)) ≤ (K : ℝ))
    (hK_le : (K : ℝ) ≤ k_hi * (Real.log |t| / Real.log (N : ℝ)))
    (hX_lo : a_X * Real.log (N : ℝ) ≤ Real.log (X : ℝ))
    (hY_lo : a_Y * Real.log (N : ℝ) ≤ Real.log (Y : ℝ))
    (hY_le : (Y : ℝ) ≤ Real.exp (b_Y * Real.log (N : ℝ)))
    (hXY_hi : Real.log ((X : ℝ) * (Y : ℝ)) ≤ b_XY * Real.log (N : ℝ))
    (hCr : Real.exp (-(C_r : ℝ)) ≤ c₁ * α / 2)
    (hJ_slack : c₁ * k_hi + β ≤ w₂ - w₁)
    (hXY_slack :
      12 * ((2 + C_r : ℕ) : ℝ) ^ 2 * (3 * ((2 + C_r : ℕ) : ℝ) + 4) * k_hi ^ 2 / M₀ ^ 3 ≤
        (c₁ * α / 4) * (a_X + a_Y))
    (hrat_slack :
      24 * ((2 + C_r : ℕ) : ℝ) * k_hi ^ 2 / M₀ ^ 3 + b_Y ≤ (1 - δ₁) - 1 / w₁)
    (hlog_quad_deriv :
      8 * (7 * k_hi / M₀ ^ 3 * β + (1 + ε_n - δ₀) * w₂ - 1) ≤
        η_q ^ 2 * (logN_min / β))
    (hlog_quad_base :
      4 + 4 * (7 * k_hi / M₀ ^ 3 * β + (1 + ε_n - δ₀) * w₂ - 1) * (logN_min / β) ≤
        (η_q * (logN_min / β)) ^ 2 / 4)
    (h1_slack : 4 ≤ ((1 - δ₁) * w₁ - 1 - α * k_hi * b_XY) * (logN_min / β))
    (h2_slack : 4 ≤ (a_X * w₁ - α * k_hi * b_XY) * (logN_min / β))
    (h3_slack : η_q ≤ a_Y * w₁ - α * k_hi * b_XY)
    (h4_slack :
      7 * k_hi / M₀ ^ 3 * β +
          max 0 ((1 + ε_n - δ₀) - (a_X + a_Y)) * w₂ - (1 - η_q) ≤
        -(α * k_hi * b_XY))
    (hθ_good : ∀ j : Fin K,
      w₁ * (Real.log |t| / Real.log (N : ℝ)) ≤ ((j : ℕ) + 1 : ℝ) →
      ((j : ℕ) + 1 : ℝ) ≤ w₂ * (Real.log |t| / Real.log (N : ℝ)) →
        θ j = -((-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
          ((D : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1))) :
    ‖bilinearWeylSum K X Y θ‖ ≤
      ((X : ℝ) * (Y : ℝ)) *
        Real.exp (-(c₁ * α * (a_X + a_Y) / (16 * ((2 + C_r : ℕ) : ℝ) ^ 2 * k_hi ^ 2)) *
          (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2) := by
  let logN : ℝ := Real.log (N : ℝ)
  let logt : ℝ := Real.log |t|
  have hlogN_pos : 0 < logN := lt_of_lt_of_le hlogN_min hlogN_lo
  have hlogt_min : logN_min / β ≤ logt :=
    (div_le_iff₀ hβ).mpr (by linarith only [hlogN_lo, hlogN_hi])
  have hx₀_pos : 0 < logN_min / β := div_pos hlogN_min hβ
  have hlogt_pos : 0 < logt := lt_of_lt_of_le hx₀_pos hlogt_min
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by
    intro hX0
    have h0 : a_X * logN ≤ 0 := by have := hX_lo; rwa [hX0, Nat.cast_zero, Real.log_zero] at this
    linarith only [h0, mul_pos ha_X hlogN_pos])
  have hY1 : 1 ≤ Y := Nat.one_le_iff_ne_zero.mpr (by
    intro hY0
    have h0 : a_Y * logN ≤ 0 := by have := hY_lo; rwa [hY0, Nat.cast_zero, Real.log_zero] at this
    linarith only [h0, mul_pos ha_Y hlogN_pos])
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  let L : ℝ := logt / logN
  have hL_logN : L * logN = logt := div_mul_cancel₀ logt hlogN_pos.ne'
  have hL_ge_inv : 1 / β ≤ L := by
    dsimp only [L]; rw [div_le_div_iff₀ hβ hlogN_pos]; linarith only [hlogN_hi]
  have hL_ge1 : 1 ≤ L := ((one_le_div hβ).mpr hβ1).trans hL_ge_inv
  have hL_pos : 0 < L := by linarith only [hL_ge1]
  have hβL_ge1 : 1 ≤ β * L := by
    have h1 : β * (1 / β) ≤ β * L := mul_le_mul_of_nonneg_left hL_ge_inv hβ.le
    rwa [mul_one_div_cancel hβ.ne'] at h1
  have hcube : M₀ ^ 3 * logt ^ 2 ≤ logN ^ 3 :=
    cube_le_of_rpow_two_thirds_le hM₀.le hlogt_pos hlogN_rpow
  have hL_sq_le : L ^ 2 ≤ logN / M₀ ^ 3 := by
    dsimp only [L]; rw [div_pow, div_le_div_iff₀ (pow_pos hlogN_pos 2) (by positivity)]
    linarith only [hcube]
  have hw₁L_ge1 : 1 ≤ w₁ * L := by nlinarith only [hw₁, hL_ge1]
  have hw_gap : β * L < (w₂ - w₁) * L :=
    mul_lt_mul_of_pos_right (by linarith only [hJ_slack, mul_pos hc₁ hk_hi]) hL_pos
  have hw_step : w₁ * L + 1 < w₂ * L := by linarith only [hβL_ge1, hw_gap]
  have hK_ge2 : 2 ≤ K := by
    exact_mod_cast (by linarith only [hw₁L_ge1, hw_step, hw₂K] : (2 : ℝ) ≤ K)
  let A_r : ℝ := ((2 + C_r : ℕ) : ℝ)
  have hA_r_pos : 0 < A_r := by dsimp only [A_r]; positivity
  let J : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦
    w₁ * L ≤ ((j : ℕ) + 1 : ℝ) ∧ ((j : ℕ) + 1 : ℝ) ≤ w₂ * L
  have hJ_card : c₁ * (K : ℝ) ≤ (J.card : ℝ) := by
    have h1 := card_filter_fin_Icc_ge (K := K) (a := w₁ * L) (b := w₂ * L)
      hw₁L_ge1 hw₂K hw_step.le
    have h2 : c₁ * (K : ℝ) ≤ c₁ * (k_hi * L) := mul_le_mul_of_nonneg_left hK_le hc₁.le
    have h3 : (c₁ * k_hi + β) * L ≤ (w₂ - w₁) * L :=
      mul_le_mul_of_nonneg_right hJ_slack hL_pos.le
    linarith only [h1, h2, h3, hβL_ge1]
  have hlogXY_lo : (a_X + a_Y) * logN ≤ Real.log ((X : ℝ) * (Y : ℝ)) := by
    rw [Real.log_mul hX_pos.ne' hY_pos.ne']; linarith only [hX_lo, hY_lo]
  have hXY_large :
      (12 * A_r ^ 2) * (K : ℝ) * Real.log (9 * A_r ^ 2 * (K : ℝ) ^ 4) ≤
        (c₁ * α / 4) * Real.log ((X : ℝ) * (Y : ℝ)) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_ge2_r : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_ge2
    have hlog_bd : Real.log (9 * A_r ^ 2 * (K : ℝ) ^ 4) ≤ (3 * A_r + 4) * (K : ℝ) := by
      have h1 : 9 * A_r ^ 2 * (K : ℝ) ^ 4 = (3 * A_r) ^ 2 * (K : ℝ) ^ 4 := by ring
      rw [h1, Real.log_mul (by positivity) (pow_ne_zero 4 hK_pos.ne'), Real.log_pow, Real.log_pow]
      have hlog3A : Real.log (3 * A_r) ≤ 3 * A_r := log_le_self_of_pos (by positivity)
      have hlogK : Real.log (K : ℝ) ≤ (K : ℝ) := log_le_self_of_pos hK_pos
      have h2K : 2 * (3 * A_r) ≤ (3 * A_r) * (K : ℝ) := by nlinarith only [hK_ge2_r, hA_r_pos]
      push_cast; linarith only [hlog3A, hlogK, h2K]
    have hK_sq : (K : ℝ) ^ 2 ≤ k_hi ^ 2 * (logN / M₀ ^ 3) := by
      have h1 : (K : ℝ) ^ 2 ≤ (k_hi * L) ^ 2 := pow_le_pow_left₀ hK_pos.le hK_le 2
      calc (K : ℝ) ^ 2 ≤ k_hi ^ 2 * L ^ 2 := by
            linarith only [h1, show (k_hi * L) ^ 2 = k_hi ^ 2 * L ^ 2 by ring]
        _ ≤ k_hi ^ 2 * (logN / M₀ ^ 3) := mul_le_mul_of_nonneg_left hL_sq_le (sq_nonneg k_hi)
    calc (12 * A_r ^ 2) * (K : ℝ) * Real.log (9 * A_r ^ 2 * (K : ℝ) ^ 4)
        ≤ (12 * A_r ^ 2) * (K : ℝ) * ((3 * A_r + 4) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = 12 * A_r ^ 2 * (3 * A_r + 4) * (K : ℝ) ^ 2 := by ring
      _ ≤ 12 * A_r ^ 2 * (3 * A_r + 4) * (k_hi ^ 2 * (logN / M₀ ^ 3)) :=
          mul_le_mul_of_nonneg_left hK_sq (by positivity)
      _ = (12 * A_r ^ 2 * (3 * A_r + 4) * k_hi ^ 2 / M₀ ^ 3) * logN := by ring
      _ ≤ ((c₁ * α / 4) * (a_X + a_Y)) * logN := mul_le_mul_of_nonneg_right hXY_slack hlogN_pos.le
      _ = (c₁ * α / 4) * ((a_X + a_Y) * logN) := by ring
      _ ≤ (c₁ * α / 4) * Real.log ((X : ℝ) * (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogXY_lo (by positivity)
  let γ_Δ : ℝ := α * k_hi * b_XY
  let Δ : ℝ := ((X : ℝ) * (Y : ℝ)) ^ (-α * (K : ℝ))
  have hγ_nn : 0 ≤ γ_Δ := by dsimp only [γ_Δ]; positivity
  have hΔ_ge : Real.exp (-γ_Δ * logt) ≤ Δ := by
    dsimp only [Δ]; rw [Real.rpow_def_of_pos (mul_pos hX_pos hY_pos)]
    refine Real.exp_le_exp.mpr ?_
    have hXY1 : (1 : ℝ) ≤ (X : ℝ) * (Y : ℝ) := by
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := Nat.one_le_cast.mpr hY1
      nlinarith only [hX_ge1, hY_ge1]
    have h1 : (K : ℝ) * Real.log ((X : ℝ) * (Y : ℝ)) ≤ (k_hi * L) * (b_XY * logN) :=
      mul_le_mul hK_le hXY_hi (Real.log_nonneg hXY1) (by positivity)
    have h2 : (k_hi * L) * (b_XY * logN) = k_hi * b_XY * logt := by
      rw [mul_comm b_XY logN, ← mul_assoc, mul_assoc k_hi L logN, hL_logN]; ring
    have h3 : α * ((K : ℝ) * Real.log ((X : ℝ) * (Y : ℝ))) ≤ γ_Δ * logt := by
      calc α * ((K : ℝ) * Real.log ((X : ℝ) * (Y : ℝ)))
          ≤ α * (k_hi * b_XY * logt) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hα.le
        _ = γ_Δ * logt := by dsimp only [γ_Δ]; ring
    linarith only [h3]
  have h1_exp : 4 ≤ ((1 - δ₁) * w₁ - 1 - γ_Δ) * logt := by
    have hpos : 0 < (1 - δ₁) * w₁ - 1 - γ_Δ := by
      by_contra hle; push Not at hle
      have : ((1 - δ₁) * w₁ - 1 - γ_Δ) * (logN_min / β) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hx₀_pos.le
      linarith only [this, h1_slack]
    exact h1_slack.trans (mul_le_mul_of_nonneg_left hlogt_min hpos.le)
  have h2_exp : 4 ≤ (a_X * w₁ - γ_Δ) * logt := by
    have hpos : 0 < a_X * w₁ - γ_Δ := by
      by_contra hle; push Not at hle
      have : (a_X * w₁ - γ_Δ) * (logN_min / β) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hx₀_pos.le
      linarith only [this, h2_slack]
    exact h2_slack.trans (mul_le_mul_of_nonneg_left hlogt_min hpos.le)
  have hlog_n_ge : logN ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr hn_lo.le)
  have ht_eq : |t| = Real.exp logt := (Real.exp_log ht_pos).symm
  let s : ℕ := 2 * K ^ 2 + (C_r * K) * K
  have hs1 : 1 ≤ s := by
    have hK2_pos : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega)
    dsimp only [s]; omega
  have hs_r : (s : ℝ) = A_r * (K : ℝ) ^ 2 := by dsimp only [s, A_r]; push_cast; ring
  have hgood : ∀ j ∈ J,
      ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
          ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) ≤
      Δ * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ ((j : ℕ) + 1)) := by
    intro j hj
    have hj_lo : w₁ * L ≤ ((j : ℕ) + 1 : ℝ) := (Finset.mem_filter.mp hj).2.1
    have hj_hi : ((j : ℕ) + 1 : ℝ) ≤ w₂ * L := (Finset.mem_filter.mp hj).2.2
    have hθj := hθ_good j hj_lo hj_hi
    have habs_θ : |θ j| = |t| / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
        ((D : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1) := by
      have hden_pos : (0 : ℝ) < 2 * π * (((j : ℕ) + 1 : ℕ) : ℝ) := by positivity
      have hdn_pos : (0 : ℝ) < (D : ℝ) / (n : ℝ) :=
        div_pos (Nat.cast_pos.mpr hD_pos) (Nat.cast_pos.mpr (by omega))
      rw [hθj, abs_neg, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos hden_pos, abs_of_pos hdn_pos]
    exact taylor_window_good_coord hn_lo ht_pos hD_pos hX1 hY1 hs1 (Nat.succ_pos _) j.isLt
      hδ₀1 hδ₁ hε_n ha_X ha_Y hw₁ hk_hi hη_q hM₀ hlogN_pos hlogt_pos hlogt_min hL_logN hL_ge1
      hL_sq_le hlogN_hi hlog_n_ge hn_log hD_lo hD_hi hK_le hs_r hX_lo hY_lo hY_le ht_eq hΔ_ge
      hγ_nn hrat_slack hlog_quad_deriv hlog_quad_base h1_exp h2_exp h3_slack h4_slack
      (by push_cast; exact hj_lo) (by push_cast; exact hj_hi) habs_θ
  have hweyl := norm_bilinearWeylSum_le_of_good_set_exp (C_r := C_r) (c₁ := c₁) (α := α)
    hK_ge2 hX1 hY1 hc₁ hα hCr θ J hJ_card hgood hXY_large
  refine hweyl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hK_sq_pos : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  have hK_sq_le : (K : ℝ) ^ 2 ≤ (k_hi * L) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
  have hlow : (a_X + a_Y) * logN / (k_hi * L) ^ 2 ≤
      Real.log ((X : ℝ) * (Y : ℝ)) / (K : ℝ) ^ 2 := by
    calc (a_X + a_Y) * logN / (k_hi * L) ^ 2
        ≤ (a_X + a_Y) * logN / (K : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hK_sq_pos hK_sq_le
      _ ≤ Real.log ((X : ℝ) * (Y : ℝ)) / (K : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hlogXY_lo hK_sq_pos.le
  have hN3_eq : (a_X + a_Y) * logN / (k_hi * L) ^ 2 =
      ((a_X + a_Y) / k_hi ^ 2) * (logN ^ 3 / logt ^ 2) := by
    dsimp only [L]; field_simp [hlogt_pos.ne', hlogN_pos.ne']
  have hmain : (c₁ * α * (a_X + a_Y) / (16 * A_r ^ 2 * k_hi ^ 2)) * (logN ^ 3 / logt ^ 2) ≤
      (c₁ * α / (16 * A_r ^ 2)) * (Real.log ((X : ℝ) * (Y : ℝ)) / (K : ℝ) ^ 2) := by
    calc (c₁ * α * (a_X + a_Y) / (16 * A_r ^ 2 * k_hi ^ 2)) * (logN ^ 3 / logt ^ 2)
        = (c₁ * α / (16 * A_r ^ 2)) * (((a_X + a_Y) / k_hi ^ 2) * (logN ^ 3 / logt ^ 2)) := by
          ring
      _ = (c₁ * α / (16 * A_r ^ 2)) * ((a_X + a_Y) * logN / (k_hi * L) ^ 2) := by rw [hN3_eq]
      _ ≤ (c₁ * α / (16 * A_r ^ 2)) * (Real.log ((X : ℝ) * (Y : ℝ)) / (K : ℝ) ^ 2) := by gcongr
  have h1 : -(c₁ * α / (16 * A_r ^ 2)) * Real.log ((X : ℝ) * (Y : ℝ)) / (K : ℝ) ^ 2 =
      -((c₁ * α / (16 * A_r ^ 2)) * (Real.log ((X : ℝ) * (Y : ℝ)) / (K : ℝ) ^ 2)) := by ring
  have h2 : -(c₁ * α * (a_X + a_Y) / (16 * A_r ^ 2 * k_hi ^ 2)) * logN ^ 3 / logt ^ 2 =
      -((c₁ * α * (a_X + a_Y) / (16 * A_r ^ 2 * k_hi ^ 2)) * (logN ^ 3 / logt ^ 2)) := by ring
  rw [h1, h2]; exact neg_le_neg hmain

/-- Parameterized bilinear shift-size and Taylor-remainder bounds for step `D * X * Y`:
when `log N ≤ β * log |t|`, `log D ≤ δ₁ * log N`, `X ≤ exp (b_X * log N)`, `Y ≤ exp (b_Y * log N)`,
`k_lo * (log |t| / log N) ≤ K`, `c₀ * β ^ 2 ≤ 1 - (δ₁ + b_X + b_Y)`, and
`1 + c₀ * β ^ 3 ≤ k_lo * (1 - (δ₁ + b_X + b_Y))`, both `2 * D * X * Y ≤ 2 * N * exp (-E_save)`
and `|t| * N * (D * X * Y / N) ^ (K + 1) ≤ N * exp (-E_save)` hold with
`E_save = c₀ * (log N) ^ 3 / (log |t|) ^ 2`. -/
theorem taylor_shift_and_remainder_le
    {D K X Y N : ℕ} {t β δ₁ b_X b_Y k_lo c₀ : ℝ}
    (hN : 1 ≤ N) (ht_pos : 0 < |t|) (hD_pos : 1 ≤ D)
    (hlogN_pos : 0 < Real.log (N : ℝ)) (hβ : 0 < β) (hk_lo : 0 < k_lo) (hc₀ : 0 ≤ c₀)
    (hlogN_hi : Real.log (N : ℝ) ≤ β * Real.log |t|)
    (hD_hi : Real.log (D : ℝ) ≤ δ₁ * Real.log (N : ℝ))
    (hK_ge : k_lo * (Real.log |t| / Real.log (N : ℝ)) ≤ (K : ℝ))
    (hX_le : (X : ℝ) ≤ Real.exp (b_X * Real.log (N : ℝ)))
    (hY_le : (Y : ℝ) ≤ Real.exp (b_Y * Real.log (N : ℝ)))
    (hc₀_le : c₀ * β ^ 2 ≤ 1 - (δ₁ + b_X + b_Y))
    (hrem : 1 + c₀ * β ^ 3 ≤ k_lo * (1 - (δ₁ + b_X + b_Y))) :
    let E_save : ℝ := c₀ * (Real.log (N : ℝ)) ^ 3 / (Real.log |t|) ^ 2
    2 * ((D * X * Y : ℕ) : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-E_save) ∧
      |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
        (N : ℝ) * Real.exp (-E_save) := by
  intro E_save
  let logN : ℝ := Real.log (N : ℝ)
  let logt : ℝ := Real.log |t|
  let ρ : ℝ := 1 - (δ₁ + b_X + b_Y)
  have hlogt_pos : 0 < logt :=
    lt_of_lt_of_le (div_pos hlogN_pos hβ) ((div_le_iff₀ hβ).mpr (by linarith only [hlogN_hi]))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hρ_pos : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hrem) hk_lo.le
  have hD_le : (D : ℝ) ≤ Real.exp (δ₁ * logN) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr hD_pos)]; exact Real.exp_le_exp.mpr hD_hi
  have hratio_le : ((D * X * Y : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (-ρ * logN) := by
    have hnum : ((D * X * Y : ℕ) : ℝ) ≤ Real.exp ((δ₁ + b_X + b_Y) * logN) := by
      push_cast
      calc (D : ℝ) * (X : ℝ) * (Y : ℝ)
          ≤ Real.exp (δ₁ * logN) * Real.exp (b_X * logN) * Real.exp (b_Y * logN) := by gcongr
        _ = Real.exp ((δ₁ + b_X + b_Y) * logN) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hN_eq : (N : ℝ) = Real.exp logN := (Real.exp_log hN_pos).symm
    calc ((D * X * Y : ℕ) : ℝ) / (N : ℝ)
        ≤ Real.exp ((δ₁ + b_X + b_Y) * logN) / Real.exp logN := by
          rw [← hN_eq]; exact div_le_div_of_nonneg_right hnum hN_pos.le
      _ = Real.exp (-ρ * logN) := by rw [← Real.exp_sub]; dsimp only [ρ]; congr 1; ring
  have hE_le_N : E_save ≤ ρ * logN := by
    have h1 : logN ^ 2 ≤ (β * logt) ^ 2 := pow_le_pow_left₀ hlogN_pos.le hlogN_hi 2
    have h2 : logN ^ 3 / logt ^ 2 ≤ β ^ 2 * logN := by
      rw [div_le_iff₀ (pow_pos hlogt_pos 2)]; nlinarith only [h1, hlogN_pos]
    calc E_save = c₀ * (logN ^ 3 / logt ^ 2) := by dsimp only [E_save]; ring
      _ ≤ (c₀ * β ^ 2) * logN := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc₀
      _ ≤ ρ * logN := mul_le_mul_of_nonneg_right hc₀_le hlogN_pos.le
  have hbd : 2 * ((D * X * Y : ℕ) : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-E_save) := by
    have h1 : ((D * X * Y : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-ρ * logN) := by
      linarith only [(div_le_iff₀ hN_pos).mp hratio_le]
    have h2 : (N : ℝ) * Real.exp (-ρ * logN) ≤ (N : ℝ) * Real.exp (-E_save) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hE_le_N])) hN_pos.le
    linarith only [h1, h2]
  have htay : |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
      (N : ℝ) * Real.exp (-E_save) := by
    have ht_eq : |t| = Real.exp logt := (Real.exp_log ht_pos).symm
    have hK_logN : k_lo * logt ≤ ((K + 1 : ℕ) : ℝ) * logN := by
      have hK1 : k_lo * (logt / logN) ≤ ((K + 1 : ℕ) : ℝ) := by
        push_cast; linarith only [hK_ge]
      have hmul := mul_le_mul_of_nonneg_right hK1 hlogN_pos.le
      rwa [mul_assoc, div_mul_cancel₀ logt hlogN_pos.ne'] at hmul
    have hpow_le : (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
        Real.exp (-(k_lo * ρ) * logt) := by
      calc _ ≤ (Real.exp (-ρ * logN)) ^ (K + 1) := pow_le_pow_left₀ (by positivity) hratio_le _
        _ = Real.exp (((K + 1 : ℕ) : ℝ) * (-ρ * logN)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp (-(k_lo * ρ) * logt) :=
            Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hK_logN hρ_pos.le])
    have hE_le_t : E_save ≤ (c₀ * β ^ 3) * logt := by
      have h1 : logN ^ 3 ≤ (β * logt) ^ 3 := pow_le_pow_left₀ hlogN_pos.le hlogN_hi 3
      have h2 : logN ^ 3 / logt ^ 2 ≤ β ^ 3 * logt := by
        rw [div_le_iff₀ (pow_pos hlogt_pos 2)]; nlinarith only [h1]
      calc E_save = c₀ * (logN ^ 3 / logt ^ 2) := by dsimp only [E_save]; ring
        _ ≤ (c₀ * β ^ 3) * logt := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc₀
    have hrem_t : (1 - k_lo * ρ) * logt ≤ -E_save := by nlinarith only [hrem, hlogt_pos, hE_le_t]
    have hprod : |t| * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤ Real.exp (-E_save) := by
      rw [ht_eq]
      calc Real.exp logt * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)
          ≤ Real.exp logt * Real.exp (-(k_lo * ρ) * logt) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
        _ ≤ Real.exp (-E_save) := by
            rw [← Real.exp_add]
            have hadd : logt + -(k_lo * ρ) * logt = (1 - k_lo * ρ) * logt := by ring
            exact Real.exp_le_exp.mpr (by linarith only [hrem_t, hadd])
    calc |t| * (N : ℝ) * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)
        = (N : ℝ) * (|t| * (((D * X * Y : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)) := by ring
      _ ≤ (N : ℝ) * Real.exp (-E_save) := mul_le_mul_of_nonneg_left hprod hN_pos.le
  exact ⟨hbd, htay⟩

/-! ### Section 3: Uniform Prime-Power Character Sum Bound -/

/-- Rational-approximation error for a Postnikov phase in the prime-power window. -/
private lemma primePow_rat_approx
    {p κ X N n s m qj b n₀ : ℕ} {t logq logN logZ L θj : ℝ}
    (hp : p.Prime) (hn₀ : 50 ≤ n₀) (hN : 1 ≤ N) (hn_gt : N < n) (hX1 : 1 ≤ X)
    (hs1 : 1 ≤ s) (hm1 : 1 ≤ m) (hqj1 : 1 ≤ qj) (hlogq_pos : 0 < logq) (hlogZ_pos : 0 < logZ)
    (hlogN_eq : logN = Real.log (N : ℝ))
    (hlogZ_le_N : logZ ≤ logN) (hlogZ_le_q : logZ ≤ (3 / 5 : ℝ) * logq)
    (hL_logZ : L * logZ = logq) (h12s_le : 12 * (s : ℝ) ≤ Real.exp logZ)
    (hX_le : (X : ℝ) ≤ Real.exp (logZ / 4))
    (hpκ_200 : ((p ^ κ : ℕ) : ℝ) ≤ Real.exp (logZ / 200))
    (hqj_le_exp : (qj : ℝ) ≤ Real.exp logq)
    (ht_exp : |t| ≤ Real.exp (((n₀ : ℝ) - 50) * logq))
    (hm_lo : 2 * (n₀ : ℝ) * L ≤ (m : ℝ))
    (hdiff_eq : θj - ((b : ℤ) : ℝ) / (qj : ℝ) =
      -((-1 : ℝ) ^ (m - 1) * t / (2 * π * (m : ℝ)) * (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ m)) :
    |θj - ((b : ℤ) : ℝ) / (qj : ℝ)| ≤
      1 / (4 * (qj : ℝ) * (2 * ((s * X ^ m : ℕ) : ℝ) + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : (0 : ℝ) < 2 * π * (m : ℝ) := by positivity
  have hpn_pos : (0 : ℝ) < ((p ^ κ : ℕ) : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (pow_pos hp.pos κ)) (Nat.cast_pos.mpr (by omega))
  rw [hdiff_eq, abs_neg, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_pow, abs_of_pos hden_pos, abs_of_pos hpn_pos]
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * π * (m : ℝ) :=
    by have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1; nlinarith only [Real.pi_gt_three, h1]
  have h1 : |t| / (2 * π * (m : ℝ)) ≤ |t| := div_le_self (abs_nonneg t) h2pi_ge1
  have h2 : (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ m ≤ (((p ^ κ : ℕ) : ℝ) / (N : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hN_pos (Nat.cast_le.mpr hn_gt.le)) m
  have hV_le : 2 * ((s * X ^ m : ℕ) : ℝ) + 1 ≤ 3 * (s : ℝ) * (X : ℝ) ^ m := by
    have hge1 : (1 : ℝ) ≤ ((s * X ^ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hs1 (pow_pos hX1 m)
    push_cast at hge1 ⊢; linarith only [hge1]
  suffices hprod : |t| * (((p ^ κ : ℕ) : ℝ) / (N : ℝ)) ^ m *
      (12 * (qj : ℝ) * (s : ℝ) * (X : ℝ) ^ m) ≤ 1 by
    have hqj_pos : (0 : ℝ) < (qj : ℝ) := Nat.cast_pos.mpr hqj1
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ |t| * (((p ^ κ : ℕ) : ℝ) / (N : ℝ)) ^ m *
            (4 * (qj : ℝ) * (3 * (s : ℝ) * (X : ℝ) ^ m)) := by gcongr
      _ = |t| * (((p ^ κ : ℕ) : ℝ) / (N : ℝ)) ^ m *
            (12 * (qj : ℝ) * (s : ℝ) * (X : ℝ) ^ m) := by ring
      _ ≤ 1 := hprod
  have hbase_le : ((p ^ κ : ℕ) : ℝ) * (X : ℝ) / (N : ℝ) ≤
      Real.exp (-(149 / 200 : ℝ) * logZ) := by
    have hN_eq : (N : ℝ) = Real.exp logN := by rw [hlogN_eq, Real.exp_log hN_pos]
    calc ((p ^ κ : ℕ) : ℝ) * (X : ℝ) / (N : ℝ)
        ≤ (Real.exp (logZ / 200) * Real.exp (logZ / 4)) / Real.exp logN := by rw [← hN_eq]; gcongr
      _ ≤ Real.exp (-(149 / 200 : ℝ) * logZ) := by
          rw [← Real.exp_add, ← Real.exp_sub]
          exact Real.exp_le_exp.mpr (by linarith only [hlogZ_le_N, hlogZ_pos])
  have hpow_j : (((p ^ κ : ℕ) : ℝ) * (X : ℝ) / (N : ℝ)) ^ m ≤
      Real.exp (-(149 / 100 : ℝ) * (n₀ : ℝ) * logq) := by
    have hm_logZ : 2 * (n₀ : ℝ) * logq ≤ (m : ℝ) * logZ := by
      calc 2 * (n₀ : ℝ) * logq = (2 * (n₀ : ℝ) * L) * logZ := by rw [← hL_logZ]; ring
        _ ≤ (m : ℝ) * logZ := mul_le_mul_of_nonneg_right hm_lo hlogZ_pos.le
    calc _ ≤ (Real.exp (-(149 / 200 : ℝ) * logZ)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase_le m
      _ ≤ Real.exp (-(149 / 100 : ℝ) * (n₀ : ℝ) * logq) := by
          rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by nlinarith only [hm_logZ])
  have hn₀_50 : (50 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn₀
  rw [show |t| * (((p ^ κ : ℕ) : ℝ) / (N : ℝ)) ^ m * (12 * (qj : ℝ) * (s : ℝ) * (X : ℝ) ^ m) =
    |t| * (qj : ℝ) * (12 * (s : ℝ)) * (((p ^ κ : ℕ) : ℝ) * (X : ℝ) / (N : ℝ)) ^ m by
    rw [mul_div_right_comm, mul_pow]; ring]
  calc _ ≤ Real.exp (((n₀ : ℝ) - 50) * logq) * Real.exp logq * Real.exp logZ *
          Real.exp (-(149 / 100 : ℝ) * (n₀ : ℝ) * logq) := by gcongr
    _ ≤ Real.exp 0 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [hlogZ_le_q, hlogq_pos, hn₀_50])
    _ = 1 := Real.exp_zero

/-- Single-coordinate rational-approximation saving for a Postnikov phase `θ j` in the
window `2 * n₀ * L ≤ j + 1 ≤ 3 * n₀ * L`. -/
private lemma primePow_good_coord
    {p γ κ X N n A s m n₀ : ℕ} {t logq logN logZ L θj Δ : ℝ}
    (hp : p.Prime) (hn₀ : 50 ≤ n₀) (hndvdA : ¬ (p ∣ A)) (hcop_n : IsCoprime (n : ℤ) (p : ℤ))
    (hN : 1 ≤ N) (hn_gt : N < n) (hX1 : 1 ≤ X) (hs1 : 1 ≤ s) (hm1 : 1 ≤ m)
    (hlogp_pos : 0 < Real.log (p : ℝ)) (hlogq_eq : logq = (γ : ℝ) * Real.log (p : ℝ))
    (hlogq_ge : (6 * 10 ^ 16 : ℝ) ≤ logq) (hlogN_eq : logN = Real.log (N : ℝ))
    (hlogZ_le_N : logZ ≤ logN) (hlogZ_le_q : logZ ≤ (3 / 5 : ℝ) * logq)
    (hlogZ_pos : 0 < logZ) (hL_logZ : L * logZ = logq) (h12s_le : 12 * (s : ℝ) ≤ Real.exp logZ)
    (hκ_logp_le : (κ : ℝ) * Real.log (p : ℝ) ≤ logZ / (4 * (n₀ : ℝ)))
    (hpκ_200 : ((p ^ κ : ℕ) : ℝ) ≤ Real.exp (logZ / 200))
    (hX_le : (X : ℝ) ≤ Real.exp (logZ / 4)) (hlogX_lo : (49 / 200 : ℝ) * logZ ≤ Real.log (X : ℝ))
    (hΔ_ge : Real.exp (-(1 / 7 : ℝ) * logq) ≤ Δ)
    (ht_exp : |t| ≤ Real.exp (((n₀ : ℝ) - 50) * logq))
    (hm_lo : 2 * (n₀ : ℝ) * L ≤ (m : ℝ)) (hm_hi : (m : ℝ) ≤ 3 * (n₀ : ℝ) * L)
    (hθj : θj = postnikovPhaseCoeff p κ γ A (n : ℤ) (m - 1) -
      (-1 : ℝ) ^ (m - 1) * t / (2 * π * (m : ℝ)) * (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ m) :
    ∑ u ∈ Finset.Icc (-((s * X ^ m : ℕ) : ℤ)) ((s * X ^ m : ℕ) : ℤ),
      minInvDist (2 * ((s * X ^ m : ℕ) : ℝ) + 1) (θj * (u : ℝ)) ≤
    Δ * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (X : ℝ)) ^ m) := by
  have hlogq_pos : 0 < logq := by linarith only [hlogq_ge]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hn₀_50 : (50 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith only [hn₀_50]
  have hγ_pos : 1 ≤ γ := by
    by_contra h0; push Not at h0
    have hγ0 : γ = 0 := by omega
    rw [hγ0, Nat.cast_zero, zero_mul] at hlogq_eq; linarith only [hlogq_ge, hlogq_eq]
  have hκm_le : (κ : ℝ) * (m : ℝ) ≤ (3 / 4 : ℝ) * (γ : ℝ) := by
    have h1 := mul_le_mul hκ_logp_le hm_hi (by positivity) (by positivity)
    have h2 : (logZ / (4 * (n₀ : ℝ))) * (3 * (n₀ : ℝ) * L) =
        (3 / 4 : ℝ) * ((γ : ℝ) * Real.log (p : ℝ)) := by
      rw [← hlogq_eq, ← hL_logZ]; field_simp [hn₀_pos.ne']
    exact le_of_mul_le_mul_right (by linarith only [h1, h2]) hlogp_pos
  have hκm_nat : 4 * (κ * m) ≤ 3 * γ := by
    exact_mod_cast (by linarith only [hκm_le] : (4 : ℝ) * ((κ : ℝ) * (m : ℝ)) ≤ 3 * (γ : ℝ))
  have hκm_split : κ * m = κ * (m - 1) + κ := by
    calc κ * m = κ * ((m - 1) + 1) := by congr 1; omega
      _ = κ * (m - 1) + κ := by ring
  have hdeg : κ * (m - 1) - (m - 1 + 1).factorization p < γ - κ := by omega
  obtain ⟨b, _he_pos, hcop_b, hcoeff_eq⟩ :=
    postnikovPhaseCoeff_eq_div_prime_pow (p := p) (κ := κ) (γ := γ) (A := A) (j := m - 1)
      (a := (n : ℤ)) hp hndvdA hcop_n hdeg
  let e : ℕ := (γ - κ) - (κ * (m - 1) - (m - 1 + 1).factorization p)
  let qj : ℕ := p ^ e
  have hqj1 : 1 ≤ qj := Nat.one_le_pow e p hp.pos
  have hqj_pos : (0 : ℝ) < (qj : ℝ) := Nat.cast_pos.mpr hqj1
  have he_le_γ : e ≤ γ := by dsimp only [e]; omega
  have he_ge : γ ≤ 4 * e := by dsimp only [e]; omega
  have hlog_qj_le : Real.log (qj : ℝ) ≤ logq := by
    dsimp only [qj]; rw [Nat.cast_pow, Real.log_pow, hlogq_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he_le_γ) hlogp_pos.le
  have hlog_qj_ge : (1 / 4 : ℝ) * logq ≤ Real.log (qj : ℝ) := by
    dsimp only [qj]; rw [Nat.cast_pow, Real.log_pow, hlogq_eq]
    have : (γ : ℝ) ≤ 4 * (e : ℝ) := by exact_mod_cast he_ge
    nlinarith only [this, hlogp_pos]
  have hqj_le_exp : (qj : ℝ) ≤ Real.exp logq := by
    rw [← Real.exp_log hqj_pos]; exact Real.exp_le_exp.mpr hlog_qj_le
  have hqj_ge_exp : Real.exp ((1 / 4 : ℝ) * logq) ≤ (qj : ℝ) := by
    rw [← Real.exp_log hqj_pos]; exact Real.exp_le_exp.mpr hlog_qj_ge
  have hcop_int : Int.gcd (b : ℤ) (qj : ℤ) = 1 := by
    simpa only [Int.gcd_natCast_natCast] using hcop_b
  have happrox : |θj - ((b : ℤ) : ℝ) / (qj : ℝ)| ≤
      1 / (4 * (qj : ℝ) * (2 * ((s * X ^ m : ℕ) : ℝ) + 1)) :=
    primePow_rat_approx hp hn₀ hN hn_gt hX1 hs1 hm1 hqj1 hlogq_pos hlogZ_pos hlogN_eq hlogZ_le_N
      hlogZ_le_q hL_logZ h12s_le hX_le hpκ_200 hqj_le_exp ht_exp hm_lo
      (by rw [hθj, hcoeff_eq, Int.cast_natCast]; ring)
  have hXj_ge : Real.exp (24 * logq) ≤ (X : ℝ) ^ m := by
    rw [← Real.exp_log (pow_pos hX_pos m), Real.log_pow]
    have h1 := mul_le_mul hm_lo hlogX_lo (by linarith only [hlogZ_pos]) (by positivity)
    have h2 : (2 * (n₀ : ℝ) * L) * ((49 / 200 : ℝ) * logZ) = (49 / 100 : ℝ) * (n₀ : ℝ) * logq := by
      rw [mul_comm (49 / 200 : ℝ) logZ, ← mul_assoc, mul_assoc (2 * (n₀ : ℝ)) L logZ, hL_logZ]; ring
    exact Real.exp_le_exp.mpr (by nlinarith only [h1, h2, hn₀_50, hlogq_pos])
  have h4log_le : 4 * (1 + Real.log (qj : ℝ)) ≤ Real.exp (2 * logq) :=
    (by nlinarith only [hlog_qj_le, hlogq_ge] : 4 * (1 + Real.log (qj : ℝ)) ≤
      (2 * logq) ^ 2 / 4).trans (sq_div_four_le_exp (by linarith only [hlogq_pos]))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  refine sum_minInvDist_le_saving_of_rat_approx (j := j) hs1 hX1 hX1 hqj1 hcop_int happrox
    ?_ ?_ ?_ ?_
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ hqj_pos]
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ Real.exp ((1 / 4 : ℝ) * logq - (1 / 7 : ℝ) * logq) := (two_pow_le_exp_nat 3).trans
          (Real.exp_le_exp.mpr (by push_cast; linarith only [hlogq_ge]))
      _ = Real.exp (-(1 / 7 : ℝ) * logq) * Real.exp ((1 / 4 : ℝ) * logq) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 7 : ℝ) * logq) * (qj : ℝ) := by gcongr
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ (pow_pos hX_pos (j + 1))]
    calc (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ Real.exp (24 * logq - (1 / 7 : ℝ) * logq) := (two_pow_le_exp_nat 4).trans
          (Real.exp_le_exp.mpr (by push_cast; linarith only [hlogq_ge]))
      _ = Real.exp (-(1 / 7 : ℝ) * logq) * Real.exp (24 * logq) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 7 : ℝ) * logq) * (X : ℝ) ^ (j + 1) := by gcongr
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ (pow_pos hX_pos (j + 1))]
    have hlog_nn : 0 ≤ Real.log (qj : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hqj1)
    calc 2 * (1 + Real.log (qj : ℝ)) ≤ 4 * (1 + Real.log (qj : ℝ)) := by linarith only [hlog_nn]
      _ ≤ Real.exp (24 * logq - (1 / 7 : ℝ) * logq) :=
          h4log_le.trans (Real.exp_le_exp.mpr (by linarith only [hlogq_pos]))
      _ = Real.exp (-(1 / 7 : ℝ) * logq) * Real.exp (24 * logq) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 7 : ℝ) * logq) * (X : ℝ) ^ (j + 1) := by gcongr
  · refine le_trans ?_ hΔ_ge; rw [div_le_iff₀ (pow_pos (mul_pos hX_pos hX_pos) (j + 1))]
    have hXXj : Real.exp (48 * logq) ≤ ((X : ℝ) * (X : ℝ)) ^ (j + 1) := by
      rw [mul_pow, show (48 : ℝ) * logq = 24 * logq + 24 * logq by ring, Real.exp_add]
      exact mul_le_mul hXj_ge hXj_ge (Real.exp_pos _).le (pow_nonneg hX_pos.le (j + 1))
    have hlog_nn : 0 ≤ Real.log (qj : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hqj1)
    calc 4 * (qj : ℝ) * (1 + Real.log (qj : ℝ))
        = (qj : ℝ) * (4 * (1 + Real.log (qj : ℝ))) := by ring
      _ ≤ Real.exp logq * Real.exp (2 * logq) :=
          mul_le_mul hqj_le_exp h4log_le (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp (-(1 / 7 : ℝ) * logq) * Real.exp (48 * logq) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hlogq_pos])
      _ ≤ Real.exp (-(1 / 7 : ℝ) * logq) * ((X : ℝ) * (X : ℝ)) ^ (j + 1) := by gcongr

/-- **Uniform Postnikov–Korobov prime-power character sum bound**:
for any prime `p` and exponents `A ≥ 0`, `B > 0`, there exist `γ₀ ≥ 2` and positive constants
`C₁, C₂, c₀` such that for all `γ ≥ γ₀`, primitive `χ : _root_.DirichletCharacter ℂ (p ^ γ)`,
`|t| ≤ (p ^ γ) ^ A`, and `exp (C₁ * (log (p ^ γ)) ^ (2 / 3)) ≤ N ≤ (p ^ γ) ^ B` with
`N < M ≤ 2 * N`,
`‖∑ n ∈ Icc (N + 1) M, χ n * n^(-I * t)‖ ≤ C₂ * N * exp (-c₀ * (log N)^3 / (log (p ^ γ))^2)`. -/
theorem exists_norm_sum_mul_cpow_neg_I_le_postnikov_primePow {p : ℕ} (hp : p.Prime)
    {A B : ℝ} (_hA : 0 ≤ A) (_hB : 0 < B) :
    ∃ γ₀ : ℕ, 2 ≤ γ₀ ∧ ∃ C₁ C₂ c₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₀ ∧
      ∀ (γ : ℕ), γ₀ ≤ γ →
        ∀ (χ : _root_.DirichletCharacter ℂ (p ^ γ)), χ.IsPrimitive →
          ∀ (t : ℝ) (N M : ℕ),
            |t| ≤ ((p ^ γ : ℕ) : ℝ) ^ A →
            Real.exp (C₁ * (Real.log ((p ^ γ : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) ≤ (N : ℝ) →
            (N : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) ^ B →
            N < M → M ≤ 2 * N →
              ‖∑ n ∈ Finset.Icc (N + 1) M, χ n * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
                C₂ * (N : ℝ) *
                  Real.exp (-c₀ * (Real.log (N : ℝ)) ^ 3 /
                    (Real.log ((p ^ γ : ℕ) : ℝ)) ^ 2) := by
  let n₀ : ℕ := Nat.ceil A + 50
  have hn₀_50 : 50 ≤ n₀ := by omega
  have hn₀_1 : 1 ≤ n₀ := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_1
  have hn₀_50r : (50 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn₀_50
  have hA_le : A ≤ (n₀ : ℝ) - 50 := by
    have hceil : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    have hdef : (n₀ : ℝ) = (Nat.ceil A : ℝ) + 50 := by dsimp only [n₀]; push_cast; ring
    linarith only [hceil, hdef]
  let C₁ : ℝ := (10 ^ 5 : ℝ) * (n₀ : ℝ) ^ 3
  let R_B : ℝ := max 1 (5 * B / 3)
  let A_r : ℝ := ((2 + 300 * n₀ : ℕ) : ℝ)
  let c_Z : ℝ := (49 / 100 : ℝ) / (2400 * (n₀ : ℝ) * A_r ^ 2 * (5 * (n₀ : ℝ) + 1) ^ 2)
  let c₀ : ℝ := c_Z / R_B ^ 3
  have hA_r_pos : 0 < A_r := by dsimp only [A_r]; positivity
  have hRB_ge1 : 1 ≤ R_B := le_max_left _ _
  have hRB_pos : 0 < R_B := by linarith only [hRB_ge1]
  have hcZ_pos : 0 < c_Z := by dsimp only [c_Z]; positivity
  have hc₀_pos : 0 < c₀ := div_pos hcZ_pos (pow_pos hRB_pos 3)
  have hγ₀_ge2 : 2 ≤ 4 * p ^ 2 + 10 ^ 17 * n₀ ^ 9 := by
    have : 1 ≤ n₀ ^ 9 := Nat.one_le_pow 9 n₀ hn₀_1; omega
  refine ⟨4 * p ^ 2 + 10 ^ 17 * n₀ ^ 9, hγ₀_ge2, C₁, 4, c₀,
    by dsimp only [C₁]; positivity, by norm_num, hc₀_pos, ?_⟩
  intro γ hγ χ hprim t N M ht hN_lo hN_hi _hNM hM2N
  have hq_pos : (0 : ℝ) < ((p ^ γ : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos γ)
  have hq_ge1 : (1 : ℝ) ≤ ((p ^ γ : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_pow γ p hp.pos)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  let logq : ℝ := Real.log ((p ^ γ : ℕ) : ℝ)
  have hlogq_eq : logq = (γ : ℝ) * Real.log (p : ℝ) := by
    dsimp only [logq]; rw [Nat.cast_pow, Real.log_pow]
  obtain ⟨hlogq_n₀, hC1_le_35, hC1_ge_max⟩ := primePow_log_lower_bounds hp hn₀_1 hγ
  have hlogq_ge : (6 * 10 ^ 16 : ℝ) ≤ logq := by
    have h1 : (1 : ℝ) ≤ (n₀ : ℝ) ^ 9 := one_le_pow₀ (by linarith only [hn₀_50r])
    nlinarith only [h1, hlogq_n₀]
  have hlogq_pos : 0 < logq := by linarith only [hlogq_ge]
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_lo
  have hN_pos : 1 ≤ N := Nat.cast_pos.mp hN_pos_r
  let logN : ℝ := Real.log (N : ℝ)
  have hlogN_lo : C₁ * logq ^ (2 / 3 : ℝ) ≤ logN := by
    calc C₁ * logq ^ (2 / 3 : ℝ)
        = Real.log (Real.exp (C₁ * logq ^ (2 / 3 : ℝ))) := (Real.log_exp _).symm
      _ ≤ logN := Real.log_le_log (Real.exp_pos _) hN_lo
  have hlogN_hi : logN ≤ B * logq := by
    calc logN ≤ Real.log (((p ^ γ : ℕ) : ℝ) ^ B) := Real.log_le_log hN_pos_r hN_hi
      _ = B * logq := Real.log_rpow hq_pos B
  let logZ : ℝ := min logN ((3 / 5 : ℝ) * logq)
  have hlogZ_lo : C₁ * logq ^ (2 / 3 : ℝ) ≤ logZ := le_min hlogN_lo hC1_le_35
  have hlogZ_le_N : logZ ≤ logN := min_le_left _ _
  have hlogZ_le_q : logZ ≤ (3 / 5 : ℝ) * logq := min_le_right _ _
  have hlogZ_ge_max : C₁ * max 1 (Real.log (p : ℝ)) ≤ logZ := hC1_ge_max.trans hlogZ_lo
  have hlogZ_ge_p : C₁ * Real.log (p : ℝ) ≤ logZ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by dsimp only [C₁]; positivity)).trans
      hlogZ_ge_max
  have hC1_ge_1e5 : (10 ^ 5 : ℝ) * 50 ^ 3 ≤ C₁ := by
    have : (50 : ℝ) ^ 3 ≤ (n₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn₀_50r 3
    dsimp only [C₁]; linarith only [this]
  have hlogZ_ge_C1 : C₁ ≤ logZ := by
    have h1 := (mul_le_mul_of_nonneg_left (le_max_left 1 (Real.log (p : ℝ)))
      (by dsimp only [C₁]; positivity)).trans hlogZ_ge_max
    linarith only [h1]
  have hlogZ_pos : 0 < logZ := by linarith only [hC1_ge_1e5, hlogZ_ge_C1]
  have hlogN_nn : 0 ≤ logN := by linarith only [hlogZ_pos, hlogZ_le_N]
  have hlogN_le_RB : logN ≤ R_B * logZ := by
    rcases le_total logN ((3 / 5 : ℝ) * logq) with h | h
    · dsimp only [logZ]; rw [min_eq_left h]; exact le_mul_of_one_le_left hlogN_nn hRB_ge1
    · have hz : logZ = (3 / 5 : ℝ) * logq := min_eq_right h
      calc logN ≤ (5 * B / 3) * logZ := by rw [hz]; linarith only [hlogN_hi]
        _ ≤ R_B * logZ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogZ_pos.le
  have hcube_Z : C₁ ^ 3 * logq ^ 2 ≤ logZ ^ 3 :=
    cube_le_of_rpow_two_thirds_le (by dsimp only [C₁]; positivity) hlogq_pos hlogZ_lo
  let L : ℝ := logq / logZ
  have hL_ge : (5 / 3 : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlogZ_pos]; linarith only [hlogZ_le_q]
  have hL_logZ : L * logZ = logq := div_mul_cancel₀ logq hlogZ_pos.ne'
  have hL_sq_le : L ^ 2 ≤ logZ / ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9) := by
    have hC1_3 : C₁ ^ 3 = (10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9 := by dsimp only [C₁]; ring
    dsimp only [L]; rw [div_pow, div_le_div_iff₀ (pow_pos hlogZ_pos 2) (by positivity)]
    linarith only [hcube_Z, hC1_3]
  have h1e5 : (10 ^ 5 : ℝ) = 100000 := by norm_num
  let κ : ℕ := Nat.floor (logZ / (4 * (n₀ : ℝ) * Real.log (p : ℝ)))
  have hκ_ge2 : 2 ≤ κ := by
    have h1 : (2 : ℝ) ≤ logZ / (4 * (n₀ : ℝ) * Real.log (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h13 : (n₀ : ℝ) ≤ (n₀ : ℝ) ^ 3 :=
        le_self_pow₀ (by linarith only [hn₀_50r]) (by norm_num)
      have h2 : 8 * (n₀ : ℝ) ≤ C₁ := by dsimp only [C₁]; nlinarith only [h13, h1e5, hn₀_50r]
      linarith only [mul_le_mul_of_nonneg_right h2 hlogp_pos.le, hlogZ_ge_p]
    exact Nat.le_floor h1
  have hκ_logp_le : (κ : ℝ) * Real.log (p : ℝ) ≤ logZ / (4 * (n₀ : ℝ)) :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hlogp_pos.le).trans_eq
      (by field_simp [hlogp_pos.ne', hn₀_pos.ne'])
  have hκ_logp_ge : logZ / (4 * (n₀ : ℝ) + 1) ≤ (κ : ℝ) * Real.log (p : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right
      (by linarith only [Nat.lt_floor_add_one (logZ / (4 * (n₀ : ℝ) * Real.log (p : ℝ)))] :
        logZ / (4 * (n₀ : ℝ) * Real.log (p : ℝ)) - 1 < (κ : ℝ)) hlogp_pos
    rw [show (logZ / (4 * (n₀ : ℝ) * Real.log (p : ℝ)) - 1) * Real.log (p : ℝ) =
      logZ / (4 * (n₀ : ℝ)) - Real.log (p : ℝ) by field_simp [hlogp_pos.ne', hn₀_pos.ne']] at h1
    have h4 : Real.log (p : ℝ) ≤ logZ / (4 * (n₀ : ℝ)) - logZ / (4 * (n₀ : ℝ) + 1) := by
      rw [show logZ / (4 * (n₀ : ℝ)) - logZ / (4 * (n₀ : ℝ) + 1) =
        logZ / (4 * (n₀ : ℝ) * (4 * (n₀ : ℝ) + 1)) by field_simp [hn₀_pos.ne']; ring,
        le_div_iff₀ (by positivity)]
      have hn23 : (n₀ : ℝ) ^ 2 ≤ (n₀ : ℝ) ^ 3 := by nlinarith only [hn₀_50r]
      have h5 : 4 * (n₀ : ℝ) * (4 * (n₀ : ℝ) + 1) ≤ C₁ := by
        dsimp only [C₁]; rw [h1e5]; nlinarith only [hn₀_50r, hn23]
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right h5 hlogp_pos.le).trans hlogZ_ge_p
    linarith only [h1, h4]
  have hκγ : κ < γ := by
    have h200 : (200 : ℝ) ≤ 4 * (n₀ : ℝ) := by linarith only [hn₀_50r]
    have : (κ : ℝ) * Real.log (p : ℝ) < (γ : ℝ) * Real.log (p : ℝ) := by
      rw [← hlogq_eq]
      linarith only [hκ_logp_le, div_le_div_of_nonneg_left hlogZ_pos.le (by norm_num) h200,
        hlogZ_le_q, hlogq_pos]
    exact_mod_cast lt_of_mul_lt_mul_right this hlogp_pos.le
  let K : ℕ := Nat.ceil (5 * (n₀ : ℝ) * L)
  have hK_ge_L : 5 * (n₀ : ℝ) * L ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le_L : (K : ℝ) ≤ (5 * (n₀ : ℝ) + 1) * L := by
    linarith only [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 5 * (n₀ : ℝ) * L), hL_ge]
  have hK_ge2 : 2 ≤ K := by
    exact_mod_cast (by nlinarith only [hn₀_50r, hL_ge, hK_ge_L] : (2 : ℝ) ≤ K)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγK : γ + (postnikovLcm K).factorization p ≤ κ * (K + 1) := by
    have hfac : (postnikovLcm K).factorization p ≤ K - 1 :=
      factorization_postnikovLcm_le hp (by omega)
    have hK_le_γ : (K : ℝ) ≤ (γ : ℝ) / 100 := by
      have h3 : ((K : ℝ) * C₁) * Real.log (p : ℝ) ≤
          ((5 * (n₀ : ℝ) + 1) * (γ : ℝ)) * Real.log (p : ℝ) := by
        calc ((K : ℝ) * C₁) * Real.log (p : ℝ)
            = (K : ℝ) * (C₁ * Real.log (p : ℝ)) := by ring
          _ ≤ (K : ℝ) * logZ := mul_le_mul_of_nonneg_left hlogZ_ge_p (Nat.cast_nonneg K)
          _ ≤ ((5 * (n₀ : ℝ) + 1) * L) * logZ := mul_le_mul_of_nonneg_right hK_le_L hlogZ_pos.le
          _ = ((5 * (n₀ : ℝ) + 1) * (γ : ℝ)) * Real.log (p : ℝ) := by
              rw [mul_assoc, hL_logZ, hlogq_eq]; ring
      have h4 := le_of_mul_le_mul_right h3 hlogp_pos
      have hn13 : (n₀ : ℝ) ≤ (n₀ : ℝ) ^ 3 :=
        le_self_pow₀ (by linarith only [hn₀_50r]) (by norm_num)
      have h5 : 100 * (5 * (n₀ : ℝ) + 1) ≤ C₁ := by
        dsimp only [C₁]; rw [h1e5]; nlinarith only [hn₀_50r, hn13]
      have h6 : 100 * (K : ℝ) * (5 * (n₀ : ℝ) + 1) ≤ (5 * (n₀ : ℝ) + 1) * (γ : ℝ) := by
        calc 100 * (K : ℝ) * (5 * (n₀ : ℝ) + 1) = (K : ℝ) * (100 * (5 * (n₀ : ℝ) + 1)) := by ring
          _ ≤ (K : ℝ) * C₁ := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg K)
          _ ≤ (5 * (n₀ : ℝ) + 1) * (γ : ℝ) := h4
      rw [show 100 * (K : ℝ) * (5 * (n₀ : ℝ) + 1) = (100 * (K : ℝ)) * (5 * (n₀ : ℝ) + 1) by ring,
        mul_comm (5 * (n₀ : ℝ) + 1) (γ : ℝ)] at h6
      linarith only [le_of_mul_le_mul_right h6 (by positivity : 0 < 5 * (n₀ : ℝ) + 1)]
    have hκK_ge : (101 / 100 : ℝ) * (γ : ℝ) ≤ (κ : ℝ) * (K : ℝ) := by
      have h1 := mul_le_mul hκ_logp_ge hK_ge_L (by positivity) (by positivity)
      rw [show (logZ / (4 * (n₀ : ℝ) + 1)) * (5 * (n₀ : ℝ) * L) =
          (5 * (n₀ : ℝ) / (4 * (n₀ : ℝ) + 1)) * (γ : ℝ) * Real.log (p : ℝ) by
          rw [mul_assoc _ (γ : ℝ), ← hlogq_eq, ← hL_logZ]; ring,
        show (κ : ℝ) * Real.log (p : ℝ) * (K : ℝ) = ((κ : ℝ) * (K : ℝ)) * Real.log (p : ℝ) by ring]
        at h1
      have h3 := le_of_mul_le_mul_right h1 hlogp_pos
      have h4 : (101 / 100 : ℝ) ≤ 5 * (n₀ : ℝ) / (4 * (n₀ : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hn₀_50r]
      exact (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg γ)).trans h3
    have hnat : γ + K ≤ κ * K := by
      exact_mod_cast (by linarith only [hK_le_γ, hκK_ge] : (γ : ℝ) + (K : ℝ) ≤ (κ : ℝ) * (K : ℝ))
    have hmul : κ * K ≤ κ * (K + 1) := Nat.mul_le_mul_left κ (Nat.le_succ K)
    omega
  have hlogZ_ge_200 : (200 : ℝ) ≤ logZ := by
    have : (200 : ℝ) ≤ (10 ^ 5 : ℝ) * 50 ^ 3 := by norm_num
    linarith only [this, hC1_ge_1e5, hlogZ_ge_C1]
  let X : ℕ := Nat.floor (Real.exp (logZ / 4))
  obtain ⟨hX1, hlogX_lo_raw, hlogX_hi_raw⟩ :=
    log_floor_exp_bounds (u := logZ / 4) (by linarith only [hlogZ_ge_200])
  have hlogX_lo : (49 / 200 : ℝ) * logZ ≤ Real.log (X : ℝ) := by
    linarith only [hlogX_lo_raw, hlogZ_ge_200]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogXX_lo : (49 / 100 : ℝ) * logZ ≤ Real.log ((X : ℝ) * (X : ℝ)) := by
    rw [Real.log_mul hX_pos.ne' hX_pos.ne']; linarith only [hlogX_lo]
  have hlogXX_hi : Real.log ((X : ℝ) * (X : ℝ)) ≤ (1 / 2 : ℝ) * logZ := by
    rw [Real.log_mul hX_pos.ne' hX_pos.ne']; linarith only [hlogX_hi_raw]
  obtain ⟨A_p, _hAlt, hprimA, hbilin⟩ := norm_sum_mul_cpow_neg_I_le_bilinear_postnikov
    hp hκ_ge2 hκγ (by omega) hγK hX1 hX1 hN_pos hM2N χ t
  have hndvdA : ¬ (p ∣ A_p) := hprimA hprim
  let θ : ℕ → Fin K → ℝ := fun n j ↦
    postnikovPhaseCoeff p κ γ A_p (n : ℤ) (j : ℕ) -
      (-1 : ℝ) ^ (j : ℕ) * t / (2 * π * (((j : ℕ) + 1 : ℕ) : ℝ)) *
        (((p ^ κ : ℕ) : ℝ) / (n : ℝ)) ^ ((j : ℕ) + 1)
  have hpκ_200 : ((p ^ κ : ℕ) : ℝ) ≤ Real.exp (logZ / 200) := by
    rw [← Real.exp_log (Nat.cast_pos.mpr (pow_pos hp.pos κ)), Nat.cast_pow, Real.log_pow]
    exact Real.exp_le_exp.mpr (hκ_logp_le.trans
      (div_le_div_of_nonneg_left hlogZ_pos.le (by norm_num) (by linarith only [hn₀_50r])))
  have hX_le : (X : ℝ) ≤ Real.exp (logZ / 4) := Nat.floor_le (Real.exp_pos _).le
  have hratio_le : ((p ^ κ * X * X : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (-(99 / 200 : ℝ) * logZ) := by
    have hpκXX_le : ((p ^ κ * X * X : ℕ) : ℝ) ≤ Real.exp ((101 / 200 : ℝ) * logZ) := by
      push_cast
      have hpκ' : (p : ℝ) ^ κ ≤ Real.exp (logZ / 200) := by exact_mod_cast hpκ_200
      calc ((p : ℝ) ^ κ) * (X : ℝ) * (X : ℝ)
          ≤ Real.exp (logZ / 200) * Real.exp (logZ / 4) * Real.exp (logZ / 4) := by gcongr
        _ = Real.exp ((101 / 200 : ℝ) * logZ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hN_eq : (N : ℝ) = Real.exp logN := (Real.exp_log hN_pos_r).symm
    calc _ ≤ Real.exp ((101 / 200 : ℝ) * logZ) / Real.exp logN := by
            rw [← hN_eq]; exact div_le_div_of_nonneg_right hpκXX_le hN_pos_r.le
      _ ≤ Real.exp (-(99 / 200 : ℝ) * logZ) := by
          rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith only [hlogZ_le_N])
  have ht_exp : |t| ≤ Real.exp (((n₀ : ℝ) - 50) * logq) := by
    calc |t| ≤ ((p ^ γ : ℕ) : ℝ) ^ A := ht
      _ ≤ ((p ^ γ : ℕ) : ℝ) ^ ((n₀ : ℝ) - 50) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hA_le
      _ = Real.exp (((n₀ : ℝ) - 50) * logq) := by
          rw [Real.rpow_def_of_pos hq_pos]; congr 1; ring
  let E_save : ℝ := c₀ * logN ^ 3 / logq ^ 2
  have hN3_div : logN ^ 3 / logq ^ 2 ≤ R_B ^ 3 * (logZ ^ 3 / logq ^ 2) := by
    have hN3_le := (pow_le_pow_left₀ hlogN_nn hlogN_le_RB 3).trans_eq (by ring :
      (R_B * logZ) ^ 3 = R_B ^ 3 * logZ ^ 3)
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hN3_le (sq_nonneg logq)
  have hE_save_le_Z : E_save ≤ (99 / 200 : ℝ) * logZ := by
    have hZ3_le : logZ ^ 3 / logq ^ 2 ≤ (9 / 25 : ℝ) * logZ := by
      rw [div_le_iff₀ (pow_pos hlogq_pos 2)]
      nlinarith only [pow_le_pow_left₀ hlogZ_pos.le hlogZ_le_q 2, hlogZ_pos]
    have hcZ_le : c_Z ≤ (49 / 100 : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2400 * (n₀ : ℝ) := by linarith only [hn₀_50r]
      have h2 : (1 : ℝ) ≤ A_r ^ 2 :=
        one_le_pow₀ (by dsimp only [A_r]; push_cast; linarith only [hn₀_50r])
      have h3 : (1 : ℝ) ≤ (5 * (n₀ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hn₀_50r])
      have h12 : (1 : ℝ) ≤ 2400 * (n₀ : ℝ) * A_r ^ 2 := by nlinarith only [h1, h2]
      exact div_le_self (by norm_num) (by nlinarith only [h12, h3])
    calc E_save = (c_Z / R_B ^ 3) * (logN ^ 3 / logq ^ 2) := by dsimp only [E_save, c₀]; ring
      _ ≤ c_Z * (logZ ^ 3 / logq ^ 2) :=
          (mul_le_mul_of_nonneg_left hN3_div (by positivity)).trans_eq
            (by field_simp [hRB_pos.ne'])
      _ ≤ (49 / 100 : ℝ) * ((9 / 25 : ℝ) * logZ) := mul_le_mul hcZ_le hZ3_le (by positivity)
          (by norm_num)
      _ ≤ (99 / 200 : ℝ) * logZ := by linarith only [hlogZ_pos]
  have hbd_err : 2 * ((p ^ κ * X * X : ℕ) : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-E_save) := by
    have h1 : ((p ^ κ * X * X : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-(99 / 200 : ℝ) * logZ) := by
      linarith only [(div_le_iff₀ hN_pos_r).mp hratio_le]
    have h2 : (N : ℝ) * Real.exp (-(99 / 200 : ℝ) * logZ) ≤ (N : ℝ) * Real.exp (-E_save) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hE_save_le_Z])) hN_pos_r.le
    linarith only [h1, h2]
  have htay_err : |t| * (N : ℝ) * (((p ^ κ * X * X : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
      (N : ℝ) * Real.exp (-E_save) := by
    have hpow_le : (((p ^ κ * X * X : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤
        Real.exp (-(99 / 200 : ℝ) * (5 * (n₀ : ℝ) * L) * logZ) := by
      calc _ ≤ (Real.exp (-(99 / 200 : ℝ) * logZ)) ^ (K + 1) :=
            pow_le_pow_left₀ (by positivity) hratio_le _
        _ ≤ Real.exp (-(99 / 200 : ℝ) * (5 * (n₀ : ℝ) * L) * logZ) := by
            rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
            have hK1 : 5 * (n₀ : ℝ) * L ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith only [hK_ge_L]
            linarith only [mul_le_mul_of_nonneg_right hK1
              (by positivity : (0 : ℝ) ≤ (99 / 200 : ℝ) * logZ)]
    have hprod : |t| * (((p ^ κ * X * X : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1) ≤ Real.exp (-E_save) := by
      calc _ ≤ Real.exp (((n₀ : ℝ) - 50) * logq) *
              Real.exp (-(99 / 200 : ℝ) * (5 * (n₀ : ℝ) * L) * logZ) :=
            mul_le_mul ht_exp hpow_le (by positivity) (Real.exp_pos _).le
        _ ≤ Real.exp (-E_save) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have h1 : (99 / 200 : ℝ) * (5 * (n₀ : ℝ) * L) * logZ =
                (99 / 40 : ℝ) * (n₀ : ℝ) * logq := by rw [mul_assoc, mul_assoc, hL_logZ]; ring
            nlinarith only [h1, hE_save_le_Z, hlogZ_le_q, hlogq_pos, hn₀_50r]
    calc _ = (N : ℝ) * (|t| * (((p ^ κ * X * X : ℕ) : ℝ) / (N : ℝ)) ^ (K + 1)) := by ring
      _ ≤ (N : ℝ) * Real.exp (-E_save) := mul_le_mul_of_nonneg_left hprod hN_pos_r.le
  let J : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦
    2 * (n₀ : ℝ) * L ≤ ((j : ℕ) + 1 : ℝ) ∧ ((j : ℕ) + 1 : ℝ) ≤ 3 * (n₀ : ℝ) * L
  have hJ_card : (1 / 6 : ℝ) * (K : ℝ) ≤ (J.card : ℝ) := by
    have h1 := card_filter_fin_Icc_ge (K := K) (a := 2 * (n₀ : ℝ) * L) (b := 3 * (n₀ : ℝ) * L)
      (by nlinarith only [hn₀_50r, hL_ge]) (by nlinarith only [hK_ge_L, hn₀_50r, hL_ge])
      (by nlinarith only [hn₀_50r, hL_ge])
    have h2 := mul_le_mul_of_nonneg_left hK_le_L (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have h3 : ((5 * (n₀ : ℝ) + 1) / 6) * L ≤ 3 * (n₀ : ℝ) * L - 2 * (n₀ : ℝ) * L - 1 := by
      nlinarith only [hn₀_50r, hL_ge]
    linarith only [h1, h2, h3]
  have h5_le : 5 * (n₀ : ℝ) + 1 ≤ 6 * (n₀ : ℝ) := by linarith only [hn₀_50r]
  have hK_sq_Z : (K : ℝ) ^ 2 ≤ (6 * (n₀ : ℝ)) ^ 2 * (logZ / ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9)) := by
    have h1 := pow_le_pow_left₀ hK_pos.le
      (hK_le_L.trans (mul_le_mul_of_nonneg_right h5_le (by linarith only [hL_ge]))) 2
    have hmul_sq : (6 * (n₀ : ℝ) * L) ^ 2 = (6 * (n₀ : ℝ)) ^ 2 * L ^ 2 := by ring
    exact (by linarith only [h1, hmul_sq] : (K : ℝ) ^ 2 ≤ (6 * (n₀ : ℝ)) ^ 2 * L ^ 2).trans
      (mul_le_mul_of_nonneg_left hL_sq_le (by positivity))
  have hA_le_r : A_r ≤ 301 * (n₀ : ℝ) := by dsimp only [A_r]; push_cast; linarith only [hn₀_50r]
  have hXY_large :
      (12 * A_r ^ 2) * (K : ℝ) * Real.log (9 * A_r ^ 2 * (K : ℝ) ^ 4) ≤
        ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 4) * Real.log ((X : ℝ) * (X : ℝ)) := by
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_ge2
    have hlog_bd : Real.log (9 * A_r ^ 2 * (K : ℝ) ^ 4) ≤ (3 * A_r + 4) * (K : ℝ) := by
      rw [show 9 * A_r ^ 2 * (K : ℝ) ^ 4 = (3 * A_r) ^ 2 * (K : ℝ) ^ 4 by ring,
        Real.log_mul (by positivity) (pow_ne_zero 4 hK_pos.ne'), Real.log_pow, Real.log_pow]
      have h2K : 2 * (3 * A_r) ≤ (3 * A_r) * (K : ℝ) := by nlinarith only [hK2, hA_r_pos]
      push_cast; linarith only [log_le_self_of_pos (by positivity : 0 < 3 * A_r),
        log_le_self_of_pos hK_pos, h2K]
    have h3A_le : 3 * A_r + 4 ≤ 901 * (n₀ : ℝ) := by
      dsimp only [A_r]; push_cast; linarith only [hn₀_50r]
    have hn69 : (n₀ : ℝ) ^ 6 ≤ (n₀ : ℝ) ^ 9 :=
      pow_le_pow_right₀ (by linarith only [hn₀_50r]) (by omega)
    have hcoef_le : 12 * A_r ^ 2 * (3 * A_r + 4) * (6 * (n₀ : ℝ)) ^ 2 /
        ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9) ≤
        ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 4) * (49 / 100) := by
      have hnum_bd : 12 * A_r ^ 2 * (3 * A_r + 4) * (6 * (n₀ : ℝ)) ^ 2 ≤
          (12 * 301 ^ 2 * 901 * 36 : ℝ) * (n₀ : ℝ) ^ 5 :=
        (by gcongr : 12 * A_r ^ 2 * (3 * A_r + 4) * (6 * (n₀ : ℝ)) ^ 2 ≤
          12 * (301 * (n₀ : ℝ)) ^ 2 * (901 * (n₀ : ℝ)) * (6 * (n₀ : ℝ)) ^ 2).trans_eq (by ring)
      rw [show ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 4) * (49 / 100) =
          49 / (60000 * (n₀ : ℝ)) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (12 * 301 ^ 2 * 901 * 36 : ℝ) * (n₀ : ℝ) ^ 5 * (60000 * (n₀ : ℝ)) := by gcongr
        _ = (12 * 301 ^ 2 * 901 * 36 * 60000 : ℝ) * (n₀ : ℝ) ^ 6 := by ring
        _ ≤ (49 * 10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9 :=
            mul_le_mul (by norm_num) hn69 (by positivity) (by positivity)
        _ = 49 * ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9) := by ring
    calc _ ≤ (12 * A_r ^ 2) * (K : ℝ) * ((3 * A_r + 4) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ ≤ 12 * A_r ^ 2 * (3 * A_r + 4) *
            ((6 * (n₀ : ℝ)) ^ 2 * (logZ / ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9))) := by
          rw [show 12 * A_r ^ 2 * (K : ℝ) * ((3 * A_r + 4) * (K : ℝ)) =
            12 * A_r ^ 2 * (3 * A_r + 4) * (K : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hK_sq_Z (by positivity)
      _ ≤ (((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 4) * (49 / 100 : ℝ)) * logZ := by
          rw [show 12 * A_r ^ 2 * (3 * A_r + 4) *
              ((6 * (n₀ : ℝ)) ^ 2 * (logZ / ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9))) =
            (12 * A_r ^ 2 * (3 * A_r + 4) * (6 * (n₀ : ℝ)) ^ 2 /
              ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9)) * logZ by ring]
          exact mul_le_mul_of_nonneg_right hcoef_le hlogZ_pos.le
      _ ≤ ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 4) * Real.log ((X : ℝ) * (X : ℝ)) := by
          rw [show (((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 4) * (49 / 100 : ℝ)) * logZ =
            ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 4) * ((49 / 100 : ℝ) * logZ) by ring]
          gcongr
  have hCr : Real.exp (-((300 * n₀ : ℕ) : ℝ)) ≤ (1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / 2 := by
    have h1 : ((300 * n₀ : ℕ) : ℝ) ≤ Real.exp ((300 * n₀ : ℕ) : ℝ) := by
      linarith only [Real.add_one_le_exp ((300 * n₀ : ℕ) : ℝ)]
    rw [Real.exp_neg, ← one_div]
    refine (one_div_le_one_div_of_le (by positivity) h1).trans_eq ?_
    push_cast; field_simp [hn₀_pos.ne']; ring
  let s : ℕ := 2 * K ^ 2 + (300 * n₀ * K) * K
  have hs1 : 1 ≤ s := by
    have hK2_pos : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega)
    dsimp only [s]; omega
  have hs_r : (s : ℝ) = A_r * (K : ℝ) ^ 2 := by dsimp only [s, A_r]; push_cast; ring
  have h12s_le : 12 * (s : ℝ) ≤ Real.exp logZ := by
    have hn39 : (n₀ : ℝ) ^ 3 ≤ (n₀ : ℝ) ^ 9 :=
      pow_le_pow_right₀ (by linarith only [hn₀_50r]) (by omega)
    have h12_bd : 12 * (s : ℝ) ≤ logZ := by
      calc 12 * (s : ℝ) = 12 * A_r * (K : ℝ) ^ 2 := by rw [hs_r]; ring
        _ ≤ 12 * (301 * (n₀ : ℝ)) * ((6 * (n₀ : ℝ)) ^ 2 *
              (logZ / ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9))) := by gcongr
        _ = (130032 * (n₀ : ℝ) ^ 3 / ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9)) * logZ := by ring
        _ ≤ (130032 * (n₀ : ℝ) ^ 9 / ((10 ^ 15 : ℝ) * (n₀ : ℝ) ^ 9)) * logZ := by gcongr
        _ = (130032 / (10 ^ 15 : ℝ)) * logZ := by field_simp [hn₀_pos.ne']
        _ ≤ logZ := by nlinarith only [hlogZ_pos]
    exact h12_bd.trans (by linarith only [Real.add_one_le_exp logZ])
  let Δ : ℝ := ((X : ℝ) * (X : ℝ)) ^ (-(1 / (25 * (n₀ : ℝ))) * (K : ℝ))
  have hΔ_ge : Real.exp (-(1 / 7 : ℝ) * logq) ≤ Δ := by
    dsimp only [Δ]; rw [Real.rpow_def_of_pos (mul_pos hX_pos hX_pos)]
    refine Real.exp_le_exp.mpr ?_
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have h1 : (K : ℝ) * Real.log ((X : ℝ) * (X : ℝ)) ≤ ((5 * (n₀ : ℝ) + 1) / 2) * logq := by
      calc (K : ℝ) * Real.log ((X : ℝ) * (X : ℝ))
          ≤ ((5 * (n₀ : ℝ) + 1) * L) * ((1 / 2 : ℝ) * logZ) :=
            mul_le_mul hK_le_L hlogXX_hi (Real.log_nonneg (by nlinarith only [hX_ge1]))
              (by positivity)
        _ = ((5 * (n₀ : ℝ) + 1) / 2) * logq := by
            rw [mul_comm (1 / 2 : ℝ) logZ, ← mul_assoc,
              mul_assoc (5 * (n₀ : ℝ) + 1) L logZ, hL_logZ]; ring
    have h3 : (1 / (25 * (n₀ : ℝ))) * ((5 * (n₀ : ℝ) + 1) / 2) ≤ 1 / 7 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn₀_50r]
    have h4 : (1 / (25 * (n₀ : ℝ))) * ((K : ℝ) * Real.log ((X : ℝ) * (X : ℝ))) ≤
        (1 / 7 : ℝ) * logq :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        ((by ring : (1 / (25 * (n₀ : ℝ))) * (((5 * (n₀ : ℝ) + 1) / 2) * logq) =
          ((1 / (25 * (n₀ : ℝ))) * ((5 * (n₀ : ℝ) + 1) / 2)) * logq).trans_le
            (mul_le_mul_of_nonneg_right h3 hlogq_pos.le))
    rw [show Real.log ((X : ℝ) * (X : ℝ)) * (-(1 / (25 * (n₀ : ℝ))) * (K : ℝ)) =
      -((1 / (25 * (n₀ : ℝ))) * ((K : ℝ) * Real.log ((X : ℝ) * (X : ℝ)))) by ring]
    linarith only [h4]
  have hweyl_exp : -((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / (16 * A_r ^ 2)) *
      Real.log ((X : ℝ) * (X : ℝ)) / (K : ℝ) ^ 2 ≤ -E_save := by
    have hK_sq_pos : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos hK_pos 2
    have hK_sq_le : (K : ℝ) ^ 2 ≤ ((5 * (n₀ : ℝ) + 1) * L) ^ 2 :=
      pow_le_pow_left₀ hK_pos.le hK_le_L 2
    have hlow : (49 / 100 : ℝ) * logZ / ((5 * (n₀ : ℝ) + 1) * L) ^ 2 ≤
        Real.log ((X : ℝ) * (X : ℝ)) / (K : ℝ) ^ 2 :=
      (div_le_div_of_nonneg_left (by positivity) hK_sq_pos hK_sq_le).trans
        (div_le_div_of_nonneg_right hlogXX_lo hK_sq_pos.le)
    have hZ3_eq : (49 / 100 : ℝ) * logZ / ((5 * (n₀ : ℝ) + 1) * L) ^ 2 =
        ((49 / 100 : ℝ) / (5 * (n₀ : ℝ) + 1) ^ 2) * (logZ ^ 3 / logq ^ 2) := by
      dsimp only [L]; field_simp [hlogq_pos.ne', hlogZ_pos.ne']
    have hprod_eq : c₀ * R_B ^ 3 = ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / (16 * A_r ^ 2)) *
        ((49 / 100 : ℝ) / (5 * (n₀ : ℝ) + 1) ^ 2) := by
      dsimp only [c₀, c_Z]; field_simp [hRB_pos.ne', hn₀_pos.ne', hA_r_pos.ne']; ring
    have hfinal : E_save ≤ ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / (16 * A_r ^ 2)) *
        (Real.log ((X : ℝ) * (X : ℝ)) / (K : ℝ) ^ 2) := by
      calc E_save = c₀ * (logN ^ 3 / logq ^ 2) := by dsimp only [E_save]; ring
        _ ≤ ((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / (16 * A_r ^ 2)) *
              ((49 / 100 : ℝ) * logZ / ((5 * (n₀ : ℝ) + 1) * L) ^ 2) := by
            rw [hZ3_eq, ← mul_assoc, ← hprod_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left hN3_div hc₀_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
    rw [show -((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / (16 * A_r ^ 2)) *
        Real.log ((X : ℝ) * (X : ℝ)) / (K : ℝ) ^ 2 =
        -(((1 / 6 : ℝ) * (1 / (25 * (n₀ : ℝ))) / (16 * A_r ^ 2)) *
          (Real.log ((X : ℝ) * (X : ℝ)) / (K : ℝ) ^ 2)) by ring]
    exact neg_le_neg hfinal
  have hweyl_n : ∀ n ∈ (Finset.Icc (N + 1) M).filter (fun n ↦ ¬ (p ∣ n)),
      ‖bilinearWeylSum K X X (θ n)‖ ≤ ((X : ℝ) * (X : ℝ)) * Real.exp (-E_save) := by
    intro n hn
    have hn_gt : N < n := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hcop_n : IsCoprime (n : ℤ) (p : ℤ) := by
      exact_mod_cast (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hn).2).symm
    have hgood : ∀ j ∈ J,
        ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
            ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          minInvDist (2 * ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ n j * (u : ℝ)) ≤
        Δ * (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (X : ℝ)) ^ ((j : ℕ) + 1)) := fun j hj ↦
      primePow_good_coord hp hn₀_50 hndvdA hcop_n hN_pos hn_gt hX1 hs1 (Nat.succ_pos _)
        hlogp_pos hlogq_eq hlogq_ge rfl hlogZ_le_N hlogZ_le_q hlogZ_pos hL_logZ h12s_le
        hκ_logp_le hpκ_200 hX_le hlogX_lo hΔ_ge ht_exp
        (by push_cast; exact (Finset.mem_filter.mp hj).2.1)
        (by push_cast; exact (Finset.mem_filter.mp hj).2.2)
        (by dsimp only [θ]; rw [Nat.add_sub_cancel])
    exact (norm_bilinearWeylSum_le_of_good_set_exp (C_r := 300 * n₀) (c₁ := 1 / 6)
      (α := 1 / (25 * (n₀ : ℝ))) hK_ge2 hX1 hX1 (by positivity) (by positivity) hCr
      (θ n) J hJ_card hgood hXY_large).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hweyl_exp) (by positivity))
  have hcard_filt : (((Finset.Icc (N + 1) M).filter (fun n ↦ ¬ (p ∣ n))).card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))
  have htot := combine_bilinear_errors hX_pos hX_pos hcard_filt hbilin hbd_err htay_err hweyl_n
  rwa [show -E_save = -c₀ * logN ^ 3 / logq ^ 2 by dsimp only [E_save]; ring] at htot

end PaperLib.DirichletCharacter

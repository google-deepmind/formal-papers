module

public import PaperLib.InformationTheory.Coding.PolarCode.BecPartialOrder

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Structural BEC Partial Orders for Asymmetric, Block-Power, and Count-Dominated Paths

This module establishes the structural binary erasure channel (BEC) partial orders on polarization
paths: the Lin–Wang asymmetric family $01\,0^k\,10 \preceq_{\mathrm{BEC}} 10\,0^k\,01$, the exact
block-power threshold $1^m 0^n \preceq_{\mathrm{BEC}} 0^m 1^n \iff (1 - 2^{-2^m})^{2^n} \le 1/2$,
and the count-threshold sufficiency theorem for `InformationTheory.PolarBecLE`, under standard Lean
axioms.

## Main declarations

* `InformationTheory.polarBecLE_zero_one_rep_zero_one_zero`:
  asymmetric structural BEC ordering $01\,0^k\,10 \preceq_{\mathrm{BEC}} 10\,0^k\,01$ for all
  $k \in \mathbb{N}$.
* `InformationTheory.polarBecLE_one_rep_zero_rep_iff`:
  exact block-power equivalence
  $1^m 0^n \preceq_{\mathrm{BEC}} 0^m 1^n \iff (1 - 2^{-2^m})^{2^n} \le 1/2$.
* `InformationTheory.polarBecLE_of_count_le`:
  count-dominated BEC partial order: if $|\alpha| = |\gamma| = n$ with $k = n_0(\alpha)$ zeros,
  $2^k + k \le n$, and $n_0(\gamma) \ge n - k$, then $\gamma \preceq_{\mathrm{BEC}} \alpha$.

## References

* Liuquan Yao, Zhichao Liu, Yuan Li, Huazi Zhang, Jun Wang, et al., *New Partial Orders of Polar
  Codes for BMSC*, arXiv:2404.06736 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators
open Finset

namespace InformationTheory

/-! ### 1. Asymmetric BEC partial order -/

section AsymmetricBecPO

private lemma bernstein_poly_eight_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ -x ^ 8 + 4 * x ^ 7 - 30 * x ^ 6 + 76 * x ^ 5 - 73 * x ^ 4 + 24 * x ^ 3 + 8 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hid : -x ^ 8 + 4 * x ^ 7 - 30 * x ^ 6 + 76 * x ^ 5 - 73 * x ^ 4 + 24 * x ^ 3 + 8 =
      8 * (1 - x) ^ 8 + 64 * x * (1 - x) ^ 7 + 224 * x ^ 2 * (1 - x) ^ 6 +
        472 * x ^ 3 * (1 - x) ^ 5 + 607 * x ^ 4 * (1 - x) ^ 4 +
        472 * x ^ 5 * (1 - x) ^ 3 + 224 * x ^ 6 * (1 - x) ^ 2 +
        64 * x ^ 7 * (1 - x) + 8 * x ^ 8 := by
    ring
  rw [hid]
  positivity

private lemma bernstein_poly_six_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 16 + 8 * s - 33 * s ^ 2 + 28 * s ^ 3 - 14 * s ^ 4 + 4 * s ^ 5 - s ^ 6 := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hid : 16 + 8 * s - 33 * s ^ 2 + 28 * s ^ 3 - 14 * s ^ 4 + 4 * s ^ 5 - s ^ 6 =
      16 * (1 - s) ^ 6 + 104 * s * (1 - s) ^ 5 + 247 * s ^ 2 * (1 - s) ^ 4 +
        296 * s ^ 3 * (1 - s) ^ 3 + 192 * s ^ 4 * (1 - s) ^ 2 +
        64 * s ^ 5 * (1 - s) + 8 * s ^ 6 := by
    ring
  rw [hid]
  positivity

private lemma step_sq_ineq_zero_one_zero {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h : a ^ 2 * (2 - a) ^ 2 ≤ b ^ 2 * (2 - b ^ 2)) :
    a ^ 4 * (2 - a ^ 2) ^ 2 ≤ b ^ 4 * (2 - b ^ 4) := by
  let s : ℝ := 1 - a
  have hs0 : 0 ≤ s := sub_nonneg.mpr ha1
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have ha_eq : a = 1 - s := by dsimp [s]; ring
  have h2s : 0 ≤ 2 - s ^ 2 := by nlinarith
  have h1b_sq : (1 - b ^ 2) ^ 2 ≤ s ^ 2 * (2 - s ^ 2) := by
    have h1 : 1 - b ^ 2 * (2 - b ^ 2) = (1 - b ^ 2) ^ 2 := by ring
    have h2 : 1 - a ^ 2 * (2 - a) ^ 2 = s ^ 2 * (2 - s ^ 2) := by rw [ha_eq]; ring
    linarith
  have hb_sqrt : 1 - b ^ 2 ≤ s * Real.sqrt (2 - s ^ 2) := by
    have hle : (1 - b ^ 2) ^ 2 ≤ (s * Real.sqrt (2 - s ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2s]
      exact h1b_sq
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hs0 (Real.sqrt_nonneg _)) hle
  let y₀ : ℝ := s * Real.sqrt (2 - s ^ 2)
  have hy₀1 : y₀ ≤ 1 := by
    have hsq : y₀ ^ 2 ≤ 1 ^ 2 := by
      dsimp [y₀]
      rw [mul_pow, Real.sq_sqrt h2s]
      nlinarith [sq_nonneg (1 - s ^ 2)]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  have hb4_le : 1 - b ^ 4 ≤ y₀ * (2 - y₀) := by
    have hb_nonneg : 0 ≤ 1 - b ^ 2 := by nlinarith
    have hdiff : y₀ * (2 - y₀) - (1 - b ^ 4) =
        (y₀ - (1 - b ^ 2)) * (2 - y₀ - (1 - b ^ 2)) := by ring
    have := mul_nonneg (sub_nonneg.mpr hb_sqrt) (by linarith : 0 ≤ 2 - y₀ - (1 - b ^ 2))
    linarith
  let z : ℝ := s * (2 - s)
  have hz0 : 0 ≤ z := mul_nonneg hs0 (by linarith)
  have hz1 : z ≤ 1 := by dsimp [z]; nlinarith [sq_nonneg (1 - s)]
  have h2z : 0 ≤ 2 - z ^ 2 := by nlinarith
  have hcore : s ^ 5 - 4 * s ^ 4 + 10 * s ^ 3 - 16 * s ^ 2 + 7 * s + 4 ≤
      2 * (2 - s ^ 2) * Real.sqrt (2 - s ^ 2) := by
    have hsq_diff : (2 * (2 - s ^ 2) * Real.sqrt (2 - s ^ 2)) ^ 2 -
        (s ^ 5 - 4 * s ^ 4 + 10 * s ^ 3 - 16 * s ^ 2 + 7 * s + 4) ^ 2 =
        (s - 1) ^ 4 *
          (16 + 8 * s - 33 * s ^ 2 + 28 * s ^ 3 - 14 * s ^ 4 + 4 * s ^ 5 - s ^ 6) := by
      have hpow : (2 * (2 - s ^ 2) * Real.sqrt (2 - s ^ 2)) ^ 2 = 4 * (2 - s ^ 2) ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h2s]
        ring
      rw [hpow]
      ring
    have hpos : 0 ≤ (s - 1) ^ 4 *
        (16 + 8 * s - 33 * s ^ 2 + 28 * s ^ 3 - 14 * s ^ 4 + 4 * s ^ 5 - s ^ 6) :=
      mul_nonneg (by positivity) (bernstein_poly_six_pos hs0 hs1)
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) h2s) (Real.sqrt_nonneg _)) (by linarith)
  have hyz : y₀ * (2 - y₀) ≤ z * Real.sqrt (2 - z ^ 2) := by
    let A : ℝ := 2 * Real.sqrt (2 - s ^ 2) - s * (2 - s ^ 2)
    let B : ℝ := (2 - s) * Real.sqrt (2 - z ^ 2)
    have hB0 : 0 ≤ B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hBA_sq : A ^ 2 ≤ B ^ 2 := by
      have hid : B ^ 2 - A ^ 2 = 2 * s *
          (2 * (2 - s ^ 2) * Real.sqrt (2 - s ^ 2) -
            (s ^ 5 - 4 * s ^ 4 + 10 * s ^ 3 - 16 * s ^ 2 + 7 * s + 4)) := by
        dsimp [A, B, z]
        rw [mul_pow, Real.sq_sqrt (by dsimp [z] at h2z; exact h2z)]
        have hsq : (2 * Real.sqrt (2 - s ^ 2) - s * (2 - s ^ 2)) ^ 2 =
            4 * (Real.sqrt (2 - s ^ 2)) ^ 2 -
              4 * s * (2 - s ^ 2) * Real.sqrt (2 - s ^ 2) + s ^ 2 * (2 - s ^ 2) ^ 2 := by
          ring
        rw [hsq, Real.sq_sqrt h2s]
        ring
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0) (sub_nonneg.mpr hcore)]
    have hAB : A ≤ B := le_of_pow_le_pow_left₀ (by norm_num) hB0 hBA_sq
    have hmul := mul_le_mul_of_nonneg_left hAB hs0
    have hy_eq : y₀ * (2 - y₀) = s * A := by
      dsimp [y₀, A]
      calc
        s * Real.sqrt (2 - s ^ 2) * (2 - s * Real.sqrt (2 - s ^ 2))
          = 2 * s * Real.sqrt (2 - s ^ 2) - s ^ 2 * (Real.sqrt (2 - s ^ 2)) ^ 2 := by ring
        _ = 2 * s * Real.sqrt (2 - s ^ 2) - s ^ 2 * (2 - s ^ 2) := by rw [Real.sq_sqrt h2s]
        _ = s * (2 * Real.sqrt (2 - s ^ 2) - s * (2 - s ^ 2)) := by ring
    have hz_eq : z * Real.sqrt (2 - z ^ 2) = s * B := by dsimp [z, B]; ring
    linarith
  have h1b4_sq : (1 - b ^ 4) ^ 2 ≤ z ^ 2 * (2 - z ^ 2) := by
    have h0 : 0 ≤ 1 - b ^ 4 := sub_nonneg.mpr (pow_le_one₀ hb0 hb1)
    have h1 : 1 - b ^ 4 ≤ z * Real.sqrt (2 - z ^ 2) := hb4_le.trans hyz
    have h2 := mul_self_le_mul_self h0 h1
    calc
      (1 - b ^ 4) ^ 2 = (1 - b ^ 4) * (1 - b ^ 4) := sq _
      _ ≤ (z * Real.sqrt (2 - z ^ 2)) * (z * Real.sqrt (2 - z ^ 2)) := h2
      _ = z ^ 2 * (Real.sqrt (2 - z ^ 2)) ^ 2 := by ring
      _ = z ^ 2 * (2 - z ^ 2) := by rw [Real.sq_sqrt h2z]
  have hid_b : b ^ 4 * (2 - b ^ 4) = 1 - (1 - b ^ 4) ^ 2 := by ring
  have hid_a : a ^ 4 * (2 - a ^ 2) ^ 2 = 1 - z ^ 2 * (2 - z ^ 2) := by
    rw [ha_eq]; dsimp [z]; ring
  linarith

/-- Asymmetric BEC partial order (Lin–Wang 2023):
$01\,0^k\,10 \preceq_{\mathrm{BEC}} 10\,0^k\,01$ for every $k \in \mathbb{N}$. -/
theorem polarBecLE_zero_one_rep_zero_one_zero (k : ℕ) :
    PolarBecLE ([false, true] ++ List.replicate k false ++ [true, false])
      ([true, false] ++ List.replicate k false ++ [false, true]) := by
  rw [polarBecLE_def]
  intro x hx0 hx1
  let t : ℝ := 1 - x
  let p : ℝ := t ^ 2 * (2 - t ^ 2)
  let q : ℝ := t ^ 2 * (2 - t) ^ 2
  have ht0 : 0 ≤ t := sub_nonneg.mpr hx1
  have hp0 : 0 ≤ p := mul_nonneg (sq_nonneg t) (by nlinarith)
  have hp1 : p ≤ 1 := by dsimp [p]; nlinarith [sq_nonneg (1 - t ^ 2)]
  have hq0 : 0 ≤ q := mul_nonneg (sq_nonneg t) (sq_nonneg _)
  have hq1 : q ≤ 1 := by
    dsimp [q]
    have hfac : t * (2 - t) ≤ 1 := by nlinarith [sq_nonneg (1 - t)]
    have hfac0 : 0 ≤ t * (2 - t) := mul_nonneg ht0 (by linarith)
    nlinarith [sq_nonneg (t * (2 - t) - 1)]
  have hL : polarBecPoly ([false, true] ++ List.replicate k false ++ [true, false]) x =
      1 - (p ^ (2 ^ k)) ^ 2 * (2 - p ^ (2 ^ k)) ^ 2 := by
    simp only [polarBecPoly_append, polarBecPoly_cons, polarBecPoly_nil,
      polarBecStep_false, polarBecStep_true, polarBecPoly_replicate_false]
    have hp_sub : 1 - (1 - (1 - x) ^ 2) ^ 2 = p := by dsimp [p, t]; ring
    rw [hp_sub]
    ring
  have hR : polarBecPoly ([true, false] ++ List.replicate k false ++ [false, true]) x =
      1 - (q ^ (2 ^ k)) ^ 2 * (2 - (q ^ (2 ^ k)) ^ 2) := by
    simp only [polarBecPoly_append, polarBecPoly_cons, polarBecPoly_nil,
      polarBecStep_false, polarBecStep_true, polarBecPoly_replicate_false]
    have hq_sub : 1 - (1 - (1 - x ^ 2) ^ 2) = q := by dsimp [q, t]; ring
    rw [hq_sub]
    ring
  rw [hL, hR]
  have hind : ∀ m : ℕ, (p ^ (2 ^ m)) ^ 2 * (2 - p ^ (2 ^ m)) ^ 2 ≤
      (q ^ (2 ^ m)) ^ 2 * (2 - (q ^ (2 ^ m)) ^ 2) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, pow_one]
      have hid : q ^ 2 * (2 - q ^ 2) - p ^ 2 * (2 - p) ^ 2 =
          2 * x ^ 4 * (1 - x) ^ 4 *
            (-x ^ 8 + 4 * x ^ 7 - 30 * x ^ 6 + 76 * x ^ 5 - 73 * x ^ 4 + 24 * x ^ 3 + 8) := by
        dsimp [p, q, t]; ring
      have hpos : 0 ≤ 2 * x ^ 4 * (1 - x) ^ 4 *
          (-x ^ 8 + 4 * x ^ 7 - 30 * x ^ 6 + 76 * x ^ 5 - 73 * x ^ 4 + 24 * x ^ 3 + 8) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx0 4))
          (pow_nonneg (sub_nonneg.mpr hx1) 4)) (bernstein_poly_eight_pos hx0 hx1)
      linarith
    | succ m ih =>
      have hpow : ∀ z : ℝ, z ^ (2 ^ (m + 1)) = (z ^ (2 ^ m)) ^ 2 := fun z ↦ by
        rw [pow_succ, pow_mul]
      rw [hpow p, hpow q]
      have hsq : ∀ u : ℝ, ((u ^ 2) ^ 2) * (2 - u ^ 2) ^ 2 = u ^ 4 * (2 - u ^ 2) ^ 2 := fun _ ↦ by
        ring
      have hsq' : ∀ u : ℝ, ((u ^ 2) ^ 2) * (2 - (u ^ 2) ^ 2) = u ^ 4 * (2 - u ^ 4) := fun _ ↦ by
        ring
      rw [hsq, hsq']
      exact step_sq_ineq_zero_one_zero (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
        (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1) ih
  linarith [hind k]

end AsymmetricBecPO

/-! ### 2. Block-power and count-dominated BEC partial orders -/

section BlockPowerBecPO

private lemma bernoulli_pow_two_pow_lt_half (p : ℕ) (hp : 1 ≤ p) :
    (1 - (1 / 2 : ℝ) ^ p) ^ (2 ^ p) < 1 / 2 := by
  let N : ℝ := (2 : ℝ) ^ p
  have hN2 : (2 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hp : 2 ^ 1 ≤ 2 ^ p)
  have hNm1 : 0 < N - 1 := by linarith
  have ha : -2 ≤ 1 / (N - 1) := by linarith [div_nonneg zero_le_one hNm1.le]
  have hbern := one_add_mul_le_pow ha (2 ^ p)
  have hgt : (2 : ℝ) < (1 + 1 / (N - 1)) ^ (2 ^ p) := by
    have hcast : ((2 ^ p : ℕ) : ℝ) = N := by push_cast [N]; rfl
    rw [hcast] at hbern
    have hlt2 : (2 : ℝ) < 1 + N * (1 / (N - 1)) := by
      have : 1 + N * (1 / (N - 1)) - 2 = 1 / (N - 1) := by
        field_simp [hNm1.ne']
        ring
      linarith [div_pos one_pos hNm1]
    exact hlt2.trans_le hbern
  have hinv_eq : (1 - (1 / 2 : ℝ) ^ p) ^ (2 ^ p) = ((1 + 1 / (N - 1)) ^ (2 ^ p))⁻¹ := by
    rw [← inv_pow]
    congr 1
    have hN0 : (2 : ℝ) ^ p ≠ 0 := by positivity
    have hN1 : (2 : ℝ) ^ p - 1 ≠ 0 := by dsimp [N] at hNm1; linarith
    dsimp [N]
    rw [one_div, inv_pow]
    field_simp [hN0, hN1]
    ring
  rw [hinv_eq, one_div (2 : ℝ)]
  exact inv_strictAnti₀ (by norm_num) hgt

private lemma bernoulli_half_pow_gt_half (p : ℕ) (hp : 2 ≤ p) :
    (1 / 2 : ℝ) < (1 - (1 / 2 : ℝ) ^ p) ^ (2 ^ (p - 1)) := by
  let a : ℝ := (1 / 2 : ℝ) ^ p
  let k : ℕ := 2 ^ (p - 1)
  have hk2 : 2 ≤ k := by
    dsimp [k]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ p - 1)
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    dsimp [a]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hka : (k : ℝ) * a = 1 / 2 := by
    dsimp [k, a]
    have hp_eq : (2 : ℝ) ^ p = (k : ℝ) * 2 := by
      dsimp [k]
      rw [show (2 : ℝ) ^ p = (2 : ℝ) ^ ((p - 1) + 1) by congr 1; omega, pow_succ]
      push_cast
      rfl
    rw [one_div, inv_pow, hp_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hsplit : (1 - a) ^ k = (1 - a) ^ 2 * (1 - a) ^ (k - 2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  have hbern : 1 - ((k - 2 : ℕ) : ℝ) * a ≤ (1 - a) ^ (k - 2) := by
    have h1 := one_add_mul_le_pow (a := -a) (by linarith) (k - 2)
    simpa [sub_eq_add_neg, mul_neg] using h1
  have hsq : (1 - a) ^ 2 = 1 - 2 * a + a ^ 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left hbern (sq_nonneg (1 - a))
  have hexp : (1 - 2 * a + a ^ 2) * (1 - ((k - 2 : ℕ) : ℝ) * a) =
      1 - (k : ℝ) * a + a ^ 2 * (1 + ((k - 2 : ℕ) : ℝ) * (2 - a)) := by
    have hkc : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
    rw [hkc]
    ring
  have hpos : 0 < a ^ 2 * (1 + ((k - 2 : ℕ) : ℝ) * (2 - a)) := by
    have : 0 ≤ ((k - 2 : ℕ) : ℝ) * (2 - a) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact mul_pos (sq_pos_of_pos ha0) (by linarith)
  calc
    (1 / 2 : ℝ) = 1 - (k : ℝ) * a := by linarith
    _ < 1 - (k : ℝ) * a + a ^ 2 * (1 + ((k - 2 : ℕ) : ℝ) * (2 - a)) := by linarith
    _ = (1 - a) ^ 2 * (1 - ((k - 2 : ℕ) : ℝ) * a) := by rw [← hexp, ← hsq]
    _ ≤ (1 - a) ^ 2 * (1 - a) ^ (k - 2) := hmul
    _ = (1 - a) ^ k := hsplit.symm

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (p : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 p, f j = ∑ k ∈ Finset.range p, f (k + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hIcc : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma two_dvd_nat_mul_pred (r : ℕ) : (2 : ℤ) ∣ (r : ℤ) * ((r : ℤ) - 1) := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨t * (2 * t - 1), ?_⟩; push_cast; ring
  · refine ⟨(2 * t + 1) * t, ?_⟩; push_cast; ring

private lemma sum_Ico_one_int (r : ℕ) :
    ∑ j ∈ Finset.Ico 1 r, (j : ℤ) = (r : ℤ) * ((r : ℤ) - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have hI : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]
      obtain ⟨q₁, hq₁⟩ := two_dvd_nat_mul_pred r
      obtain ⟨q₂, hq₂⟩ := two_dvd_nat_mul_pred (r + 1)
      rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      have hdiff : 2 * q₂ - 2 * q₁ = 2 * (r : ℤ) := by
        rw [← hq₂, ← hq₁]; push_cast; ring
      omega

private lemma sum_g_full_eq_zero (r : ℕ) :
    ∑ j ∈ Finset.Ico 1 r, (6 * (j : ℤ) * ((r : ℤ) - j) - (r : ℤ) * ((r : ℤ) + 1)) = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have h1r : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hIco : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hstep : ∑ j ∈ Finset.Ico 1 r,
          (6 * (j : ℤ) * (((r + 1 : ℕ) : ℤ) - j) -
            ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1)) =
          (∑ j ∈ Finset.Ico 1 r, (6 * (j : ℤ) * ((r : ℤ) - j) - (r : ℤ) * ((r : ℤ) + 1))) +
            ∑ j ∈ Finset.Ico 1 r, (6 * (j : ℤ) - 2 * ((r : ℤ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring
      rw [hstep, ih, zero_add, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1r, Nat.cast_one, sum_Ico_one_int]
      push_cast
      obtain ⟨q, hq⟩ := two_dvd_nat_mul_pred r
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hq' : 6 * q = 3 * ((r : ℤ) * ((r : ℤ) - 1)) := by rw [hq]; ring
      linarith [hq']

private lemma coeff_phi_deriv2_nonneg (p r : ℕ) (hr2 : 2 ≤ r) (hr2p : r ≤ 2 * p) :
    (0 : ℤ) ≤ ∑ j ∈ (Finset.Icc 1 p).filter (fun j ↦ 1 ≤ r - j ∧ r - j ≤ p),
      (6 * (j : ℤ) * ((r : ℤ) - j) - (r : ℤ) * ((r : ℤ) + 1)) := by
  let g : ℕ → ℤ := fun j ↦ 6 * (j : ℤ) * ((r : ℤ) - j) - (r : ℤ) * ((r : ℤ) + 1)
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ r - a → g a ≤ g b := fun a b hab hbr ↦ by
    dsimp [g]
    have ha' : (a : ℤ) ≤ b := Int.ofNat_le.mpr hab
    have hb' : (b : ℤ) ≤ (r : ℤ) - a := by omega
    nlinarith
  by_cases hrp : r ≤ p + 1
  · have hset : (Finset.Icc 1 p).filter (fun j ↦ 1 ≤ r - j ∧ r - j ≤ p) = Finset.Ico 1 r := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hset]
    exact (sum_g_full_eq_zero r).ge
  · let a : ℕ := r - p
    have hset : (Finset.Icc 1 p).filter (fun j ↦ 1 ≤ r - j ∧ r - j ≤ p) = Finset.Icc a p := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset]
    by_cases hga : 0 ≤ g a
    · exact Finset.sum_nonneg fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact hga.trans (hmono a j hj.1 (by omega))
    · have hga_lt : g a < 0 := lt_of_not_ge hga
      have hsplit : Finset.Ico 1 r = Finset.Icc a p ∪ (Finset.Ico 1 a ∪ Finset.Ico (p + 1) r) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj1 : Disjoint (Finset.Icc a p) (Finset.Ico 1 a ∪ Finset.Ico (p + 1) r) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hj1 hj2; omega
      have hdisj2 : Disjoint (Finset.Ico 1 a) (Finset.Ico (p + 1) r) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Ico] at hj1 hj2; omega
      have htot := sum_g_full_eq_zero r
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2] at htot
      have hleft : ∑ j ∈ Finset.Ico 1 a, g j ≤ 0 := Finset.sum_nonpos fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact (hmono j a hj.2.le (by omega)).trans hga_lt.le
      have hright : ∑ j ∈ Finset.Ico (p + 1) r, g j ≤ 0 := Finset.sum_nonpos fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hsym : g (r - j) = g j := by
          dsimp [g]; rw [Nat.cast_sub hj.2.le]; ring
        rw [← hsym]
        exact (hmono (r - j) a (by omega) (by omega)).trans hga_lt.le
      linarith

private lemma recip_pow_sum_deriv2_nonneg (p : ℕ) {s : ℝ} (hs0 : 0 < s) :
    0 ≤ 2 * (∑ k ∈ Finset.range p, -((k + 1 : ℝ)) * s⁻¹ ^ (k + 2)) ^ 2 -
      (∑ k ∈ Finset.range p, s⁻¹ ^ (k + 1)) *
        (∑ k ∈ Finset.range p, (k + 1 : ℝ) * (k + 2 : ℝ) * s⁻¹ ^ (k + 3)) := by
  let u : ℝ := ∑ k ∈ Finset.range p, s⁻¹ ^ (k + 1)
  let u' : ℝ := ∑ k ∈ Finset.range p, -((k + 1 : ℝ)) * s⁻¹ ^ (k + 2)
  let u'' : ℝ := ∑ k ∈ Finset.range p, (k + 1 : ℝ) * (k + 2 : ℝ) * s⁻¹ ^ (k + 3)
  change 0 ≤ 2 * u' ^ 2 - u * u''
  let y : ℝ := s⁻¹
  have hy_tu : s * u' = - ∑ j ∈ Finset.Icc 1 p, (j : ℝ) * y ^ j := by
    dsimp [u', y]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : s * y ^ (k + 2) = y ^ (k + 1) := by
      dsimp [y]; rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
    dsimp [y] at hpow
    push_cast
    calc
      s * (-((k : ℝ) + 1) * s⁻¹ ^ (k + 2)) = -((k : ℝ) + 1) * (s * s⁻¹ ^ (k + 2)) := by ring
      _ = -((k : ℝ) + 1) * s⁻¹ ^ (k + 1) := by rw [hpow]
      _ = -(((k : ℝ) + 1) * s⁻¹ ^ (k + 1)) := by ring
  have hy_u : u = ∑ j ∈ Finset.Icc 1 p, y ^ j := by
    dsimp [u, y]; rw [sum_Icc_one_eq_sum_range]
  have hy_t2u : s ^ 2 * u'' = ∑ k ∈ Finset.Icc 1 p, (k : ℝ) * ((k : ℝ) + 1) * y ^ k := by
    dsimp [u'', y]
    rw [Finset.mul_sum, sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : s ^ 2 * y ^ (k + 3) = y ^ (k + 1) := by
      dsimp [y]; rw [show k + 3 = 2 + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hs0.ne', one_pow, one_mul]
    push_cast
    have : s ^ 2 * (((k : ℝ) + 1) * ((k : ℝ) + 2) * y ^ (k + 3)) =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * (s ^ 2 * y ^ (k + 3)) := by ring
    rw [this, hpow]; ring
  have hsq : (∑ j ∈ Finset.Icc 1 p, (j : ℝ) * y ^ j) ^ 2 =
      ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p, (j : ℝ) * (k : ℝ) * y ^ (j + k) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]; ring
  have hprod : (∑ j ∈ Finset.Icc 1 p, y ^ j) *
      (∑ k ∈ Finset.Icc 1 p, (k : ℝ) * ((k : ℝ) + 1) * y ^ k) =
      ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p,
        (((j : ℝ) * ((j : ℝ) + 1) + (k : ℝ) * ((k : ℝ) + 1)) / 2) * y ^ (j + k) := by
    have h1 : (∑ j ∈ Finset.Icc 1 p, y ^ j) *
        (∑ k ∈ Finset.Icc 1 p, (k : ℝ) * ((k : ℝ) + 1) * y ^ k) =
        ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p, ((k : ℝ) * ((k : ℝ) + 1)) * y ^ (j + k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]; ring
    have h2 : (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p,
          ((k : ℝ) * ((k : ℝ) + 1)) * y ^ (j + k)) =
        ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p,
          ((j : ℝ) * ((j : ℝ) + 1)) * y ^ (j + k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [add_comm j k]
    calc
      (∑ j ∈ Finset.Icc 1 p, y ^ j) *
          (∑ k ∈ Finset.Icc 1 p, (k : ℝ) * ((k : ℝ) + 1) * y ^ k)
        = (1 / 2 : ℝ) *
            ((∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p, ((j : ℝ) * ((j : ℝ) + 1)) * y ^ (j + k)) +
              (∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p,
                ((k : ℝ) * ((k : ℝ) + 1)) * y ^ (j + k))) := by rw [h1, h2]; ring
      _ = ∑ j ∈ Finset.Icc 1 p, ∑ k ∈ Finset.Icc 1 p,
            (((j : ℝ) * ((j : ℝ) + 1) + (k : ℝ) * ((k : ℝ) + 1)) / 2) * y ^ (j + k) := by
            simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hnum_eq : 2 * s ^ 2 * (2 * u' ^ 2 - u * u'') =
      ∑ r ∈ Finset.Icc 2 (2 * p),
        ((∑ j ∈ (Finset.Icc 1 p).filter (fun j ↦ 1 ≤ r - j ∧ r - j ≤ p),
          (6 * (j : ℤ) * ((r : ℤ) - j) - (r : ℤ) * ((r : ℤ) + 1)) : ℤ) : ℝ) *
          y ^ r := by
    have hmul_lhs : 2 * s ^ 2 * (2 * u' ^ 2 - u * u'') =
        4 * (s * u') ^ 2 - 2 * (u * (s ^ 2 * u'')) := by ring
    rw [hmul_lhs, hy_tu, hy_u, hy_t2u, neg_sq, hsq, hprod, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hterm_id : (∑ j ∈ Finset.Icc 1 p,
        (4 * (∑ k ∈ Finset.Icc 1 p, (j : ℝ) * (k : ℝ) * y ^ (j + k)) -
          2 * ∑ k ∈ Finset.Icc 1 p,
            (((j : ℝ) * ((j : ℝ) + 1) + (k : ℝ) * ((k : ℝ) + 1)) / 2) * y ^ (j + k))) =
        ∑ jk ∈ Finset.Icc 1 p ×ˢ Finset.Icc 1 p,
          (6 * (jk.1 : ℝ) * (jk.2 : ℝ) -
            ((jk.1 : ℝ) + jk.2) * ((jk.1 : ℝ) + jk.2 + 1)) * y ^ (jk.1 + jk.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hterm_id]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 p ×ˢ Finset.Icc 1 p)
      (t := Finset.Icc 2 (2 * p)) (g := fun jk : ℕ × ℕ ↦ jk.1 + jk.2)
      (f := fun jk : ℕ × ℕ ↦ (6 * (jk.1 : ℝ) * (jk.2 : ℝ) -
        ((jk.1 : ℝ) + jk.2) * ((jk.1 : ℝ) + jk.2 + 1)) * y ^ (jk.1 + jk.2))
      (fun jk hjk ↦ by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hjk
        rw [Finset.mem_Icc]; omega)
    rw [← hfib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun jk _ ↦ jk.1)
      (fun jk hjk ↦ by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hjk
        rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨hjk.1.1, by omega, by omega⟩)
      (fun jk₁ hjk₁ jk₂ hjk₂ heq ↦ by
        rw [Finset.mem_filter] at hjk₁ hjk₂; ext <;> omega)
      (fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        refine ⟨(j, r - j), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hj.1, hj.2⟩, by omega⟩)
      (fun jk hjk ↦ by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hjk
        have hsum : jk.1 + jk.2 = r := hjk.2
        have hsub : (jk.2 : ℝ) = (r : ℝ) - (jk.1 : ℝ) := by
          have : (jk.1 : ℝ) + (jk.2 : ℝ) = (r : ℝ) := by exact_mod_cast hsum
          linarith
        rw [hsum]
        push_cast
        rw [hsub]
        ring)
  have hsum_nn : 0 ≤ 2 * s ^ 2 * (2 * u' ^ 2 - u * u'') := by
    rw [hnum_eq]
    refine Finset.sum_nonneg fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    refine mul_nonneg ?_ (pow_nonneg (inv_nonneg.mpr hs0.le) _)
    exact_mod_cast coeff_phi_deriv2_nonneg p r hr.1 hr.2
  exact nonneg_of_mul_nonneg_right hsum_nn (by positivity)

private lemma recip_pow_sum_convex_bound (p : ℕ) (hp : 1 ≤ p) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 / ((2 : ℝ) ^ p - 1) ≤
      t ^ p * (1 - t) / (1 - t ^ p) + (1 - t) ^ p * t / (1 - (1 - t) ^ p) := by
  let u : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range p, s⁻¹ ^ (k + 1)
  let u' : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range p, -((k + 1 : ℝ)) * s⁻¹ ^ (k + 2)
  let u'' : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range p, (k + 1 : ℝ) * (k + 2 : ℝ) * s⁻¹ ^ (k + 3)
  let φ : ℝ → ℝ := fun s ↦ (u s)⁻¹
  let φ' : ℝ → ℝ := fun s ↦ -(u' s) / (u s) ^ 2
  let φ'' : ℝ → ℝ := fun s ↦ (2 * (u' s) ^ 2 - u s * u'' s) / (u s) ^ 3
  have hu_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < u s := fun s hs ↦
    Finset.sum_pos (fun k _ ↦ pow_pos (inv_pos.mpr hs.1) (k + 1)) ⟨0, Finset.mem_range.mpr hp⟩
  have hu_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' s) s := fun s hs ↦ by
    have hs0 : s ≠ 0 := hs.1.ne'
    have hterm : ∀ k ∈ Finset.range p,
        HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ (k + 1)) (-((k + 1 : ℝ)) * s⁻¹ ^ (k + 2)) s := fun k _ ↦ by
      exact ((hasDerivAt_inv hs0).pow (k + 1)).congr_deriv
        (by push_cast; rw [inv_pow, inv_pow]; field_simp [hs0]; ring)
    exact HasDerivAt.fun_sum hterm
  have hu'_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u' (u'' s) s := fun s hs ↦ by
    have hs0 : s ≠ 0 := hs.1.ne'
    have hterm : ∀ k ∈ Finset.range p,
        HasDerivAt (fun x : ℝ ↦ -((k + 1 : ℝ)) * x⁻¹ ^ (k + 2))
          ((k + 1 : ℝ) * (k + 2 : ℝ) * s⁻¹ ^ (k + 3)) s := fun k _ ↦ by
      exact (((hasDerivAt_inv hs0).pow (k + 2)).const_mul (-((k + 1 : ℝ)))).congr_deriv
        (by push_cast; rw [inv_pow, inv_pow]; field_simp [hs0]; ring)
    exact HasDerivAt.fun_sum hterm
  have hφ_cont : ContinuousOn φ (Set.Ioo 0 1) := fun s hs ↦
    (hu_deriv s hs).continuousAt.inv₀ (hu_pos s hs).ne' |>.continuousWithinAt
  have hφ_deriv : ∀ s ∈ interior (Set.Ioo (0 : ℝ) 1),
      HasDerivWithinAt φ (φ' s) (interior (Set.Ioo (0 : ℝ) 1)) s := fun s hs ↦ by
    rw [interior_Ioo] at hs
    exact ((hu_deriv s hs).inv (hu_pos s hs).ne').hasDerivWithinAt
  have hφ'_deriv : ∀ s ∈ interior (Set.Ioo (0 : ℝ) 1),
      HasDerivWithinAt φ' (φ'' s) (interior (Set.Ioo (0 : ℝ) 1)) s := fun s hs ↦ by
    rw [interior_Ioo] at hs
    have hne : (u s) ^ 2 ≠ 0 := pow_ne_zero 2 (hu_pos s hs).ne'
    have hnum : HasDerivAt (fun x ↦ -(u' x)) (-(u'' s)) s := (hu'_deriv s hs).neg
    have hden : HasDerivAt (fun x ↦ (u x) ^ 2) (2 * u s * u' s) s :=
      ((hu_deriv s hs).pow 2).congr_deriv (by push_cast; ring)
    have hdiv := hnum.div hden hne
    have hdiv' : HasDerivAt φ' (φ'' s) s := hdiv.congr_deriv (by
      dsimp [φ'']
      field_simp [(hu_pos s hs).ne']
      ring)
    exact hdiv'.hasDerivWithinAt
  have hφ''_nn : ∀ s ∈ interior (Set.Ioo (0 : ℝ) 1), 0 ≤ φ'' s := fun s hs ↦ by
    rw [interior_Ioo] at hs
    exact div_nonneg (recip_pow_sum_deriv2_nonneg p hs.1) (pow_nonneg (hu_pos s hs).le 3)
  have hconv : ConvexOn ℝ (Set.Ioo 0 1) φ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 1) hφ_cont hφ_deriv hφ'_deriv hφ''_nn
  have hmid := hconv.2 ⟨ht0, ht1⟩ ⟨sub_pos.mpr ht1, by linarith⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hhalf_eq : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (1 - t) = (1 / 2 : ℝ) := by
    rw [smul_eq_mul, smul_eq_mul]; ring
  rw [hhalf_eq] at hmid
  have hφ_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, φ s = s ^ p * (1 - s) / (1 - s ^ p) := fun s hs ↦ by
    dsimp [φ, u]
    have hs0 : s ≠ 0 := hs.1.ne'
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hgeo : (1 - s) * s ^ p * (∑ k ∈ Finset.range p, s⁻¹ ^ (k + 1)) = 1 - s ^ p := by
      have hterm : s ^ p * (∑ k ∈ Finset.range p, s⁻¹ ^ (k + 1)) =
          ∑ k ∈ Finset.range p, s ^ (p - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hadd : p = (p - 1 - k) + (k + 1) := by omega
        rw [hadd, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0), mul_one,
          show p - 1 - k + (k + 1) - 1 - k = p - 1 - k by omega]
      rw [mul_assoc, hterm, Finset.sum_range_reflect (fun k ↦ s ^ k) p]
      have hg := mul_geom_sum s p
      linarith
    have hu_eq : (∑ k ∈ Finset.range p, s⁻¹ ^ (k + 1)) = (1 - s ^ p) / ((1 - s) * s ^ p) := by
      rw [eq_div_iff (mul_ne_zero h1s (pow_ne_zero p hs0))]
      linarith
    rw [hu_eq, inv_div]
    ring
  have hhalf_val : (1 / 2 : ℝ) ^ p * (1 - 1 / 2) / (1 - (1 / 2 : ℝ) ^ p) =
      1 / (2 * ((2 : ℝ) ^ p - 1)) := by
    have h2p : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
    have h2p1 : (2 : ℝ) ^ p - 1 ≠ 0 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p :=
        by exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hp : 2 ^ 1 ≤ 2 ^ p)
      linarith
    rw [one_div, inv_pow]
    field_simp [h2p, h2p1]
    ring
  rw [hφ_eq t ⟨ht0, ht1⟩, hφ_eq (1 - t) ⟨sub_pos.mpr ht1, by linarith⟩,
    hφ_eq (1 / 2) ⟨by norm_num, by norm_num⟩, hhalf_val, smul_eq_mul, smul_eq_mul] at hmid
  rw [sub_sub_cancel] at hmid
  have h2p1 : (2 : ℝ) ^ p - 1 ≠ 0 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p :=
      by exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hp : 2 ^ 1 ≤ 2 ^ p)
    linarith
  have h2mul : 1 / ((2 : ℝ) ^ p - 1) = 2 * (1 / (2 * ((2 : ℝ) ^ p - 1))) := by
    field_simp [h2p1]
  linarith

private lemma log_ratio_bound_of_ge {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ^ p ≤ q)
    {x : ℝ} (hx0 : 0 < x) (hx12 : x ≤ 1 / 2) :
    ((p - 1 : ℕ) : ℝ) * Real.log ((1 - x) / x) ≤
      ((q - 1 : ℕ) : ℝ) * Real.log ((1 - x ^ p) / (1 - (1 - x) ^ p)) := by
  let H : ℝ → ℝ := fun t ↦ Real.log ((1 - t ^ p) / (1 - (1 - t) ^ p)) -
    ((p : ℝ) / ((2 : ℝ) ^ p - 1)) * Real.log ((1 - t) / t)
  let H' : ℝ → ℝ := fun t ↦
    (-((p : ℝ) * t ^ (p - 1)) / (1 - t ^ p) -
      (p : ℝ) * (1 - t) ^ (p - 1) / (1 - (1 - t) ^ p)) -
      ((p : ℝ) / ((2 : ℝ) ^ p - 1)) * (-1 / (1 - t) - t⁻¹)
  have hH_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (H' t) t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ha_pos : 0 < 1 - t ^ p := sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega))
    have hb_pos : 0 < 1 - (1 - t) ^ p :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr ht1.le) (by linarith) (by omega))
    have hc_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hlog1 : HasDerivAt (fun s ↦ Real.log (1 - s ^ p))
        (-((p : ℝ) * t ^ (p - 1)) / (1 - t ^ p)) t :=
      (((hasDerivAt_pow p t).const_sub 1).log ha_pos.ne').congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun s ↦ Real.log (1 - (1 - s) ^ p))
        ((p : ℝ) * (1 - t) ^ (p - 1) / (1 - (1 - t) ^ p)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - (1 - s) ^ p) ((p : ℝ) * (1 - t) ^ (p - 1)) t :=
        ((h1.pow p).const_sub 1).congr_deriv (by ring)
      exact (h2.log hb_pos.ne').congr_deriv (by ring)
    have hlog3 : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t :=
      (((hasDerivAt_id t).const_sub 1).log hc_pos.ne').congr_deriv (by simp only [id_eq])
    have hcomb := (hlog1.sub hlog2).sub ((hlog3.sub (Real.hasDerivAt_log ht0.ne')).const_mul
      ((p : ℝ) / ((2 : ℝ) ^ p - 1)))
    refine hcomb.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht0, eventually_lt_nhds ht1] with s hs0 hs1
    have ha' : 0 < 1 - s ^ p := sub_pos.mpr (pow_lt_one₀ hs0.le hs1 (by omega))
    have hb' : 0 < 1 - (1 - s) ^ p :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hs1.le) (by linarith) (by omega))
    dsimp [H]
    rw [Real.log_div ha'.ne' hb'.ne', Real.log_div (sub_pos.mpr hs1).ne' hs0.ne']
  have hH_cont : ContinuousOn H (Set.Ioc 0 (1 / 2)) := fun t ht ↦
    (hH_hasDeriv t ⟨ht.1, ht.2.trans_lt (by norm_num)⟩).continuousAt.continuousWithinAt
  have hH_deriv : DifferentiableOn ℝ H (interior (Set.Ioc 0 (1 / 2))) := fun t ht ↦ by
    rw [interior_Ioc] at ht
    exact (hH_hasDeriv t ⟨ht.1, ht.2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
  have hH_nonpos : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)), deriv H t ≤ 0 := fun t ht ↦ by
    rw [interior_Ioc] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2.trans (by norm_num)
    have ha_pos : 0 < 1 - t ^ p := sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega))
    have hb_pos : 0 < 1 - (1 - t) ^ p :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr ht1.le) (by linarith) (by omega))
    have hc_pos : 0 < 1 - t := sub_pos.mpr ht1
    rw [(hH_hasDeriv t ⟨ht0, ht1⟩).deriv]
    dsimp [H']
    have hrec := recip_pow_sum_convex_bound p (by omega) ht0 ht1
    have hmul := mul_le_mul_of_nonneg_left hrec (by positivity : (0 : ℝ) ≤ (p : ℝ) / (t * (1 - t)))
    have hLHS : (p : ℝ) / (t * (1 - t)) * (1 / ((2 : ℝ) ^ p - 1)) =
        -((p : ℝ) / ((2 : ℝ) ^ p - 1) * (-1 / (1 - t) - t⁻¹)) := by
      field_simp [ht0.ne', hc_pos.ne']; ring
    have hRHS : (p : ℝ) / (t * (1 - t)) *
        (t ^ p * (1 - t) / (1 - t ^ p) + (1 - t) ^ p * t / (1 - (1 - t) ^ p)) =
        ((p : ℝ) * t ^ (p - 1)) / (1 - t ^ p) +
          (p : ℝ) * (1 - t) ^ (p - 1) / (1 - (1 - t) ^ p) := by
      have hp_t : t ^ p = t * t ^ (p - 1) := by rw [← pow_succ', show p - 1 + 1 = p by omega]
      have hp_1t : (1 - t) ^ p = (1 - t) * (1 - t) ^ (p - 1) := by
        rw [← pow_succ', show p - 1 + 1 = p by omega]
      rw [hp_t, hp_1t]
      field_simp [ht0.ne', hc_pos.ne', ha_pos.ne', hb_pos.ne']
    rw [neg_div]
    linarith
  have hanti : AntitoneOn H (Set.Ioc 0 (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2)) hH_cont hH_deriv hH_nonpos
  have hH_half : H (1 / 2) = 0 := by dsimp [H]; norm_num
  have hHx : 0 ≤ H x := hH_half ▸ hanti ⟨hx0, hx12⟩ ⟨by norm_num, le_rfl⟩ hx12
  have hlog_ge : ((p : ℝ) / ((2 : ℝ) ^ p - 1)) * Real.log ((1 - x) / x) ≤
      Real.log ((1 - x ^ p) / (1 - (1 - x) ^ p)) := by dsimp [H] at hHx; linarith
  have h2p1_pos : (0 : ℝ) < (2 : ℝ) ^ p - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p :=
      by exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ p))
    linarith
  have hq1_ge : (2 : ℝ) ^ p - 1 ≤ ((q - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ q := le_trans Nat.one_le_two_pow hq
    rw [Nat.cast_sub h1, Nat.cast_one]
    have : (2 : ℝ) ^ p ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hlog_ratio_nn : 0 ≤ Real.log ((1 - x ^ p) / (1 - (1 - x) ^ p)) := by
    refine Real.log_nonneg ?_
    have hle : (1 - x) ^ p ≥ x ^ p := pow_le_pow_left₀ hx0.le (by linarith) p
    have hden : 0 < 1 - (1 - x) ^ p :=
      sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) (by omega))
    rw [le_div_iff₀ hden, one_mul]
    linarith
  have hlog_x_nn : 0 ≤ Real.log ((1 - x) / x) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hx0, one_mul]
    linarith
  have hstep1 : (p : ℝ) * Real.log ((1 - x) / x) ≤
      ((2 : ℝ) ^ p - 1) * Real.log ((1 - x ^ p) / (1 - (1 - x) ^ p)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge h2p1_pos.le
    have hid : ((2 : ℝ) ^ p - 1) * (p / ((2 : ℝ) ^ p - 1) * Real.log ((1 - x) / x)) =
        p * Real.log ((1 - x) / x) := by field_simp [h2p1_pos.ne']
    linarith
  have hstep2 : ((p - 1 : ℕ) : ℝ) * Real.log ((1 - x) / x) ≤ (p : ℝ) * Real.log ((1 - x) / x) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) hlog_x_nn
  have hstep3 : ((2 : ℝ) ^ p - 1) * Real.log ((1 - x ^ p) / (1 - (1 - x) ^ p)) ≤
      ((q - 1 : ℕ) : ℝ) * Real.log ((1 - x ^ p) / (1 - (1 - x) ^ p)) :=
    mul_le_mul_of_nonneg_right hq1_ge hlog_ratio_nn
  linarith

private lemma one_rep_zero_rep_half_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ^ m ≤ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) :
    (1 - (1 - x) ^ (2 ^ m)) ^ (2 ^ n) + (1 - x ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 := by
  let p : ℕ := 2 ^ m
  let q : ℕ := 2 ^ n
  have hp2 : 2 ≤ p := by
    dsimp [p]
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm : 2 ^ 1 ≤ 2 ^ m)
  have hq_ge : 2 ^ p ≤ q := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
  let f : ℝ → ℝ := fun t ↦ (1 - (1 - t) ^ p) ^ q + (1 - t ^ p) ^ q
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := Continuous.continuousOn (by fun_prop)
  have hf_deriv : DifferentiableOn ℝ f (interior (Set.Icc 0 (1 / 2))) := fun t _ ↦
    (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
  have hf_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), deriv f t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have ht12 : t < 1 / 2 := ht.2
    have ht1 : t < 1 := ht12.trans (by norm_num)
    have hlog := log_ratio_bound_of_ge hp2 hq_ge ht0 ht12.le
    have ha_pos : 0 < 1 - t ^ p := sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega))
    have hb_pos : 0 < 1 - (1 - t) ^ p :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr ht1.le) (by linarith) (by omega))
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    rw [← Real.log_pow, ← Real.log_pow,
      Real.log_le_log_iff (pow_pos (div_pos h1t_pos ht0) _)
        (pow_pos (div_pos ha_pos hb_pos) _),
      div_pow, div_pow, div_le_div_iff₀ (pow_pos ht0 _) (pow_pos hb_pos _)] at hlog
    have hderiv_t : HasDerivAt f
        ((q : ℝ) * (p : ℝ) *
          ((1 - (1 - t) ^ p) ^ (q - 1) * (1 - t) ^ (p - 1) -
            (1 - t ^ p) ^ (q - 1) * t ^ (p - 1))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - (1 - s) ^ p) ((p : ℝ) * (1 - t) ^ (p - 1)) t :=
        ((((hasDerivAt_id t).const_sub 1).pow p).const_sub 1).congr_deriv
          (by simp only [id_eq]; ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - (1 - s) ^ p) ^ q)
          ((q : ℝ) * (1 - (1 - t) ^ p) ^ (q - 1) * ((p : ℝ) * (1 - t) ^ (p - 1))) t :=
        (ha.pow q).congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ ↦ 1 - s ^ p) (-((p : ℝ) * t ^ (p - 1))) t :=
        ((hasDerivAt_pow p t).const_sub 1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s ^ p) ^ q)
          ((q : ℝ) * (1 - t ^ p) ^ (q - 1) * (-((p : ℝ) * t ^ (p - 1)))) t :=
        (hb.pow q).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by ring)
    rw [hderiv_t.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg p)) (sub_nonpos.mpr (by linarith))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hf_cont hf_deriv hf_nonpos
  have hf0 : f 0 = 1 := by
    dsimp [f]
    simp [zero_pow (by omega : p ≠ 0), zero_pow (by positivity : q ≠ 0)]
  have hx := hanti ⟨le_rfl, by norm_num⟩ ⟨hx0, hx12⟩ hx0
  rwa [hf0] at hx

/-- Block-power BEC partial order characterization (Lin–Wang 2023):
$1^m 0^n \preceq_{\mathrm{BEC}} 0^m 1^n \iff (1 - 1/2^{2^m})^{2^n} \le 1/2$. -/
theorem polarBecLE_one_rep_zero_rep_iff (m n : ℕ) :
    PolarBecLE (List.replicate m true ++ List.replicate n false)
      (List.replicate m false ++ List.replicate n true) ↔
      (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 / 2 := by
  have hL : ∀ x : ℝ,
      polarBecPoly (List.replicate m true ++ List.replicate n false) x =
        1 - (1 - x ^ (2 ^ m)) ^ (2 ^ n) := fun x ↦ by
    rw [polarBecPoly_append, polarBecPoly_replicate_true, polarBecPoly_replicate_false]
  have hR : ∀ x : ℝ,
      polarBecPoly (List.replicate m false ++ List.replicate n true) x =
        (1 - (1 - x) ^ (2 ^ m)) ^ (2 ^ n) := fun x ↦ by
    rw [polarBecPoly_append, polarBecPoly_replicate_false, polarBecPoly_replicate_true]
  constructor
  · intro h
    rw [polarBecLE_def] at h
    have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    rw [hL, hR] at hhalf
    norm_num at hhalf
    linarith
  · intro hcond
    rw [polarBecLE_def]
    intro x hx0 hx1
    rw [hL, hR]
    suffices hsum : (1 - (1 - x) ^ (2 ^ m)) ^ (2 ^ n) + (1 - x ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 by
      linarith
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [pow_zero, pow_one, sub_sub_cancel]
      have hx_le : x ^ (2 ^ n) ≤ x := pow_le_of_le_one hx0 hx1 (by positivity)
      have h1x_le : (1 - x) ^ (2 ^ n) ≤ 1 - x :=
        pow_le_of_le_one (sub_nonneg.mpr hx1) (by linarith) (by positivity)
      linarith
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hp2 : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm1
      have hmn : 2 ^ m ≤ n := by
        by_contra hn
        push Not at hn
        have hnle : n ≤ 2 ^ m - 1 := by omega
        have hqle : 2 ^ n ≤ 2 ^ (2 ^ m - 1) := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnle
        have hbase0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (2 ^ m) := by
          have : (1 / 2 : ℝ) ^ (2 ^ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hbase1 : 1 - (1 / 2 : ℝ) ^ (2 ^ m) ≤ 1 := by
          have : 0 ≤ (1 / 2 : ℝ) ^ (2 ^ m) := by positivity
          linarith
        have hpow_le : (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ (2 ^ m - 1)) ≤
            (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ n) :=
          pow_le_pow_of_le_one hbase0 hbase1 hqle
        have hgt := bernoulli_half_pow_gt_half (2 ^ m) hp2
        linarith
      by_cases hx12 : x ≤ 1 / 2
      · exact one_rep_zero_rep_half_le hm1 hmn hx0 hx12
      · have hsym := one_rep_zero_rep_half_le hm1 hmn (sub_nonneg.mpr hx1) (by linarith)
        rw [sub_sub_cancel, add_comm] at hsym
        exact hsym

private lemma list_count_true_add_false (α : List Bool) :
    α.count true + α.count false = α.length := by
  induction α with
  | nil => simp
  | cons b α ih => cases b <;> simp <;> omega

/-- Count-dominated BEC partial order: if $|\alpha| = |\gamma| = n$ with $k = n_0(\alpha)$ zeros,
$2^k + k \le n$, and $n_0(\gamma) \ge n - k$, then $\gamma \preceq_{\mathrm{BEC}} \alpha$. -/
theorem polarBecLE_of_count_le {α γ : List Bool} (hlen : α.length = γ.length)
    (h2k : 2 ^ (α.count false) + α.count false ≤ α.length)
    (hcount : α.length - α.count false ≤ γ.count false) :
    PolarBecLE γ α := by
  let n : ℕ := α.length
  let k : ℕ := α.count false
  let p1 : List Bool := List.replicate k true ++ List.replicate (n - k) false
  let p2 : List Bool := List.replicate k false ++ List.replicate (n - k) true
  have hα_sum := list_count_true_add_false α
  have hγ_sum := list_count_true_add_false γ
  have hbec1 : PolarBecLE γ p1 := polarBecLE_of_channelDegraded fun hε0 hε1 ↦ by
    refine channelDegraded_trans (polarChannel_degraded_count_upper (becChannel _ hε0 hε1) γ) ?_
    exact polarChannel_degraded_rep_true_false_of_le (becChannel _ hε0 hε1) (by dsimp [n]; omega)
      (by dsimp [k, n] at hcount ⊢; omega)
  have hbec3 : PolarBecLE p2 α := polarBecLE_of_channelDegraded fun hε0 hε1 ↦ by
    have h3 := polarChannel_degraded_count_lower (becChannel _ hε0 hε1) α
    rwa [show α.count true = n - k by dsimp [k, n]; omega] at h3
  have hbec2 : PolarBecLE p1 p2 := by
    rw [polarBecLE_one_rep_zero_rep_iff]
    have h2k_le : 2 ^ k ≤ n - k := by dsimp [k, n] at h2k ⊢; omega
    have hbase0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (2 ^ k) := by
      have : (1 / 2 : ℝ) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hbase1 : 1 - (1 / 2 : ℝ) ^ (2 ^ k) ≤ 1 := by
      have : 0 ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by positivity
      linarith
    have hpow : (1 - (1 / 2 : ℝ) ^ (2 ^ k)) ^ (2 ^ (n - k)) ≤
        (1 - (1 / 2 : ℝ) ^ (2 ^ k)) ^ (2 ^ (2 ^ k)) :=
      pow_le_pow_of_le_one hbase0 hbase1 (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h2k_le)
    exact hpow.trans (bernoulli_pow_two_pow_lt_half (2 ^ k) (Nat.one_le_two_pow)).le
  exact polarBecLE_trans hbec1 (polarBecLE_trans hbec2 hbec3)

end BlockPowerBecPO

end InformationTheory

end

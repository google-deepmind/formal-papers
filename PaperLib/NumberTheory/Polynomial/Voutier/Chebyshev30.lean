/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Chebyshev's 30-Identity and Explicit Prime Bounds

This module proves elementary tight Stirling bounds for `log (n!)` and Chebyshev's classic
30-identity bounds for the Chebyshev functions `ψ` and `θ`, together with a discrete Abel summation
identity for `∑ p ≤ X, p * log p` and explicit linear bounds on `θ` used in the asymptotic regime
of Voutier's Corollary 2 lower bound for the Mahler measure.

## Main results

- `PaperLib.NumberField.Voutier.log_factorial_le_stirling` and
  `PaperLib.NumberField.Voutier.log_factorial_ge_stirling`: for all `n ≥ 1`,
  `(n + 1 / 2) * log n - n + 3 / 4 ≤ log (n!) ≤ (n + 1 / 2) * log n - n + 1`.
- `PaperLib.NumberField.Voutier.chebC30`: Chebyshev's constant
  `log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30 ≈ 0.921292`.
- `PaperLib.NumberField.Voutier.psi_le_cheb30`, `PaperLib.NumberField.Voutier.theta_le_cheb30`,
  and `PaperLib.NumberField.Voutier.theta_ge_cheb30`: explicit Chebyshev-30 bounds on `ψ` and `θ`.
- `PaperLib.NumberField.Voutier.sum_primesLE_mul_log`: discrete Abel identity
  `∑ p ∈ primesLE X, p * log p = X * θ X - ∑ n < X, θ n`.
- `PaperLib.NumberField.Voutier.sum_primes_Ioc_bounds`: explicit linear bounds for
  `P = (primesLE X).filter (fun p => Y < p)` when `2400 ≤ X` and `300 ≤ Y`.

## References

- P. L. Chebyshev (1852), "Mémoire sur les nombres premiers",
  *Journal de Mathématiques Pures et Appliquées* **17** (1852), 366–390.
- P. Voutier (1996), "An effective lower bound for the height of algebraic numbers",
  *Acta Arithmetica* **74** (1996), no. 1, 81–95, `doi:10.4064/aa-74-1-81-95`.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberField.Voutier

open Finset Real
open ArithmeticFunction hiding log id

/-! ### Section 1: Elementary tight Stirling bounds -/

private lemma log_le_sub_inv_div_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 := by
  have hmono : MonotoneOn (fun t : ℝ => (t - t⁻¹) / 2 - Real.log t) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      exact (((continuousAt_id.sub (continuousAt_inv₀ ht0)).div_const 2).sub
        (Real.continuousAt_log ht0)).continuousWithinAt
    · intro t ht
      have ht_gt : (1 : ℝ) < t := Set.mem_Ioi.mp ((interior_Ici (a := (1 : ℝ))) ▸ ht)
      have ht0 : t ≠ 0 := by linarith
      exact ((((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2).sub
        (Real.hasDerivAt_log ht0)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_gt : (1 : ℝ) < t := Set.mem_Ioi.mp ((interior_Ici (a := (1 : ℝ))) ▸ ht)
      have ht0 : t ≠ 0 := by linarith
      have hd : HasDerivAt (fun s : ℝ => (s - s⁻¹) / 2 - Real.log s)
          ((1 - -(t ^ 2)⁻¹) / 2 - t⁻¹) t :=
        (((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).div_const 2).sub (Real.hasDerivAt_log ht0)
      rw [hd.deriv]
      have hsq : ((1 - -(t ^ 2)⁻¹) / 2 - t⁻¹) = (t - 1) ^ 2 / (2 * t ^ 2) := by
        field_simp [ht0]; ring
      rw [hsq]
      positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [inv_one, sub_self, zero_div, Real.log_one] at h0
  linarith

private lemma two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.log t - 2 * (t - 1) / (t + 1)) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      exact ((Real.continuousAt_log ht0).sub
        (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.add continuousAt_const) ht1))).continuousWithinAt
    · intro t ht
      have ht_gt : (1 : ℝ) < t := Set.mem_Ioi.mp ((interior_Ici (a := (1 : ℝ))) ▸ ht)
      have ht0 : t ≠ 0 := by linarith
      have ht1 : t + 1 ≠ 0 := by linarith
      have hnum : HasDerivAt (fun s : ℝ => 2 * (s - 1)) (2 * (1 - 0)) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t 1)).const_mul 2
      have hden : HasDerivAt (fun s : ℝ => s + 1) (1 + 0) t :=
        (hasDerivAt_id t).add (hasDerivAt_const t 1)
      have hd : HasDerivAt (fun s : ℝ => Real.log s - 2 * (s - 1) / (s + 1))
          (t⁻¹ - (2 * (1 - 0) * (t + 1) - 2 * (t - 1) * (1 + 0)) / (t + 1) ^ 2) t :=
        (Real.hasDerivAt_log ht0).sub (hnum.div hden ht1)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_gt : (1 : ℝ) < t := Set.mem_Ioi.mp ((interior_Ici (a := (1 : ℝ))) ▸ ht)
      have ht0 : t ≠ 0 := by linarith
      have ht1 : t + 1 ≠ 0 := by linarith
      have hnum : HasDerivAt (fun s : ℝ => 2 * (s - 1)) (2 * (1 - 0)) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t 1)).const_mul 2
      have hden : HasDerivAt (fun s : ℝ => s + 1) (1 + 0) t :=
        (hasDerivAt_id t).add (hasDerivAt_const t 1)
      have hd : HasDerivAt (fun s : ℝ => Real.log s - 2 * (s - 1) / (s + 1))
          (t⁻¹ - (2 * (1 - 0) * (t + 1) - 2 * (t - 1) * (1 + 0)) / (t + 1) ^ 2) t :=
        (Real.hasDerivAt_log ht0).sub (hnum.div hden ht1)
      rw [hd.deriv]
      have hsq : t⁻¹ - (2 * (1 - 0) * (t + 1) - 2 * (t - 1) * (1 + 0)) / (t + 1) ^ 2 =
          (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
        field_simp [ht0, ht1]; ring
      rw [hsq]
      positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.log_one, sub_self, mul_zero, zero_div] at h0
  linarith

/-- Elementary tight Stirling upper bound: `log(n!) ≤ (n + 1/2) * log n - n + 1` for `n ≥ 1`. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx : (1 : ℝ) ≤ ((k : ℝ) + 1) / k := by
      rw [one_le_div hk_pos]; linarith
    have hstep := two_mul_sub_div_add_le_log hx
    have hstep' : 1 ≤ ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / k) := by
      have hmul : 2 * (((k : ℝ) + 1) / k - 1) / (((k : ℝ) + 1) / k + 1) =
          1 / ((k : ℝ) + 1 / 2) := by
        field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 / 2 ≠ 0)]; ring
      rw [hmul] at hstep
      have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
      calc (1 : ℝ) = ((k : ℝ) + 1 / 2) * (1 / ((k : ℝ) + 1 / 2)) := by
            field_simp [hpos.ne']
        _ ≤ ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / k) :=
            mul_le_mul_of_nonneg_left hstep hpos.le
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep'
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    push_cast
    linarith

private lemma log_factorial_ge_stirling_aux {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1 / 2) * Real.log n - n + 3 / 4 + 1 / (4 * n) ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, mul_one, Nat.factorial_one]
    norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx : (1 : ℝ) ≤ ((k : ℝ) + 1) / k := by
      rw [one_le_div hk_pos]; linarith
    have hstep := log_le_sub_inv_div_two hx
    have hstep' : ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / k) ≤
        1 + 1 / (4 * k) - 1 / (4 * ((k : ℝ) + 1)) := by
      have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
      calc ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / k)
          ≤ ((k : ℝ) + 1 / 2) * ((((k : ℝ) + 1) / k - (((k : ℝ) + 1) / k)⁻¹) / 2) :=
            mul_le_mul_of_nonneg_left hstep hpos.le
        _ = 1 + 1 / (4 * k) - 1 / (4 * ((k : ℝ) + 1)) := by
            field_simp [hk_pos.ne', hk1_pos.ne']; ring
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hstep'
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    push_cast
    have halg : ((k : ℝ) + 1 + 1 / 2) * Real.log ((k : ℝ) + 1) =
        Real.log ((k : ℝ) + 1) + ((k : ℝ) + 1 / 2) * Real.log ((k : ℝ) + 1) := by ring
    have halg2 : ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) =
        ((k : ℝ) + 1 / 2) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1 / 2) * Real.log k := by ring
    linarith

/-- Elementary tight Stirling lower bound: `(n + 1/2) * log n - n + 3/4 ≤ log(n!)` for `n ≥ 1`. -/
theorem log_factorial_ge_stirling {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1 / 2) * Real.log n - n + 3 / 4 ≤ Real.log (n.factorial : ℝ) := by
  have h1 := log_factorial_ge_stirling_aux hn
  have hpos : (0 : ℝ) ≤ 1 / (4 * n) := by positivity
  linarith

/-! ### Section 2: Legendre–von Mangoldt identity and Chebyshev's 30-identity -/

private lemma log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ r ∈ Icc 1 n, ((n / r : ℕ) : ℝ) * Λ r := by
  have hfac : Real.log (n.factorial : ℝ) = ∑ m ∈ Icc 1 n, Real.log m := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
        ih, sum_Icc_succ_top (by omega : 1 ≤ k + 1), add_comm]
  rw [hfac]
  have hvm : ∀ m ∈ Icc 1 n, Real.log (m : ℝ) = ∑ r ∈ m.divisors, Λ r := fun m _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := m)).symm
  rw [sum_congr rfl hvm]
  have hswap :
      ∑ m ∈ Icc 1 n, ∑ r ∈ m.divisors, Λ r =
        ∑ r ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => r ∣ m), Λ r := by
    calc ∑ m ∈ Icc 1 n, ∑ r ∈ m.divisors, Λ r
        = ∑ m ∈ Icc 1 n, ∑ r ∈ (Icc 1 n).filter (fun r => r ∣ m), Λ r := by
          refine sum_congr rfl fun m hm => ?_
          congr 1
          ext r
          simp only [Nat.mem_divisors, mem_filter, mem_Icc]
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          have hmn : m ≤ n := (mem_Icc.mp hm).2
          constructor
          · rintro ⟨hrd, hm0⟩
            have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hrd (by omega)
            have hrn : r ≤ n := (Nat.le_of_dvd (by omega) hrd).trans hmn
            exact ⟨⟨hr1, hrn⟩, hrd⟩
          · rintro ⟨_, hrd⟩
            exact ⟨hrd, by omega⟩
      _ = ∑ m ∈ Icc 1 n, ∑ r ∈ Icc 1 n, if r ∣ m then Λ r else 0 := by
          simp_rw [sum_filter]
      _ = ∑ r ∈ Icc 1 n, ∑ m ∈ Icc 1 n, if r ∣ m then Λ r else 0 := sum_comm
      _ = ∑ r ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => r ∣ m), Λ r := by
          simp_rw [sum_filter]
  rw [hswap]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 1
  have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
  have hbij : ((Icc 1 n).filter (fun m => r ∣ m)).card = (Icc 1 (n / r)).card := by
    refine Finset.card_bij (fun m _ => m / r) ?_ ?_ ?_
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨hm1, hmn⟩, hrd⟩ := hm
      have hpos : 1 ≤ m / r := by
        obtain ⟨q, rfl⟩ := hrd
        have hq : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp at hm1
          · exact hq
        rw [Nat.mul_div_cancel_left q (by omega)]
        exact hq
      exact ⟨hpos, Nat.div_le_div_right hmn⟩
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [mem_filter] at hm₁ hm₂
      have h1 := Nat.mul_div_cancel' hm₁.2
      have h2 := Nat.mul_div_cancel' hm₂.2
      rw [← h1, ← h2, h]
    · intro q hq
      simp only [mem_Icc] at hq
      refine ⟨r * q, ?_, Nat.mul_div_cancel_left q (by omega)⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right r q⟩
      exact (Nat.mul_le_mul_left r hq.2).trans (Nat.mul_div_le n r)
  rw [hbij, Nat.card_Icc]
  simp

/-- Chebyshev's 30-constant `log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30`. -/
noncomputable def chebC30 : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private noncomputable def chebE (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log ((n / 2).factorial : ℝ) -
    Real.log ((n / 3).factorial : ℝ) - Real.log ((n / 5).factorial : ℝ) +
    Real.log ((n / 30).factorial : ℝ)

private def chebG (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma chebG_bounds (q : ℕ) : 0 ≤ chebG q ∧ chebG q ≤ 1 := by
  unfold chebG; omega

private lemma chebG_eq_one {q : ℕ} (h1 : 1 ≤ q) (h5 : q ≤ 5) : chebG q = 1 := by
  unfold chebG; omega

private lemma sum_Icc_div_eq (n k : ℕ) :
    ∑ r ∈ Icc 1 (n / k), (((n / k) / r : ℕ) : ℝ) * Λ r =
      ∑ r ∈ Icc 1 n, (((n / k) / r : ℕ) : ℝ) * Λ r := by
  refine sum_subset (Icc_subset_Icc_right (Nat.div_le_self n k)) fun r hr hrnot => ?_
  simp only [mem_Icc] at hr hrnot
  have hgt : n / k < r := by omega
  rw [Nat.div_eq_of_lt hgt, Nat.cast_zero, zero_mul]

private lemma chebE_eq_sum (n : ℕ) :
    chebE n = ∑ r ∈ Icc 1 n, (chebG (n / r) : ℝ) * Λ r := by
  unfold chebE
  rw [log_factorial_eq_sum_vonMangoldt n, log_factorial_eq_sum_vonMangoldt (n / 2),
    log_factorial_eq_sum_vonMangoldt (n / 3), log_factorial_eq_sum_vonMangoldt (n / 5),
    log_factorial_eq_sum_vonMangoldt (n / 30),
    sum_Icc_div_eq n 2, sum_Icc_div_eq n 3, sum_Icc_div_eq n 5, sum_Icc_div_eq n 30]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hd2 : (n / 2) / r = (n / r) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have hd3 : (n / 3) / r = (n / r) / 3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have hd5 : (n / 5) / r = (n / r) / 5 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have hd30 : (n / 30) / r = (n / r) / 30 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [hd2, hd3, hd5, hd30]
  unfold chebG
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma chebE_le_psi (n : ℕ) : chebE n ≤ Chebyshev.psi n := by
  rw [chebE_eq_sum, Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc]
  simp only [zero_add]
  refine sum_le_sum fun r _ => ?_
  have h1 : (chebG (n / r) : ℝ) ≤ 1 := by exact_mod_cast (chebG_bounds (n / r)).2
  calc (chebG (n / r) : ℝ) * Λ r ≤ 1 * Λ r :=
        mul_le_mul_of_nonneg_right h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = Λ r := one_mul _

private lemma psi_sub_psi_div_six_le_chebE (n : ℕ) :
    Chebyshev.psi n - Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤ chebE n := by
  rw [chebE_eq_sum, Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc, ← Finset.Icc_add_one_left_eq_Ioc]
  simp only [zero_add]
  have hsub :
      ∑ r ∈ Icc 1 n, Λ r - ∑ r ∈ Icc 1 (n / 6), Λ r =
        ∑ r ∈ Icc (n / 6 + 1) n, Λ r := by
    have hpart : Icc 1 (n / 6) ∪ Icc (n / 6 + 1) n = Icc 1 n := by
      ext r; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 (n / 6)) (Icc (n / 6 + 1) n) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; simp only [mem_Icc] at hr1 hr2; omega
    rw [← hpart, sum_union hdisj, add_sub_cancel_left]
  rw [hsub]
  have hsubset : Icc (n / 6 + 1) n ⊆ Icc 1 n := Icc_subset_Icc_left (by omega)
  calc ∑ r ∈ Icc (n / 6 + 1) n, Λ r
      = ∑ r ∈ Icc (n / 6 + 1) n, (chebG (n / r) : ℝ) * Λ r := by
        refine sum_congr rfl fun r hr => ?_
        simp only [mem_Icc] at hr
        have hq1 : 1 ≤ n / r := Nat.div_pos hr.2 (by omega)
        have hq5 : n / r ≤ 5 := by
          by_contra h
          push Not at h
          have : 6 * r ≤ n := by
            have := Nat.mul_div_le n r
            nlinarith
          omega
        rw [chebG_eq_one hq1 hq5, Int.cast_one, one_mul]
    _ ≤ ∑ r ∈ Icc 1 n, (chebG (n / r) : ℝ) * Λ r :=
        sum_le_sum_of_subset_of_nonneg hsubset fun r _ _ =>
          mul_nonneg (by exact_mod_cast (chebG_bounds (n / r)).1)
            ArithmeticFunction.vonMangoldt_nonneg

/-! ### Section 3: Explicit asymptotic bounds on `chebE`, `ψ`, and `θ` -/

private noncomputable def stirlingH (x : ℝ) : ℝ :=
  (x + 1 / 2) * Real.log x - x

private lemma stirlingH_sub_le {m δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 ≤ δ) :
    stirlingH (m + δ) - stirlingH m ≤ δ * Real.log (m + δ) + δ / (2 * m) := by
  have hm_pos : 0 < m := by linarith
  have hmd_pos : 0 < m + δ := by linarith
  have hlog : Real.log ((m + δ) / m) ≤ δ / m := by
    have h := Real.log_le_sub_one_of_pos (div_pos hmd_pos hm_pos)
    have heq : (m + δ) / m - 1 = δ / m := by field_simp [hm_pos.ne']; ring
    linarith
  rw [Real.log_div hmd_pos.ne' hm_pos.ne'] at hlog
  unfold stirlingH
  have h1 : (m + 1 / 2) * (Real.log (m + δ) - Real.log m) ≤ (m + 1 / 2) * (δ / m) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h2 : (m + 1 / 2) * (δ / m) = δ + δ / (2 * m) := by field_simp [hm_pos.ne']
  linarith

private lemma stirlingH_le_add_half {m δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    stirlingH m ≤ stirlingH (m + δ) + 1 / 2 := by
  have hm_pos : 0 < m := by linarith
  have hmd_pos : 0 < m + δ := by linarith
  have hlog : δ / (m + δ) ≤ Real.log ((m + δ) / m) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hmd_pos)
    rw [Real.log_div hm_pos.ne' hmd_pos.ne'] at h
    rw [Real.log_div hmd_pos.ne' hm_pos.ne']
    have heq : 1 - m / (m + δ) = δ / (m + δ) := by field_simp [hmd_pos.ne']; ring
    linarith
  rw [Real.log_div hmd_pos.ne' hm_pos.ne'] at hlog
  have h1 : (m + 1 / 2) * (δ / (m + δ)) ≤ (m + 1 / 2) * (Real.log (m + δ) - Real.log m) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h2 : δ - 1 / 2 ≤ (m + 1 / 2) * (δ / (m + δ)) := by
    rw [← sub_nonneg]
    have heq : (m + 1 / 2) * (δ / (m + δ)) - (δ - 1 / 2) =
        ((m + δ) - δ * (2 * δ - 1)) / (2 * (m + δ)) := by
      field_simp [hmd_pos.ne']; ring
    rw [heq]
    apply div_nonneg _ (by positivity)
    nlinarith
  have hlog_nn : 0 ≤ Real.log (m + δ) := Real.log_nonneg (by linarith)
  unfold stirlingH
  nlinarith

private lemma stirlingH_mono_step {m δ : ℝ} (hm : 2 ≤ m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    stirlingH m ≤ stirlingH (m + δ) := by
  have hm_pos : 0 < m := by linarith
  have hmd_pos : 0 < m + δ := by linarith
  have hlog : δ / (m + δ) ≤ Real.log ((m + δ) / m) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hmd_pos)
    rw [Real.log_div hm_pos.ne' hmd_pos.ne'] at h
    rw [Real.log_div hmd_pos.ne' hm_pos.ne']
    have heq : 1 - m / (m + δ) = δ / (m + δ) := by field_simp [hmd_pos.ne']; ring
    linarith
  rw [Real.log_div hmd_pos.ne' hm_pos.ne'] at hlog
  have h1 : (m + 1 / 2) * (δ / (m + δ)) ≤ (m + 1 / 2) * (Real.log (m + δ) - Real.log m) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (m + δ) := by
    have h2 := Real.log_two_gt_d9
    have hle : Real.log 2 ≤ Real.log (m + δ) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have h2 : δ - δ / 2 ≤ (m + 1 / 2) * (δ / (m + δ)) := by
    rw [← sub_nonneg]
    have heq : (m + 1 / 2) * (δ / (m + δ)) - (δ - δ / 2) =
        δ * (m + 1 - δ) / (2 * (m + δ)) := by
      field_simp [hmd_pos.ne']; ring
    rw [heq]
    exact div_nonneg (mul_nonneg hδ0 (by linarith)) (by positivity)
  unfold stirlingH
  nlinarith

private lemma stirlingH_cheb30_identity {x : ℝ} (hx : 0 < x) :
    stirlingH x - stirlingH (x / 2) - stirlingH (x / 3) - stirlingH (x / 5) +
      stirlingH (x / 30) = chebC30 * x - (1 / 2) * Real.log x := by
  unfold stirlingH chebC30
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hx.ne' (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_div hx.ne' (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div hx.ne' (by norm_num : (30 : ℝ) ≠ 0)]
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog30]
  ring

private lemma chebE_le {n : ℕ} (hn : 30 ≤ n) :
    chebE n ≤ chebC30 * n + (3 / 2) * Real.log ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log (n.factorial : ℝ) ≤ stirlingH n + 1 :=
    log_factorial_le_stirling (by omega)
  have h30_ge : 1 ≤ n / 30 := by omega
  have h30_div : (n : ℝ) / 30 = ((n / 30 : ℕ) : ℝ) + ((n % 30 : ℕ) : ℝ) / 30 := by
    have h := Nat.div_add_mod n 30
    have h' : (n : ℝ) = 30 * ((n / 30 : ℕ) : ℝ) + ((n % 30 : ℕ) : ℝ) := by exact_mod_cast h.symm
    linarith
  have h30_ub : Real.log ((n / 30).factorial : ℝ) ≤ stirlingH ((n : ℝ) / 30) + 3 / 2 := by
    have ha := log_factorial_le_stirling h30_ge
    have hb := stirlingH_le_add_half (m := ((n / 30 : ℕ) : ℝ)) (δ := ((n % 30 : ℕ) : ℝ) / 30)
      (Nat.one_le_cast.mpr h30_ge) (by positivity)
      (by
        have : n % 30 < 30 := Nat.mod_lt n (by norm_num)
        have : ((n % 30 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast this.le
        linarith)
    rw [← h30_div] at hb
    unfold stirlingH at hb ⊢
    linarith
  have hdiv_lb : ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
      stirlingH ((n : ℝ) / k) - (((k - 1 : ℕ) : ℝ) / k) * Real.log ((n : ℝ) / k) - 1 / 12 +
        3 / 4 ≤ Real.log ((n / k).factorial : ℝ) := by
    intro k hk2 hk5
    have hnk_ge : 6 ≤ n / k := by
      have : 6 * k ≤ n := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hdiv : (n : ℝ) / k = ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) / k := by
      have h := Nat.div_add_mod n k
      have h' : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by
        exact_mod_cast h.symm
      field_simp [hk_pos.ne']
      linarith
    have ha := log_factorial_ge_stirling (n := n / k) (by omega)
    have hδ_le : ((n % k : ℕ) : ℝ) / k ≤ ((k - 1 : ℕ) : ℝ) / k := by
      have hlt : n % k ≤ k - 1 := by
        have := Nat.mod_lt n (by omega : 0 < k); omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlt) hk_pos.le
    have hb := stirlingH_sub_le (m := ((n / k : ℕ) : ℝ)) (δ := ((n % k : ℕ) : ℝ) / k)
      (by exact_mod_cast (by omega : 1 ≤ n / k)) (by positivity)
    rw [← hdiv] at hb
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / k) := Real.log_nonneg (by
      rw [one_le_div hk_pos]; exact_mod_cast (by omega : k ≤ n))
    have hterm1 : (((n % k : ℕ) : ℝ) / k) * Real.log ((n : ℝ) / k) ≤
        (((k - 1 : ℕ) : ℝ) / k) * Real.log ((n : ℝ) / k) :=
      mul_le_mul_of_nonneg_right hδ_le hlog_nn
    have hterm2 : (((n % k : ℕ) : ℝ) / k) / (2 * ((n / k : ℕ) : ℝ)) ≤ 1 / 12 := by
      have h1' : (((n % k : ℕ) : ℝ) / k) ≤ 1 := by
        have : n % k ≤ k := (Nat.mod_lt n (by omega : 0 < k)).le
        rw [div_le_one hk_pos]; exact_mod_cast this
      have h2' : (12 : ℝ) ≤ 2 * ((n / k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 12 ≤ 2 * (n / k))
      calc (((n % k : ℕ) : ℝ) / k) / (2 * ((n / k : ℕ) : ℝ))
          ≤ 1 / (2 * ((n / k : ℕ) : ℝ)) := div_le_div_of_nonneg_right h1' (by positivity)
        _ ≤ 1 / 12 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h2'
    unfold stirlingH at hb ⊢
    linarith [ha, hb, hterm1, hterm2]
  have h2 := hdiv_lb 2 (by norm_num) (by norm_num)
  have h3 := hdiv_lb 3 (by norm_num) (by norm_num)
  have h5 := hdiv_lb 5 (by norm_num) (by norm_num)
  norm_num at h2 h3 h5
  have hid := stirlingH_cheb30_identity hn_pos
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hn_pos (by linarith)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog5_pos : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3_ge : (1 : ℝ) ≤ Real.log 3 := by
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at h
  have hlog5_ge : (1 : ℝ) ≤ Real.log 5 := by
    have : (3 : ℝ) ≤ 5 := by norm_num
    linarith [Real.log_le_log (by norm_num) this]
  rw [Real.log_div hn_pos.ne' (by norm_num)] at h2 h3 h5
  have hE : chebE n ≤ chebC30 * n + (22 / 15 : ℝ) * Real.log n -
      ((1 / 2 : ℝ) * Real.log 2 + (2 / 3 : ℝ) * Real.log 3 + (4 / 5 : ℝ) * Real.log 5) + 1 / 2 := by
    unfold chebE
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  linarith

private lemma chebE_ge {n : ℕ} (hn : 30 ≤ n) :
    chebC30 * n - (3 / 2) * Real.log ((n : ℝ) + 1) - 2 ≤ chebE n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : stirlingH n + 3 / 4 ≤ Real.log (n.factorial : ℝ) :=
    log_factorial_ge_stirling (by omega)
  have h30_ge : 1 ≤ n / 30 := by omega
  have h30_div : (n : ℝ) / 30 = ((n / 30 : ℕ) : ℝ) + ((n % 30 : ℕ) : ℝ) / 30 := by
    have h := Nat.div_add_mod n 30
    have h' : (n : ℝ) = 30 * ((n / 30 : ℕ) : ℝ) + ((n % 30 : ℕ) : ℝ) := by exact_mod_cast h.symm
    linarith
  have h30_lb : stirlingH ((n : ℝ) / 30) - Real.log ((n : ℝ) / 30) - 1 / 2 + 3 / 4 ≤
      Real.log ((n / 30).factorial : ℝ) := by
    have ha := log_factorial_ge_stirling h30_ge
    have hb := stirlingH_sub_le (m := ((n / 30 : ℕ) : ℝ)) (δ := ((n % 30 : ℕ) : ℝ) / 30)
      (Nat.one_le_cast.mpr h30_ge) (by positivity)
    rw [← h30_div] at hb
    have hδ_le1 : ((n % 30 : ℕ) : ℝ) / 30 ≤ 1 := by
      have : n % 30 ≤ 30 := (Nat.mod_lt n (by norm_num)).le
      rw [div_le_one (by norm_num)]; exact_mod_cast this
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / 30) := Real.log_nonneg (by
      rw [one_le_div (by norm_num)]; exact_mod_cast hn)
    have h1' : (((n % 30 : ℕ) : ℝ) / 30) * Real.log ((n : ℝ) / 30) ≤ Real.log ((n : ℝ) / 30) := by
      nlinarith
    have h2' : (((n % 30 : ℕ) : ℝ) / 30) / (2 * ((n / 30 : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hge2 : (2 : ℝ) ≤ 2 * ((n / 30 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((n / 30 : ℕ) : ℝ) := Nat.one_le_cast.mpr h30_ge
        linarith
      calc (((n % 30 : ℕ) : ℝ) / 30) / (2 * ((n / 30 : ℕ) : ℝ))
          ≤ 1 / (2 * ((n / 30 : ℕ) : ℝ)) := div_le_div_of_nonneg_right hδ_le1 (by positivity)
        _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hge2
    unfold stirlingH at hb ⊢
    linarith
  have hdiv_ub : ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
      Real.log ((n / k).factorial : ℝ) ≤ stirlingH ((n : ℝ) / k) + 1 := by
    intro k hk2 hk5
    have hnk_ge : 6 ≤ n / k := by
      have : 6 * k ≤ n := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hdiv : (n : ℝ) / k = ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) / k := by
      have h := Nat.div_add_mod n k
      have h' : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by
        exact_mod_cast h.symm
      field_simp [hk_pos.ne']
      linarith
    have ha := log_factorial_le_stirling (n := n / k) (by omega)
    have hb := stirlingH_mono_step (m := ((n / k : ℕ) : ℝ)) (δ := ((n % k : ℕ) : ℝ) / k)
      (by exact_mod_cast (by omega : 2 ≤ n / k)) (by positivity)
      (by
        have : n % k ≤ k := (Nat.mod_lt n (by omega : 0 < k)).le
        rw [div_le_one hk_pos]; exact_mod_cast this)
    rw [← hdiv] at hb
    unfold stirlingH at hb ⊢
    linarith
  have h2 := hdiv_ub 2 (by norm_num) (by norm_num)
  have h3 := hdiv_ub 3 (by norm_num) (by norm_num)
  have h5 := hdiv_ub 5 (by norm_num) (by norm_num)
  have hid := stirlingH_cheb30_identity hn_pos
  have hlog30_le : Real.log ((n : ℝ) / 30) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hn_pos (by linarith)
  unfold chebE
  linarith

private lemma chebC30_bounds : (921 / 1000 : ℝ) < chebC30 ∧ chebC30 < (922 / 1000 : ℝ) := by
  have hlog2_lo : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (693148 / 1000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  -- Bounds for `log 3` via `3 ^ 12 / 2 ^ 19 = 531441 / 524288`.
  have hlog3_lo : (10986 / 10000 : ℝ) < Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (x := (524288 / 531441 : ℝ)) (by norm_num)
    have hdiv : Real.log (524288 / 531441 : ℝ) = 19 * Real.log 2 - 12 * Real.log 3 := by
      rw [show (524288 / 531441 : ℝ) = (2 : ℝ) ^ 19 / (3 : ℝ) ^ 12 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [hdiv] at h
    linarith
  have hlog3_hi : Real.log 3 < (10987 / 10000 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (531441 / 524288 : ℝ)) (by norm_num)
    have hdiv : Real.log (531441 / 524288 : ℝ) = 12 * Real.log 3 - 19 * Real.log 2 := by
      rw [show (531441 / 524288 : ℝ) = (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [hdiv] at h
    linarith
  -- Bounds for `log 5` via `2 ^ 7 / 5 ^ 3 = 128 / 125`.
  have hlog5_lo : (16093 / 10000 : ℝ) < Real.log 5 := by
    have h := Real.log_le_sub_one_of_pos (x := (128 / 125 : ℝ)) (by norm_num)
    have hdiv : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
      rw [show (128 / 125 : ℝ) = (2 : ℝ) ^ 7 / (5 : ℝ) ^ 3 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [hdiv] at h
    linarith
  have hlog5_hi : Real.log 5 < (16096 / 10000 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (125 / 128 : ℝ)) (by norm_num)
    have hdiv : Real.log (125 / 128 : ℝ) = 3 * Real.log 5 - 7 * Real.log 2 := by
      rw [show (125 / 128 : ℝ) = (5 : ℝ) ^ 3 / (2 : ℝ) ^ 7 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [hdiv] at h
    linarith
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold chebC30
  rw [hlog30]
  constructor <;> linarith

private lemma psi_le_eight_of_le_five {x : ℝ} (hx : x ≤ 5) :
    Chebyshev.psi x ≤ 5 := by
  have h1 : Chebyshev.psi x ≤ Chebyshev.psi (5 : ℕ) := Chebyshev.psi_mono (by simpa using hx)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h1
  have hlcm : Nat.lcmUpto 5 = 60 := by decide
  rw [hlcm] at h1
  have h60 : (60 : ℝ) ≤ Real.exp 5 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
    rw [← exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hlog := Real.log_le_log (by norm_num) h60
  rw [Real.log_exp] at hlog
  norm_num at h1 ⊢
  linarith

private lemma psi_le_two_of_le_three {x : ℝ} (hx : x ≤ 3) :
    Chebyshev.psi x ≤ 2 := by
  have h1 : Chebyshev.psi x ≤ Chebyshev.psi (3 : ℕ) := Chebyshev.psi_mono (by simpa using hx)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h1
  have hlcm : Nat.lcmUpto 3 = 6 := by decide
  rw [hlcm] at h1
  have h6 : (6 : ℝ) ≤ Real.exp 2 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by gcongr
    rw [← exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hlog := Real.log_le_log (by norm_num) h6
  rw [Real.log_exp] at hlog
  norm_num at h1 ⊢
  linarith

private lemma psi_le_one_of_le_two {x : ℝ} (hx : x ≤ 2) :
    Chebyshev.psi x ≤ 1 := by
  have h1 : Chebyshev.psi x ≤ Chebyshev.psi (2 : ℕ) := Chebyshev.psi_mono (by simpa using hx)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h1
  have hlcm : Nat.lcmUpto 2 = 2 := by decide
  rw [hlcm] at h1
  norm_num at h1 ⊢
  linarith [Real.log_two_lt_d9]

/-- Explicit Chebyshev-30 upper bound for `ψ n` valid for all `n : ℕ`. -/
theorem psi_le_cheb30 (n : ℕ) :
    Chebyshev.psi n ≤ (6 / 5 : ℝ) * chebC30 * n + (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 + 8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn30 : n < 30
    · -- Base range `n < 30`: combine `theta_le_log4_mul_x` with Costa–Pereira.
      have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (n : ℝ)
      have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      have hn_le : (n : ℝ) ≤ 29 := by exact_mod_cast (by omega : n ≤ 29)
      have hsq : ((n : ℝ) ^ (2 : ℝ)⁻¹) ≤ 5.5 := by
        have h1 : (n : ℝ) ^ (2 : ℝ)⁻¹ ≤ (29 : ℝ) ^ (2 : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
        have h2 : (29 : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt 29 := by
          rw [Real.sqrt_eq_rpow, one_div]
        rw [h2] at h1
        have h3 : Real.sqrt 29 ≤ 5.5 := by
          rw [Real.sqrt_le_iff]; norm_num
        linarith
      have hfl_sq : Chebyshev.psi ((n : ℝ) ^ (2 : ℝ)⁻¹) ≤ 5 := by
        rw [Chebyshev.psi_eq_psi_coe_floor]
        have hfl : ⌊(n : ℝ) ^ (2 : ℝ)⁻¹⌋₊ ≤ 5 :=
          Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by linarith))
        exact psi_le_eight_of_le_five (by exact_mod_cast hfl)
      have h3 : ((n : ℝ) ^ (3 : ℝ)⁻¹) ≤ 3.5 := by
        have h1 : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ (29 : ℝ) ^ (3 : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
        have h2 : (29 : ℝ) ^ (3 : ℝ)⁻¹ ≤ 3.5 := by
          have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 29)
            (by norm_num : (29 : ℝ) ≤ (3.5 : ℝ) ^ (3 : ℝ)) (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
          rwa [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ (by norm_num), Real.rpow_one] at this
        linarith
      have hfl_3 : Chebyshev.psi ((n : ℝ) ^ (3 : ℝ)⁻¹) ≤ 2 := by
        rw [Chebyshev.psi_eq_psi_coe_floor]
        have hfl : ⌊(n : ℝ) ^ (3 : ℝ)⁻¹⌋₊ ≤ 3 :=
          Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by linarith))
        exact psi_le_two_of_le_three (by exact_mod_cast hfl)
      have h5 : ((n : ℝ) ^ (5 : ℝ)⁻¹) ≤ 2 := by
        have h1 : (n : ℝ) ^ (5 : ℝ)⁻¹ ≤ (29 : ℝ) ^ (5 : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
        have h2 : (29 : ℝ) ^ (5 : ℝ)⁻¹ ≤ 2 := by
          have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 29)
            (by norm_num : (29 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ)) (by norm_num : (0 : ℝ) ≤ (5 : ℝ)⁻¹)
          rwa [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ (by norm_num), Real.rpow_one] at this
        linarith
      have hfl_5 : Chebyshev.psi ((n : ℝ) ^ (5 : ℝ)⁻¹) ≤ 1 := psi_le_one_of_le_two h5
      have hlog4 : Real.log 4 < (139 / 100 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      have hc30 := chebC30_bounds.1
      have hdiff_le : (Real.log 4 - (6 / 5 : ℝ) * chebC30) * (n : ℝ) ≤
          (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 := by
        have hcoef : Real.log 4 - (6 / 5 : ℝ) * chebC30 ≤ 29 / 100 := by linarith
        have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · by_cases hn2 : n ≤ 2
          · have h1 : (69 / 100 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
              hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 1)))
            have h2 : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
            nlinarith
          · by_cases hn8 : n ≤ 8
            · have h1 : (138 / 100 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
                have h4 : Real.log 4 ≤ Real.log ((n : ℝ) + 1) :=
                  Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ n + 1))
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h4
                norm_num at h4; linarith
              have h2 : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
              nlinarith
            · by_cases hn15 : n ≤ 15
              · have h1 : (207 / 100 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
                  have h8 : Real.log 8 ≤ Real.log ((n : ℝ) + 1) :=
                    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 8 ≤ n + 1))
                  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h8
                  norm_num at h8; linarith
                have h2 : (n : ℝ) ≤ 15 := by exact_mod_cast hn15
                nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
              · have h1 : (276 / 100 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
                  have h16 : Real.log 16 ≤ Real.log ((n : ℝ) + 1) :=
                    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ n + 1))
                  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at h16
                  norm_num at h16; linarith
                have h2 : (n : ℝ) ≤ 29 := hn_le
                nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      linarith
    · -- Induction step `30 ≤ n`: use `ψ n - ψ (n / 6) ≤ chebE n` and `4 * (n / 6 + 1) ≤ n + 1`.
      push Not at hn30
      have hstep := psi_sub_psi_div_six_le_chebE n
      have hE := chebE_le hn30
      have hih := ih (n / 6) (by omega)
      have hdiv_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        have h : 6 * (n / 6) ≤ n := Nat.mul_div_le n 6
        have h' : (6 : ℝ) * ((n / 6 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
        linarith
      have hc30_nn : 0 ≤ chebC30 := by linarith [chebC30_bounds.1]
      have hlin : (6 / 5 : ℝ) * chebC30 * ((n / 6 : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * chebC30 * n := by
        nlinarith
      have h4le : ((n / 6 : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) / 4 := by
        have hnat : 4 * (n / 6 + 1) ≤ n + 1 := by omega
        have hreal : (4 : ℝ) * (((n / 6 : ℕ) : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have hlog_div : Real.log (((n / 6 : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log 4 := by
        have h := Real.log_le_log (by positivity) h4le
        rwa [Real.log_div (by positivity) (by norm_num)] at h
      have hlog4_lo : (138 / 100 : ℝ) ≤ Real.log 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_gt_d9]
      have hlog4_hi : Real.log 4 ≤ (139 / 100 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      have hlogn_lo : (276 / 100 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
        have h16 : Real.log 16 ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ n + 1))
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at h16
        norm_num at h16; linarith [Real.log_two_gt_d9]
      have hlog_nn : 0 ≤ Real.log (((n / 6 : ℕ) : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n / 6)])
      have hsq : (Real.log (((n / 6 : ℕ) : ℝ) + 1)) ^ 2 ≤
          (Real.log ((n : ℝ) + 1) - Real.log 4) ^ 2 := by
        nlinarith
      nlinarith

/-- Explicit Chebyshev-30 upper bound for `θ n` valid for all `n : ℕ`. -/
theorem theta_le_cheb30 (n : ℕ) :
    Chebyshev.theta n ≤ (6 / 5 : ℝ) * chebC30 * n + (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 + 8 :=
  (Chebyshev.theta_le_psi n).trans (psi_le_cheb30 n)

private lemma psi_rpow_le_cheb30 {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (6 / 5 : ℝ) * chebC30 * x + (3 / 2) * (Real.log (x + 1)) ^ 2 + 8 := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h1 := psi_le_cheb30 ⌊x⌋₊
  have hc30_nn : 0 ≤ chebC30 := by linarith [chebC30_bounds.1]
  have hlog : Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊])
  nlinarith

/-- Explicit Chebyshev-30 lower bound for `θ n` valid for `128 ≤ n`. -/
theorem theta_ge_cheb30 {n : ℕ} (hn : 128 ≤ n) :
    chebC30 * n - 2 * Real.sqrt n - (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 -
      (3 / 2) * Real.log ((n : ℝ) + 1) - 26 ≤ Chebyshev.theta n := by
  have hpsi_lb : chebC30 * n - (3 / 2) * Real.log ((n : ℝ) + 1) - 2 ≤ Chebyshev.psi n :=
    (chebE_ge (by omega)).trans (chebE_le_psi n)
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn128 : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have h2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ)⁻¹ := Real.one_le_rpow hn1 (by norm_num)
  have h3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ)⁻¹ := Real.one_le_rpow hn1 (by norm_num)
  have h5_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 : ℝ)⁻¹ := Real.one_le_rpow hn1 (by norm_num)
  have hp2 := psi_rpow_le_cheb30 h2_ge1
  have hp3 := psi_rpow_le_cheb30 h3_ge1
  have hp5 := psi_rpow_le_cheb30 h5_ge1
  have hr2 : (n : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt n := by rw [Real.sqrt_eq_rpow, one_div]
  have hr3 : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * Real.sqrt n := by
    have hpow : ((n : ℝ) ^ (3 : ℝ)⁻¹) ^ (6 : ℕ) ≤ ((1 / 2 : ℝ) * Real.sqrt n) ^ (6 : ℕ) := by
      have hL : ((n : ℝ) ^ (3 : ℝ)⁻¹) ^ (6 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hR : ((1 / 2 : ℝ) * Real.sqrt n) ^ (6 : ℕ) = (1 / 64 : ℝ) * (n : ℝ) ^ (3 : ℕ) := by
        rw [mul_pow, show (Real.sqrt n) ^ (6 : ℕ) = ((Real.sqrt n) ^ 2) ^ 3 by ring,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        norm_num
      rw [hL, hR]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  have hr5 : (n : ℝ) ^ (5 : ℝ)⁻¹ ≤ (1 / 4 : ℝ) * Real.sqrt n := by
    have hpow : ((n : ℝ) ^ (5 : ℝ)⁻¹) ^ (10 : ℕ) ≤ ((1 / 4 : ℝ) * Real.sqrt n) ^ (10 : ℕ) := by
      have hL : ((n : ℝ) ^ (5 : ℝ)⁻¹) ^ (10 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hR : ((1 / 4 : ℝ) * Real.sqrt n) ^ (10 : ℕ) =
          (1 / 1048576 : ℝ) * (n : ℝ) ^ (5 : ℕ) := by
        rw [mul_pow, show (Real.sqrt n) ^ (10 : ℕ) = ((Real.sqrt n) ^ 2) ^ 5 by ring,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        norm_num
      rw [hL, hR]
      have hn3 : (1048576 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
        calc (1048576 : ℝ) ≤ (128 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (n : ℝ) ^ (3 : ℕ) := by gcongr
      have hsq_nn : (0 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by positivity
      calc (n : ℝ) ^ (2 : ℕ)
          = (1 / 1048576 : ℝ) * ((1048576 : ℝ) * (n : ℝ) ^ (2 : ℕ)) := by ring
        _ ≤ (1 / 1048576 : ℝ) * ((n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (2 : ℕ)) := by gcongr
        _ = (1 / 1048576 : ℝ) * (n : ℝ) ^ (5 : ℕ) := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  -- Bound the log-squared terms: `(log (n^(1/k) + 1))^2 ≤ (1/3) * (log (n + 1))^2`.
  have hsqrt_ge : (11 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hlog_sq_bound :
      (Real.log (Real.sqrt n + 1)) ^ 2 ≤ (1 / 3 : ℝ) * (Real.log ((n : ℝ) + 1)) ^ 2 := by
    have h1 : Real.sqrt n + 1 ≤ (12 / 11 : ℝ) * Real.sqrt ((n : ℝ) + 1) := by
      have hsq_le : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have h2 : Real.log (Real.sqrt n + 1) ≤
        Real.log (12 / 11 : ℝ) + (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) := by
      calc Real.log (Real.sqrt n + 1)
          ≤ Real.log ((12 / 11 : ℝ) * Real.sqrt ((n : ℝ) + 1)) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log (12 / 11 : ℝ) + Real.log (Real.sqrt ((n : ℝ) + 1)) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log (12 / 11 : ℝ) + (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) := by
            rw [Real.log_sqrt (by positivity)]; ring
    have hlog1211 : Real.log (12 / 11 : ℝ) ≤ 1 / 11 := by
      have h := Real.log_le_sub_one_of_pos (x := (12 / 11 : ℝ)) (by norm_num)
      linarith
    have hlogn : (48 / 10 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
      have h128 : Real.log (128 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow] at h128
      norm_num at h128; linarith [Real.log_two_gt_d9]
    have h3 : Real.log (Real.sqrt n + 1) ≤ (55 / 100 : ℝ) * Real.log ((n : ℝ) + 1) := by linarith
    have hnn : 0 ≤ Real.log (Real.sqrt n + 1) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg n])
    nlinarith
  have hlog3_le : (Real.log ((n : ℝ) ^ (3 : ℝ)⁻¹ + 1)) ^ 2 ≤ (Real.log (Real.sqrt n + 1)) ^ 2 := by
    have hle : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ Real.sqrt n := by linarith [Real.sqrt_nonneg n]
    have hl : Real.log ((n : ℝ) ^ (3 : ℝ)⁻¹ + 1) ≤ Real.log (Real.sqrt n + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hnn : 0 ≤ Real.log ((n : ℝ) ^ (3 : ℝ)⁻¹ + 1) := Real.log_nonneg (by linarith)
    nlinarith
  have hlog5_le : (Real.log ((n : ℝ) ^ (5 : ℝ)⁻¹ + 1)) ^ 2 ≤ (Real.log (Real.sqrt n + 1)) ^ 2 := by
    have hle : (n : ℝ) ^ (5 : ℝ)⁻¹ ≤ Real.sqrt n := by linarith [Real.sqrt_nonneg n]
    have hl : Real.log ((n : ℝ) ^ (5 : ℝ)⁻¹ + 1) ≤ Real.log (Real.sqrt n + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hnn : 0 ≤ Real.log ((n : ℝ) ^ (5 : ℝ)⁻¹ + 1) := Real.log_nonneg (by linarith)
    nlinarith
  have hc30_lo : 0 ≤ chebC30 := by linarith [chebC30_bounds.1]
  have hc30_hi : chebC30 < 922 / 1000 := chebC30_bounds.2
  have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hlin_comb : (6 / 5 : ℝ) * chebC30 * ((n : ℝ) ^ (2 : ℝ)⁻¹ + (n : ℝ) ^ (3 : ℝ)⁻¹ +
      (n : ℝ) ^ (5 : ℝ)⁻¹) ≤ 2 * Real.sqrt n := by
    have hsum : (n : ℝ) ^ (2 : ℝ)⁻¹ + (n : ℝ) ^ (3 : ℝ)⁻¹ + (n : ℝ) ^ (5 : ℝ)⁻¹ ≤
        (7 / 4 : ℝ) * Real.sqrt n := by linarith
    have hc : (6 / 5 : ℝ) * chebC30 * (7 / 4 : ℝ) ≤ 2 := by linarith
    nlinarith
  rw [hr2] at hp2 hcp hlin_comb
  nlinarith

/-! ### Section 4: Discrete Abel summation for primes -/

/-- Discrete Abel summation identity:
`∑ p ∈ primesLE X, p * log p = X * θ X - ∑ n ∈ range X, θ n`. -/
theorem sum_primesLE_mul_log (X : ℕ) :
    ∑ p ∈ Nat.primesLE X, (p : ℝ) * Real.log p =
      (X : ℝ) * Chebyshev.theta X - ∑ n ∈ range X, Chebyshev.theta n := by
  have hp_eq : ∀ p ∈ Nat.primesLE X,
      (p : ℝ) = (X : ℝ) - ∑ n ∈ range X, (if p ≤ n then (1 : ℝ) else 0) := by
    intro p hp
    have hpX : p ≤ X := Nat.le_of_mem_primesLE hp
    have hcard : ((range X).filter (fun n => p ≤ n)).card = X - p := by
      have hset : (range X).filter (fun n => p ≤ n) = Ico p X := by
        ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [hset, Nat.card_Ico]
    rw [← sum_filter, sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hpX]
    ring
  calc ∑ p ∈ Nat.primesLE X, (p : ℝ) * Real.log p
      = ∑ p ∈ Nat.primesLE X,
          ((X : ℝ) - ∑ n ∈ range X, (if p ≤ n then (1 : ℝ) else 0)) * Real.log p := by
        refine sum_congr rfl fun p hp => by rw [hp_eq p hp]
    _ = ∑ p ∈ Nat.primesLE X,
          ((X : ℝ) * Real.log p - ∑ n ∈ range X, (if p ≤ n then Real.log p else 0)) := by
        refine sum_congr rfl fun p _ => ?_
        rw [sub_mul, sum_mul]
        congr 1
        refine sum_congr rfl fun n _ => by split_ifs <;> ring
    _ = (X : ℝ) * (∑ p ∈ Nat.primesLE X, Real.log p) -
          ∑ n ∈ range X, ∑ p ∈ Nat.primesLE X, (if p ≤ n then Real.log p else 0) := by
        rw [sum_sub_distrib, ← mul_sum, sum_comm]
    _ = (X : ℝ) * Chebyshev.theta X - ∑ n ∈ range X, Chebyshev.theta n := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        congr 1
        refine sum_congr rfl fun n hn => ?_
        rw [Chebyshev.theta_eq_sum_primesLE_log, ← sum_filter]
        congr 1
        ext p
        simp only [mem_filter, Nat.mem_primesLE, mem_range] at hn ⊢
        exact ⟨fun ⟨⟨_, hp⟩, hpn⟩ => ⟨hpn, hp⟩, fun ⟨hpn, hp⟩ => ⟨⟨by omega, hp⟩, hpn⟩⟩

/-! ### Section 5: Explicit linear prime-sum bounds for `X ≥ 2400`, `Y ≥ 300` -/

private lemma log_2401_lt : Real.log 2401 < (78 / 10 : ℝ) := by
  have h1 : (2401 : ℝ) < (2 : ℝ) ^ (11 : ℕ) * (1173 / 1000 : ℝ) := by norm_num
  have h2 := Real.log_lt_log (by norm_num) h1
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h2
  have h3 : Real.log (1173 / 1000 : ℝ) ≤ 173 / 1000 := by
    have := Real.log_le_sub_one_of_pos (x := (1173 / 1000 : ℝ)) (by norm_num); linarith
  norm_num at h2
  linarith [Real.log_two_lt_d9]

private lemma log_301_lt : Real.log 301 < (58 / 10 : ℝ) := by
  have h1 : (301 : ℝ) < (2 : ℝ) ^ (8 : ℕ) * (6 / 5 : ℝ) := by norm_num
  have h2 := Real.log_lt_log (by norm_num) h1
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h2
  have h3 : Real.log (6 / 5 : ℝ) ≤ 1 / 5 := by
    have := Real.log_le_sub_one_of_pos (x := (6 / 5 : ℝ)) (by norm_num); linarith
  norm_num at h2
  linarith [Real.log_two_lt_d9]

private lemma cheb30_err_le_of_ge_2400 {n : ℕ} (hn : 2400 ≤ n) :
    2 * Real.sqrt n + (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 +
      (3 / 2) * Real.log ((n : ℝ) + 1) + 26 ≤ (98 / 1000 : ℝ) * n := by
  have hn2400 : (2400 : ℝ) ≤ n := by exact_mod_cast hn
  set v : ℝ := Real.sqrt ((n : ℝ) / 2400)
  have hv1 : 1 ≤ v := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hv2 : (n : ℝ) = 2400 * v ^ 2 := by
    have hsq : v ^ 2 = (n : ℝ) / 2400 := Real.sq_sqrt (by positivity)
    linarith
  have hv_le_sq : v ≤ v ^ 2 := by nlinarith
  have hlog : Real.log ((n : ℝ) + 1) ≤ (58 / 10 : ℝ) + 2 * v := by
    have hn1_le : (n : ℝ) + 1 ≤ 2401 * v ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 1)
        ≤ Real.log (2401 * v ^ 2) := Real.log_le_log (by positivity) hn1_le
      _ = Real.log 2401 + 2 * Real.log v := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ (78 / 10 : ℝ) + 2 * (v - 1) := by
          have := Real.log_le_sub_one_of_pos (x := v) (by linarith)
          linarith [log_2401_lt]
      _ = (58 / 10 : ℝ) + 2 * v := by ring
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ (6084 / 100 : ℝ) * v ^ 2 := by
    have h1 : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ ((58 / 10 : ℝ) + 2 * v) ^ 2 := by nlinarith
    nlinarith
  have hsqrt : Real.sqrt n ≤ 49 * v := by
    have h1 : Real.sqrt n = Real.sqrt 2400 * v := by
      rw [show (n : ℝ) = 2400 * ((n : ℝ) / 2400) by ring, Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2400 ≤ 49 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith
  nlinarith

private lemma cheb30_ub_err_le_of_ge_2400 {n : ℕ} (hn : 2400 ≤ n) :
    (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 + 8 ≤ (43 / 1000 : ℝ) * n := by
  have hn2400 : (2400 : ℝ) ≤ n := by exact_mod_cast hn
  set v : ℝ := Real.sqrt ((n : ℝ) / 2400)
  have hv1 : 1 ≤ v := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hv2 : (n : ℝ) = 2400 * v ^ 2 := by
    have hsq : v ^ 2 = (n : ℝ) / 2400 := Real.sq_sqrt (by positivity)
    linarith
  have hv_le_sq : v ≤ v ^ 2 := by nlinarith
  have hlog : Real.log ((n : ℝ) + 1) ≤ (58 / 10 : ℝ) + 2 * v := by
    have hn1_le : (n : ℝ) + 1 ≤ 2401 * v ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 1)
        ≤ Real.log (2401 * v ^ 2) := Real.log_le_log (by positivity) hn1_le
      _ = Real.log 2401 + 2 * Real.log v := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ (78 / 10 : ℝ) + 2 * (v - 1) := by
          have := Real.log_le_sub_one_of_pos (x := v) (by linarith)
          linarith [log_2401_lt]
      _ = (58 / 10 : ℝ) + 2 * v := by ring
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ (6084 / 100 : ℝ) * v ^ 2 := by
    have h1 : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ ((58 / 10 : ℝ) + 2 * v) ^ 2 := by nlinarith
    nlinarith
  nlinarith

private lemma cheb30_err_le_of_ge_300 {n : ℕ} (hn : 300 ≤ n) :
    2 * Real.sqrt n + (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 +
      (3 / 2) * Real.log ((n : ℝ) + 1) + 26 ≤ (41 / 100 : ℝ) * n := by
  have hn300 : (300 : ℝ) ≤ n := by exact_mod_cast hn
  set w : ℝ := Real.sqrt ((n : ℝ) / 300)
  have hw1 : 1 ≤ w := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hw2 : (n : ℝ) = 300 * w ^ 2 := by
    have hsq : w ^ 2 = (n : ℝ) / 300 := Real.sq_sqrt (by positivity)
    linarith
  have hw_le_sq : w ≤ w ^ 2 := by nlinarith
  have hlog : Real.log ((n : ℝ) + 1) ≤ (38 / 10 : ℝ) + 2 * w := by
    have hn1_le : (n : ℝ) + 1 ≤ 301 * w ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 1)
        ≤ Real.log (301 * w ^ 2) := Real.log_le_log (by positivity) hn1_le
      _ = Real.log 301 + 2 * Real.log w := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ (58 / 10 : ℝ) + 2 * (w - 1) := by
          have := Real.log_le_sub_one_of_pos (x := w) (by linarith)
          linarith [log_301_lt]
      _ = (38 / 10 : ℝ) + 2 * w := by ring
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ (3364 / 100 : ℝ) * w ^ 2 := by
    have h1 : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ ((38 / 10 : ℝ) + 2 * w) ^ 2 := by nlinarith
    nlinarith
  have hsqrt : Real.sqrt n ≤ (174 / 10 : ℝ) * w := by
    have h1 : Real.sqrt n = Real.sqrt 300 * w := by
      rw [show (n : ℝ) = 300 * ((n : ℝ) / 300) by ring, Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 300 ≤ (174 / 10 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith
  nlinarith

private lemma cheb30_ub_err_le_of_ge_300 {n : ℕ} (hn : 300 ≤ n) :
    (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 + 8 ≤ (195 / 1000 : ℝ) * n := by
  have hn300 : (300 : ℝ) ≤ n := by exact_mod_cast hn
  set w : ℝ := Real.sqrt ((n : ℝ) / 300)
  have hw1 : 1 ≤ w := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hw2 : (n : ℝ) = 300 * w ^ 2 := by
    have hsq : w ^ 2 = (n : ℝ) / 300 := Real.sq_sqrt (by positivity)
    linarith
  have hw_le_sq : w ≤ w ^ 2 := by nlinarith
  have hlog : Real.log ((n : ℝ) + 1) ≤ (38 / 10 : ℝ) + 2 * w := by
    have hn1_le : (n : ℝ) + 1 ≤ 301 * w ^ 2 := by nlinarith
    calc Real.log ((n : ℝ) + 1)
        ≤ Real.log (301 * w ^ 2) := Real.log_le_log (by positivity) hn1_le
      _ = Real.log 301 + 2 * Real.log w := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ (58 / 10 : ℝ) + 2 * (w - 1) := by
          have := Real.log_le_sub_one_of_pos (x := w) (by linarith)
          linarith [log_301_lt]
      _ = (38 / 10 : ℝ) + 2 * w := by ring
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ (3364 / 100 : ℝ) * w ^ 2 := by
    have h1 : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ ((38 / 10 : ℝ) + 2 * w) ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- Linear lower bound `0.82 * X ≤ θ X` for all `2400 ≤ X`. -/
theorem theta_ge_of_ge_2400 {X : ℕ} (hX : 2400 ≤ X) :
    (82 / 100 : ℝ) * X ≤ Chebyshev.theta X := by
  have h1 := theta_ge_cheb30 (by omega : 128 ≤ X)
  have h2 := cheb30_err_le_of_ge_2400 hX
  have hc := chebC30_bounds.1
  have hX_nn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  nlinarith

/-- Linear upper bound `θ X ≤ 1.15 * X` for all `2400 ≤ X`. -/
theorem theta_le_of_ge_2400 {X : ℕ} (hX : 2400 ≤ X) :
    Chebyshev.theta X ≤ (115 / 100 : ℝ) * X := by
  have h1 := theta_le_cheb30 X
  have h2 := cheb30_ub_err_le_of_ge_2400 hX
  have hc := chebC30_bounds.2
  have hX_nn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  nlinarith

/-- Linear lower bound `0.50 * Y ≤ θ Y` for all `300 ≤ Y`. -/
theorem theta_ge_of_ge_300 {Y : ℕ} (hY : 300 ≤ Y) :
    (50 / 100 : ℝ) * Y ≤ Chebyshev.theta Y := by
  have h1 := theta_ge_cheb30 (by omega : 128 ≤ Y)
  have h2 := cheb30_err_le_of_ge_300 hY
  have hc := chebC30_bounds.1
  have hY_nn : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

/-- Linear upper bound `θ Y ≤ 1.31 * Y` for all `300 ≤ Y`. -/
theorem theta_le_of_ge_300 {Y : ℕ} (hY : 300 ≤ Y) :
    Chebyshev.theta Y ≤ (131 / 100 : ℝ) * Y := by
  have h1 := theta_le_cheb30 Y
  have h2 := cheb30_ub_err_le_of_ge_300 hY
  have hc := chebC30_bounds.2
  have hY_nn : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

/-- Quadratic lower bound `0.36 * X ^ 2 ≤ ∑ n < X, θ n` for all `2400 ≤ X`. -/
theorem sum_theta_ge_of_ge_2400 {X : ℕ} (hX : 2400 ≤ X) :
    (36 / 100 : ℝ) * (X : ℝ) ^ 2 ≤ ∑ n ∈ range X, Chebyshev.theta n := by
  have herr_mono : ∀ n < X,
      2 * Real.sqrt n + (3 / 2) * (Real.log ((n : ℝ) + 1)) ^ 2 +
        (3 / 2) * Real.log ((n : ℝ) + 1) + 26 ≤
      2 * Real.sqrt X + (3 / 2) * (Real.log ((X : ℝ) + 1)) ^ 2 +
        (3 / 2) * Real.log ((X : ℝ) + 1) + 26 := by
    intro n hn
    have hle : (n : ℝ) ≤ X := by exact_mod_cast hn.le
    have hsq : Real.sqrt n ≤ Real.sqrt X := Real.sqrt_le_sqrt hle
    have hlog : Real.log ((n : ℝ) + 1) ≤ Real.log ((X : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith
  have hsplit :
      ∑ n ∈ range X, Chebyshev.theta n ≥ ∑ n ∈ Ico 128 X, Chebyshev.theta n := by
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => by
      simp only [mem_Ico, mem_range] at hn ⊢; omega) (fun n _ _ => Chebyshev.theta_nonneg _)
  have hlb_Ico :
      ∑ n ∈ Ico 128 X,
        (chebC30 * n - (2 * Real.sqrt X + (3 / 2) * (Real.log ((X : ℝ) + 1)) ^ 2 +
          (3 / 2) * Real.log ((X : ℝ) + 1) + 26)) ≤
        ∑ n ∈ Ico 128 X, Chebyshev.theta n := by
    refine sum_le_sum fun n hn => ?_
    simp only [mem_Ico] at hn
    have h1 := theta_ge_cheb30 hn.1
    have h2 := herr_mono n hn.2
    linarith
  have hsum_lin :
      ∑ n ∈ Ico 128 X, (n : ℝ) = ((X : ℝ) * (X - 1) - 128 * 127) / 2 := by
    have hpart : range 128 ∪ Ico 128 X = range X := by
      ext n; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisj : Disjoint (range 128) (Ico 128 X) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    have htot : ∑ n ∈ range X, (n : ℝ) = (X : ℝ) * (X - 1) / 2 := by
      have hnat : (∑ n ∈ range X, n) * 2 = X * (X - 1) := Finset.sum_range_id_mul_two X
      have hreal : (∑ n ∈ range X, (n : ℝ)) * 2 = (X : ℝ) * ((X - 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hnat, Nat.cast_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one] at hreal
      linarith
    have h128 : ∑ n ∈ range 128, (n : ℝ) = 128 * 127 / 2 := by
      have hnat : (∑ n ∈ range 128, n) * 2 = 128 * 127 := Finset.sum_range_id_mul_two 128
      have hreal : (∑ n ∈ range 128, (n : ℝ)) * 2 = (128 : ℝ) * 127 := by
        rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hnat]
        norm_num
      linarith
    rw [← hpart, sum_union hdisj] at htot
    linarith
  rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul, hsum_lin] at hlb_Ico
  have hcard_le : ((X - 128 : ℕ) : ℝ) ≤ X := by exact_mod_cast (by omega : X - 128 ≤ X)
  have herr_X := cheb30_err_le_of_ge_2400 hX
  have herr_nn : 0 ≤ 2 * Real.sqrt X + (3 / 2) * (Real.log ((X : ℝ) + 1)) ^ 2 +
      (3 / 2) * Real.log ((X : ℝ) + 1) + 26 := by
    have : 0 ≤ Real.log ((X : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) X])
    positivity
  have herr_mul : ((X - 128 : ℕ) : ℝ) *
      (2 * Real.sqrt X + (3 / 2) * (Real.log ((X : ℝ) + 1)) ^ 2 +
        (3 / 2) * Real.log ((X : ℝ) + 1) + 26) ≤ (98 / 1000 : ℝ) * (X : ℝ) ^ 2 := by
    calc ((X - 128 : ℕ) : ℝ) * _
        ≤ (X : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_le herr_nn
      _ ≤ (X : ℝ) * ((98 / 1000 : ℝ) * X) := mul_le_mul_of_nonneg_left herr_X (Nat.cast_nonneg X)
      _ = (98 / 1000 : ℝ) * (X : ℝ) ^ 2 := by ring
  have hc := chebC30_bounds.1
  have hX2400 : (2400 : ℝ) ≤ X := by exact_mod_cast hX
  have hmain : (459 / 1000 : ℝ) * (X : ℝ) ^ 2 ≤
      chebC30 * (((X : ℝ) * (X - 1) - 128 * 127) / 2) := by
    have hnum_pos : (0 : ℝ) ≤ ((X : ℝ) * (X - 1) - 128 * 127) / 2 := by nlinarith
    have h1 : (921 / 1000 : ℝ) * (((X : ℝ) * (X - 1) - 128 * 127) / 2) ≤
        chebC30 * (((X : ℝ) * (X - 1) - 128 * 127) / 2) :=
      mul_le_mul_of_nonneg_right hc.le hnum_pos
    nlinarith
  nlinarith [sq_nonneg (X : ℝ)]

/-- Combined explicit linear prime-sum bounds for `P = (primesLE X).filter (fun p => Y < p)`
when `2400 ≤ X`, `300 ≤ Y`, and `Y ≤ X`. -/
theorem sum_primes_Ioc_bounds {X Y : ℕ} (hX : 2400 ≤ X) (hY : 300 ≤ Y) (hYX : Y ≤ X) :
    let P := (Nat.primesLE X).filter (fun p => Y < p)
    (82 / 100 : ℝ) * X - (131 / 100 : ℝ) * Y ≤ ∑ p ∈ P, Real.log (p : ℝ) ∧
      (P.card : ℝ) ≤ ((115 / 100 : ℝ) * X - (50 / 100 : ℝ) * Y) / Real.log (Y : ℝ) ∧
      ∑ p ∈ P, (p : ℝ) ≤ (79 / 100 : ℝ) * (X : ℝ) ^ 2 / Real.log (Y : ℝ) := by
  intro P
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hsum_log : ∑ p ∈ P, Real.log (p : ℝ) = Chebyshev.theta X - Chebyshev.theta Y := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have hpart : Nat.primesLE Y ∪ P = Nat.primesLE X := by
      ext p
      simp only [P, mem_union, mem_filter, Nat.mem_primesLE]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hpY : p ≤ Y
        · exact Or.inl ⟨hpY, h2⟩
        · exact Or.inr ⟨⟨h1, h2⟩, by omega⟩
    have hdisj : Disjoint (Nat.primesLE Y) P := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [P, mem_filter, Nat.mem_primesLE] at h1 h2; omega
    rw [← hpart, sum_union hdisj, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_log]
    linarith [theta_ge_of_ge_2400 hX, theta_le_of_ge_300 hY]
  · rw [le_div_iff₀ hlogY_pos]
    have h1 : (P.card : ℝ) * Real.log (Y : ℝ) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
      calc (P.card : ℝ) * Real.log (Y : ℝ)
          = ∑ _p ∈ P, Real.log (Y : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hYp : Y < p := (mem_filter.mp hp).2
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Y))
            (by exact_mod_cast hYp.le)
    rw [hsum_log] at h1
    linarith [theta_le_of_ge_2400 hX, theta_ge_of_ge_300 hY]
  · rw [le_div_iff₀ hlogY_pos]
    have h1 : (∑ p ∈ P, (p : ℝ)) * Real.log (Y : ℝ) ≤
        ∑ p ∈ Nat.primesLE X, (p : ℝ) * Real.log (p : ℝ) := by
      rw [sum_mul]
      calc ∑ p ∈ P, (p : ℝ) * Real.log (Y : ℝ)
          ≤ ∑ p ∈ P, (p : ℝ) * Real.log (p : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hYp : Y < p := (mem_filter.mp hp).2
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast hYp.le))
              (Nat.cast_nonneg p)
        _ ≤ ∑ p ∈ Nat.primesLE X, (p : ℝ) * Real.log (p : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
              mul_nonneg (Nat.cast_nonneg p)
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    rw [sum_primesLE_mul_log] at h1
    have hthX := theta_le_of_ge_2400 hX
    have hsumth := sum_theta_ge_of_ge_2400 hX
    have hX_nn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    nlinarith

end PaperLib.NumberField.Voutier

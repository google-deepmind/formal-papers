/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.AsymptoticBounds
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import PaperLib.NumberTheory.Multiplicative.SelbergDelange.QuantPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Chebyshev

/-!
# Mertens Product Bounds, Chebyshev Prime Sums, and Oscillatory Prime Sums

Deterministic analytic number theory estimates over primes, proved entirely under standard Lean
axioms:

- quantitative two-sided Mertens bounds for the Euler products
  $\prod_{p \le \lfloor y \rfloor} (1 - 1/p)^{-1}$ and
  $\prod_{p \le \lfloor y \rfloor} (1 + 1/p)$;
- Chebyshev upper bounds $\sum_{p \le \lfloor x \rfloor} (\log p) / p \le 4 \log x$ and
  $\sum_{p \le \lfloor x \rfloor} (\log p)^2 / p \le 4 (\log x)^2$;
- quantitative oscillatory cosine prime-sum bounds for
  $\bigl|\sum_{x_0 < p \le x} \frac{\cos(t \log p)}{p}\bigr|$ ($t \neq 0$, $2 \le x_0 \le x$),
  and their uniform consequence for $\log x_0 \ge \max(|t|^{-1}, (1 + |t|)^{1/A})$, derived from
  the quantitative prime number theorem `PaperLib.exists_abs_theta_sub_le` via discrete Abel
  summation and integration by parts.

## Main results

- `PaperLib.AnalyticNumberTheory.prod_primesLE_one_sub_inv_inv_bounds`,
  `PaperLib.AnalyticNumberTheory.prod_primesLE_one_add_inv_bounds`:
  two-sided $\log y$ bounds for the prime Euler products $\prod_{p \le \lfloor y \rfloor} (1 -
  1/p)^{-1}$ and $\prod_{p \le \lfloor y \rfloor} (1 + 1/p)$.
- `PaperLib.AnalyticNumberTheory.sum_primesLE_log_div_le`,
  `PaperLib.AnalyticNumberTheory.sum_primesLE_log_sq_div_le`:
  log-weighted reciprocal prime sum bounds.
- `PaperLib.AnalyticNumberTheory.exists_abs_sum_cos_log_div_prime_le`,
  `PaperLib.AnalyticNumberTheory.exists_abs_sum_cos_log_div_prime_le_uniform`:
  quantitative and uniform bounds on oscillatory cosine prime sums.

## References

- F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. **78** (1874),
  46–62, DOI: `10.1515/crll.1874.78.46`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics **163**, American Mathematical Society, Providence, RI, 2015, Part I,
  Chapters 1–2, DOI: `10.1090/gsm/163`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, Cambridge, 2007,
  Chapters 2 and 6, DOI: `10.1017/cbo9780511618314`, ISBN: `978-0-521-84903-6`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter Set
open scoped Real

namespace PaperLib.AnalyticNumberTheory

/-! ### 1. Two-Sided Mertens Bounds for Prime Euler Products -/

private lemma prod_Icc_one_sub_inv_sq (N : ℕ) (hN : 1 ≤ N) :
    ∏ n ∈ Finset.Icc 2 N, (1 - 1 / ((n : ℝ) ^ 2)) = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 2 m := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hm0, hm1]
    ring

private lemma half_le_prod_primesLE_one_sub_inv_sq (N : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ Nat.primesLE N, (1 - 1 / ((p : ℝ) ^ 2)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp; norm_num
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := fun p hp ↦ by
    obtain ⟨hple, hppr⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hppr.two_le, hple⟩
  have hterm_nn : ∀ n ∈ Finset.Icc 2 N, 0 ≤ 1 - 1 / ((n : ℝ) ^ 2) := fun n hn ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have h1 : 1 / ((n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hterm_le1 : ∀ n ∈ Finset.Icc 2 N, 1 - 1 / ((n : ℝ) ^ 2) ≤ 1 := fun n _ ↦ by
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := by positivity
    linarith
  have hle := Finset.prod_le_prod_of_subset_of_le_one₀ hsub hterm_nn fun n hn _ ↦ hterm_le1 n hn
  rw [prod_Icc_one_sub_inv_sq N hN1] at hle
  have hhalf : (1 / 2 : ℝ) ≤ ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  exact hhalf.trans hle

/-- **Two-sided Mertens bound for reciprocal Euler products:** there exist absolute constants
$0 < c_1 \le c_2$ such that $c_1 \log y \le \prod_{p \le \lfloor y \rfloor} (1 - 1/p)^{-1} \le
c_2 \log y$ for all $y \ge 2$. -/
theorem prod_primesLE_one_sub_inv_inv_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 2 ≤ y →
      c₁ * Real.log y ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) ∧
        (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) ≤ c₂ * Real.log y := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hM⟩ :=
    PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.mertens_prodOneSubInvPrime_twoSidedBounds
  have ha₁₂ : a₁ ≤ a₂ := by
    obtain ⟨h2_lo, h2_hi⟩ := hM 2 le_rfl
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact (div_le_div_iff_of_pos_right hlog2).mp (h2_lo.trans h2_hi)
  refine ⟨a₂⁻¹, a₁⁻¹, inv_pos.mpr ha₂, inv_anti₀ ha₁ ha₁₂, fun y hy ↦ ?_⟩
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  obtain ⟨hlo, hhi⟩ := hM y hy
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) :=
    lt_of_lt_of_le (div_pos ha₁ hlog_pos) hlo
  rw [Finset.prod_inv_distrib]
  constructor
  · have hinv := inv_anti₀ hprod_pos hhi
    rw [inv_div] at hinv
    rwa [inv_mul_eq_div]
  · have hinv := inv_anti₀ (div_pos ha₁ hlog_pos) hlo
    rw [inv_div] at hinv
    rwa [inv_mul_eq_div]

/-- **Two-sided Mertens bound for positive-sign Euler products:** there exist absolute constants
$0 < c_1 \le c_2$ such that $c_1 \log y \le \prod_{p \le \lfloor y \rfloor} (1 + 1/p) \le
c_2 \log y$ for all $y \ge 2$. -/
theorem prod_primesLE_one_add_inv_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 2 ≤ y →
      c₁ * Real.log y ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) ∧
        (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) ≤ c₂ * Real.log y := by
  obtain ⟨a₁, a₂, ha₁, ha₁₂, hS⟩ := prod_primesLE_one_sub_inv_inv_bounds
  refine ⟨a₁ / 2, a₂, by positivity, by linarith, fun y hy ↦ ?_⟩
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hfac : (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) =
      (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / ((p : ℝ) ^ 2))) *
        (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hsub : 1 - 1 / (p : ℝ) ≠ 0 := by
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hsub]
    field_simp [hp0]
    ring
  rw [hfac]
  obtain ⟨hS_lo, hS_hi⟩ := hS y hy
  have hS_nn : 0 ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ :=
    le_trans (by positivity) hS_lo
  have hsq_le1 : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / ((p : ℝ) ^ 2)) ≤ 1 := by
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) →
        0 ≤ ∏ p ∈ s, (1 - 1 / ((p : ℝ) ^ 2)) ∧ ∏ p ∈ s, (1 - 1 / ((p : ℝ) ^ 2)) ≤ 1 := by
      intro s
      refine Finset.induction_on s (by simp) fun p s hps ih hs ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs p (Finset.mem_insert_self p s)
      have hsub_nn : 0 ≤ 1 - 1 / ((p : ℝ) ^ 2) := by
        have : 1 / ((p : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      have hsub_le : 1 - 1 / ((p : ℝ) ^ 2) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
        linarith
      obtain ⟨hnn, hle⟩ := ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps]
      exact ⟨mul_nonneg hsub_nn hnn, by nlinarith⟩
    exact (hgen _ fun p hp ↦ (Nat.mem_primesLE.mp hp).2.two_le).2
  have hsq_ge := half_le_prod_primesLE_one_sub_inv_sq ⌊y⌋₊
  constructor
  · calc (a₁ / 2) * Real.log y = (1 / 2 : ℝ) * (a₁ * Real.log y) := by ring
      _ ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / ((p : ℝ) ^ 2))) *
            (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) :=
          mul_le_mul hsq_ge hS_lo (by positivity) (by linarith)
  · calc (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / ((p : ℝ) ^ 2))) *
            (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹)
        ≤ 1 * (a₂ * Real.log y) := mul_le_mul hsq_le1 hS_hi hS_nn zero_le_one
      _ = a₂ * Real.log y := one_mul _

/-! ### 2. Chebyshev Log-Weighted Prime Sum Bounds -/

/-- **Chebyshev log-weighted prime sum bound:** for all $x \ge 2$,
$\sum_{p \le \lfloor x \rfloor} \frac{\log p}{p} \le 4 \log x$. -/
theorem sum_primesLE_log_div_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ) ≤ 4 * Real.log x := by
  set M := ⌊x⌋₊
  have hM2 : 2 ≤ M := (Nat.le_floor_iff (by linarith)).mpr hx
  have hM1 : 1 ≤ M := by omega
  have hcheb := Nat.sum_primesLE_log_div_le hM1
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hM1) (Nat.floor_le (by linarith))
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have htwo_lt : (2 : ℝ) < 3 * Real.log 2 := by
    have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hexp2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
      have hsq := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le two_ne_zero
      rw [← Real.exp_natCast_mul] at hsq
      norm_num at hsq ⊢
      linarith
    have hlt := Real.log_lt_log (Real.exp_pos 2) hexp2
    rw [Real.log_exp, Real.log_pow] at hlt
    simpa using hlt
  linarith

/-- **Chebyshev squared-log prime sum bound:** for all $x \ge 2$,
$\sum_{p \le \lfloor x \rfloor} \frac{(\log p)^2}{p} \le 4 (\log x)^2$. -/
theorem sum_primesLE_log_sq_div_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 4 * (Real.log x) ^ 2 := by
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log x * (Real.log (p : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hple, hppr⟩ := Nat.mem_primesLE.mp hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppr.pos
        have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hple).trans (Nat.floor_le (by linarith))
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hppr.one_le)
        have hlogp_le : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log hp_pos hpx
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hlogp_le (div_nonneg hlogp_nn hp_pos.le)
    _ = Real.log x * ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.log x * (4 * Real.log x) :=
        mul_le_mul_of_nonneg_left (sum_primesLE_log_div_le hx) hlogx_nn
    _ = 4 * (Real.log x) ^ 2 := by ring

/-! ### 3. Oscillatory Cosine Prime-Sum Bounds via Quantitative PNT -/

private lemma theta_nat_sub_pred (n : ℕ) (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log n, Chebyshev.theta_eq_sum_primesLE_log (n - 1)]
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
  conv_lhs => rw [← hsucc, Nat.primesLE_succ, hsucc]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot]
    ring
  · ring

private lemma abel_sum_Icc (a g : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc (M + 1) N, (a n - a (n - 1)) * g n =
      (if M < N then a N * g N - a M * g (M + 1) +
        ∑ n ∈ Finset.Icc (M + 1) (N - 1), a n * (g n - g (n + 1)) else 0) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc (M + 1) k := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot, ih]
    simp only [Nat.add_sub_cancel]
    by_cases hMk : M < k
    · have hMk1 : M < k + 1 := by omega
      have hIcc2 : Finset.Icc (M + 1) k = insert k (Finset.Icc (M + 1) (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Icc (M + 1) (k - 1) := by simp [Finset.mem_Icc]; omega
      rw [ite_eq_left hMk, ite_eq_left hMk1, hIcc2, Finset.sum_insert hnot2]
      ring
    · have hkeq : k = M := by omega
      rw [hkeq]
      have hMk1 : M < M + 1 := Nat.lt_succ_self M
      have hemp2 : Finset.Icc (M + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [ite_eq_right (lt_irrefl M), ite_eq_left hMk1, hemp2, Finset.sum_empty]
      ring

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hhalf_lt : Real.exp (1 / 2) < 2 := by
    have hsq : (Real.exp (1 / 2)) ^ (2 : ℕ) < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      exact hexp1
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hhalf_lt
  rwa [Real.log_exp] at hlog

private lemma hasDerivAt_cos_log_div (t : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (t * Real.log s) / (s * Real.log s))
      ((-t * Real.sin (t * Real.log u) * Real.log u -
        Real.cos (t * Real.log u) * (Real.log u + 1)) / (u ^ 2 * (Real.log u) ^ 2)) u := by
  have hu0 : u ≠ 0 := by linarith
  have hlog0 : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ t * Real.log s) (t * u⁻¹) u :=
    (Real.hasDerivAt_log hu0).const_mul t
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (t * Real.log s))
      (-Real.sin (t * Real.log u) * (t * u⁻¹)) u :=
    (Real.hasDerivAt_cos _).comp u h1
  have hden : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)
  have hq := hcos.div hden (mul_ne_zero hu0 hlog0)
  refine hq.congr_deriv ?_
  field_simp [hu0, hlog0]

private lemma abs_cos_log_div_sub_le (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |Real.cos (t * Real.log b) / (b * Real.log b) -
      Real.cos (t * Real.log a) / (a * Real.log a)| ≤
      (|t| + 3) / (a ^ 2 * Real.log a) * (b - a) := by
  let g : ℝ → ℝ := fun s ↦ Real.cos (t * Real.log s) / (s * Real.log s)
  let g' : ℝ → ℝ := fun u ↦
    (-t * Real.sin (t * Real.log u) * Real.log u -
      Real.cos (t * Real.log u) * (Real.log u + 1)) / (u ^ 2 * (Real.log u) ^ 2)
  have ha1 : 1 < a := by linarith
  have hbound : ∀ u ∈ Set.Icc a b, |g' u| ≤ (|t| + 3) / (a ^ 2 * Real.log a) := by
    intro u hu
    have hu_ge : a ≤ u := hu.1
    have hu2 : 2 ≤ u := ha.trans hu_ge
    have hlogu_half : (1 / 2 : ℝ) < Real.log u :=
      half_lt_log_two.trans_le (Real.log_le_log two_pos hu2)
    have hlogu_pos : 0 < Real.log u := by linarith
    have hu_pos : 0 < u := by linarith
    dsimp only [g']
    rw [abs_div, abs_of_pos (show 0 < u ^ 2 * (Real.log u) ^ 2 by positivity)]
    have hnum : |-t * Real.sin (t * Real.log u) * Real.log u -
        Real.cos (t * Real.log u) * (Real.log u + 1)| ≤ (|t| + 3) * Real.log u := by
      have h1 : |-t * Real.sin (t * Real.log u) * Real.log u| ≤ |t| * Real.log u := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hlogu_pos]
        have hs := Real.abs_sin_le_one (t * Real.log u)
        calc |t| * |Real.sin (t * Real.log u)| * Real.log u
            ≤ |t| * 1 * Real.log u :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hs (abs_nonneg t)) hlogu_pos.le
          _ = |t| * Real.log u := by ring
      have h2 : |Real.cos (t * Real.log u) * (Real.log u + 1)| ≤ 3 * Real.log u := by
        rw [abs_mul, abs_of_pos (show 0 < Real.log u + 1 by linarith)]
        have hc := Real.abs_cos_le_one (t * Real.log u)
        nlinarith
      exact (abs_sub _ _).trans (by linarith)
    calc |-t * Real.sin (t * Real.log u) * Real.log u -
            Real.cos (t * Real.log u) * (Real.log u + 1)| / (u ^ 2 * (Real.log u) ^ 2)
        ≤ ((|t| + 3) * Real.log u) / (u ^ 2 * (Real.log u) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (|t| + 3) / (u ^ 2 * Real.log u) := by
          field_simp [hu_pos.ne', hlogu_pos.ne']
      _ ≤ (|t| + 3) / (a ^ 2 * Real.log a) := by
          have hloga_pos : 0 < Real.log a := Real.log_pos ha1
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) hu_ge 2)
            (Real.log_le_log (by linarith) hu_ge)
            hloga_pos.le (by positivity)
  have hdiff : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u := fun u hu ↦
    hasDerivAt_cos_log_div t (ha1.trans_le hu.1)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.Icc a b) (C := (|t| + 3) / (a ^ 2 * Real.log a))
    (fun u hu ↦ (hdiff u hu).hasDerivWithinAt)
    (fun u hu ↦ by simpa [Real.norm_eq_abs] using hbound u hu)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa [g, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmvt

private lemma abs_integral_cos_log_div_le {t a b : ℝ} (ht : t ≠ 0) (ha : 2 ≤ a) (hab : a ≤ b) :
    |∫ u in a..b, Real.cos (t * Real.log u) / (u * Real.log u)| ≤
      3 / (|t| * Real.log a) := by
  have ha_pos : 0 < a := by linarith
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb_ge : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab
  have hlogb_pos : 0 < Real.log b := hloga_pos.trans_le hlogb_ge
  have hsub : ∫ u in a..b, Real.cos (t * Real.log u) / (u * Real.log u) =
      ∫ v in Real.log a..Real.log b, Real.cos (t * v) / v := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := a) (b := b) (f := Real.log) (f' := fun u ↦ u⁻¹)
      (g := fun v ↦ Real.cos (t * v) / v)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        exact Real.hasDerivAt_log (ha_pos.trans_le hu.1).ne')
      (by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_inv₀.mono fun u hu ↦ (ha_pos.trans_le hu.1).ne')
      (by
        refine ContinuousOn.div (by fun_prop) continuousOn_id fun v hv ↦ ?_
        rcases hv with ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le hab] at hu
        exact (hloga_pos.trans_le (Real.log_le_log ha_pos hu.1)).ne')
    refine Eq.trans ?_ hcomp
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := (ha_pos.trans_le hu.1).ne'
    dsimp only [Function.comp_apply]
    field_simp [hu0]
  rw [hsub]
  let F : ℝ → ℝ := fun v ↦ Real.sin (t * v) / (t * v)
  have hF_deriv : ∀ v ∈ Set.uIcc (Real.log a) (Real.log b),
      HasDerivAt F (Real.cos (t * v) / v - Real.sin (t * v) / (t * v ^ 2)) v := by
    intro v hv
    rw [Set.uIcc_of_le hlogb_ge] at hv
    have hv0 : v ≠ 0 := (hloga_pos.trans_le hv.1).ne'
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (t * s)) (Real.cos (t * v) * t) v :=
      (Real.hasDerivAt_sin (t * v)).comp v ((hasDerivAt_id v).const_mul t |>.congr_deriv (by ring))
    have hden : HasDerivAt (fun s : ℝ ↦ t * s) t v :=
      (hasDerivAt_id v).const_mul t |>.congr_deriv (by ring)
    have hq := hsin.div hden (mul_ne_zero ht hv0)
    refine hq.congr_deriv ?_
    field_simp [ht, hv0]
  have hint1 : IntervalIntegrable (fun v : ℝ ↦ Real.cos (t * v) / v)
      MeasureTheory.volume (Real.log a) (Real.log b) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hlogb_ge]
    exact ContinuousOn.div (by fun_prop) continuousOn_id fun v hv ↦ (hloga_pos.trans_le hv.1).ne'
  have hint2 : IntervalIntegrable (fun v : ℝ ↦ Real.sin (t * v) / (t * v ^ 2))
      MeasureTheory.volume (Real.log a) (Real.log b) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hlogb_ge]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦
      mul_ne_zero ht (pow_ne_zero 2 (hloga_pos.trans_le hv.1).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have heq : ∫ v in Real.log a..Real.log b, Real.cos (t * v) / v =
      (F (Real.log b) - F (Real.log a)) +
        ∫ v in Real.log a..Real.log b, Real.sin (t * v) / (t * v ^ 2) := by
    linarith
  rw [heq]
  have hFb : |F (Real.log b)| ≤ 1 / (|t| * Real.log a) := by
    dsimp only [F]
    rw [abs_div, abs_mul, abs_of_pos hlogb_pos]
    calc |Real.sin (t * Real.log b)| / (|t| * Real.log b)
        ≤ 1 / (|t| * Real.log b) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ ≤ 1 / (|t| * Real.log a) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hlogb_ge (by positivity))
  have hFa : |F (Real.log a)| ≤ 1 / (|t| * Real.log a) := by
    dsimp only [F]
    rw [abs_div, abs_mul, abs_of_pos hloga_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hint_bd : |∫ v in Real.log a..Real.log b, Real.sin (t * v) / (t * v ^ 2)| ≤
      1 / (|t| * Real.log a) := by
    have hderiv_inv : ∀ v ∈ Set.uIcc (Real.log a) (Real.log b),
        HasDerivAt (fun s : ℝ ↦ -(1 / (|t| * s))) (1 / (|t| * v ^ 2)) v := by
      intro v hv
      rw [Set.uIcc_of_le hlogb_ge] at hv
      have hv0 : v ≠ 0 := (hloga_pos.trans_le hv.1).ne'
      have h1 : HasDerivAt (fun s : ℝ ↦ |t| * s) |t| v :=
        ((hasDerivAt_id v).const_mul |t|).congr_deriv (by ring)
      have h2 := (h1.inv (mul_ne_zero (abs_ne_zero.mpr ht) hv0)).neg
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [one_div])).congr_deriv ?_
      field_simp [abs_ne_zero.mpr ht, hv0]
    have hint_g : IntervalIntegrable (fun v : ℝ ↦ 1 / (|t| * v ^ 2))
        MeasureTheory.volume (Real.log a) (Real.log b) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hlogb_ge]
      exact ContinuousOn.div continuousOn_const (by fun_prop) fun v hv ↦
        mul_ne_zero (abs_ne_zero.mpr ht) (pow_ne_zero 2 (hloga_pos.trans_le hv.1).ne')
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (a := Real.log a) (b := Real.log b)
      (f := fun v : ℝ ↦ Real.sin (t * v) / (t * v ^ 2))
      (g := fun v : ℝ ↦ 1 / (|t| * v ^ 2))
      hlogb_ge
      (Filter.Eventually.of_forall fun v hv ↦ by
        have hv_pos : 0 < v := hloga_pos.trans hv.1
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hv_pos 2)]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
      hint_g
    rw [Real.norm_eq_abs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hint_g] at hnorm
    have hnn : (0 : ℝ) ≤ 1 / (|t| * Real.log b) := by positivity
    linarith
  calc |(F (Real.log b) - F (Real.log a)) +
          ∫ v in Real.log a..Real.log b, Real.sin (t * v) / (t * v ^ 2)|
      ≤ |F (Real.log b) - F (Real.log a)| +
          |∫ v in Real.log a..Real.log b, Real.sin (t * v) / (t * v ^ 2)| := abs_add_le _ _
    _ ≤ |F (Real.log b)| + |F (Real.log a)| +
          |∫ v in Real.log a..Real.log b, Real.sin (t * v) / (t * v ^ 2)| := by
        linarith [abs_sub (F (Real.log b)) (F (Real.log a))]
    _ ≤ 1 / (|t| * Real.log a) + 1 / (|t| * Real.log a) + 1 / (|t| * Real.log a) := by linarith
    _ = 3 / (|t| * Real.log a) := by ring

private lemma sum_Icc_inv_mul_log_rpow_le (A : ℝ) (hA : 0 < A) (M N : ℕ) (hM : 2 ≤ M)
    (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A + 1)) ≤
      1 / (A * (Real.log (M : ℝ)) ^ A) := by
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  have hstep : ∀ n ∈ Finset.Icc (M + 1) N,
      (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A + 1)) ≤
        1 / (A * (Real.log ((n - 1 : ℕ) : ℝ)) ^ A) -
          1 / (A * (Real.log (n : ℝ)) ^ A) := fun n hn ↦ by
    have hnM : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnm1_gt1 : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n - 1 by omega)
    have hlog_nm1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos hnm1_gt1
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
    have hderiv : ∀ u ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt (fun s : ℝ ↦ -(A⁻¹ * (Real.log s) ^ (-A)))
          (1 / (u * (Real.log u) ^ (A + 1))) u := by
      intro u hu
      rw [Set.uIcc_of_le hle_n] at hu
      have hu1 : 1 < u := hnm1_gt1.trans_le hu.1
      have hu0 : u ≠ 0 := by linarith
      have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
      have hlogu0 : Real.log u ≠ 0 := hlogu_pos.ne'
      have hrpow : HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ (-A))
          (u⁻¹ * (-A) * (Real.log u) ^ (-A - 1)) u :=
        (Real.hasDerivAt_log hu0).rpow_const (Or.inl hlogu0)
      have hanti := (hrpow.const_mul A⁻¹).neg
      refine hanti.congr_deriv ?_
      rw [show -A - 1 = -(A + 1) by ring, Real.rpow_neg hlogu_pos.le]
      have hrpow_ne : (Real.log u) ^ (A + 1) ≠ 0 := (Real.rpow_pos_of_pos hlogu_pos _).ne'
      field_simp [hA.ne', hu0, hrpow_ne]
    have hint : IntervalIntegrable (fun u : ℝ ↦ 1 / (u * (Real.log u) ^ (A + 1)))
        MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle_n]
      have hlog_c : ContinuousOn Real.log (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
        Real.continuousOn_log.mono fun u hu ↦ (zero_lt_one.trans (hnm1_gt1.trans_le hu.1)).ne'
      have hrpow_c : ContinuousOn (fun u : ℝ ↦ (Real.log u) ^ (A + 1))
          (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
        hlog_c.rpow_const fun u hu ↦ Or.inl (Real.log_pos (hnm1_gt1.trans_le hu.1)).ne'
      refine ContinuousOn.div continuousOn_const (continuousOn_id.mul hrpow_c) fun u hu ↦ ?_
      have hu1 : 1 < u := hnm1_gt1.trans_le hu.1
      exact mul_ne_zero (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hu1) _).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hmono : ∫ _u in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
          (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A + 1)) ≤
        ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), 1 / (u * (Real.log u) ^ (A + 1)) := by
      refine intervalIntegral.integral_mono_on hle_n intervalIntegrable_const hint fun u hu ↦ ?_
      have hu1 : 1 < u := hnm1_gt1.trans_le hu.1
      have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      exact mul_le_mul hu.2
        (Real.rpow_le_rpow hlogu_pos.le (Real.log_le_log (by linarith) hu.2) (by linarith))
        (by positivity) (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by linarith, one_mul, hftc] at hmono
    rw [Real.rpow_neg hlog_n_pos.le, Real.rpow_neg hlog_nm1_pos.le] at hmono
    have hn_eq : A⁻¹ * ((Real.log (n : ℝ)) ^ A)⁻¹ = 1 / (A * (Real.log (n : ℝ)) ^ A) := by
      ring_nf
    have hnm1_eq : A⁻¹ * ((Real.log ((n - 1 : ℕ) : ℝ)) ^ A)⁻¹ =
        1 / (A * (Real.log ((n - 1 : ℕ) : ℝ)) ^ A) := by
      ring_nf
    linarith
  have htelesc : ∀ k : ℕ, M ≤ k →
      ∑ n ∈ Finset.Icc (M + 1) k,
        (1 / (A * (Real.log ((n - 1 : ℕ) : ℝ)) ^ A) - 1 / (A * (Real.log (n : ℝ)) ^ A)) =
        1 / (A * (Real.log (M : ℝ)) ^ A) - 1 / (A * (Real.log (k : ℝ)) ^ A) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Finset.Icc (M + 1) (m + 1) = insert (m + 1) (Finset.Icc (M + 1) m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc (M + 1) m := by simp [Finset.mem_Icc]
      rw [hIcc, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    hlogM_pos.trans_le (Real.log_le_log (by linarith) (by exact_mod_cast hMN))
  calc ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A + 1))
      ≤ ∑ n ∈ Finset.Icc (M + 1) N,
          (1 / (A * (Real.log ((n - 1 : ℕ) : ℝ)) ^ A) - 1 / (A * (Real.log (n : ℝ)) ^ A)) :=
        Finset.sum_le_sum hstep
    _ = 1 / (A * (Real.log (M : ℝ)) ^ A) - 1 / (A * (Real.log (N : ℝ)) ^ A) := htelesc N hMN
    _ ≤ 1 / (A * (Real.log (M : ℝ)) ^ A) := by
        have : (0 : ℝ) ≤ 1 / (A * (Real.log (N : ℝ)) ^ A) := by positivity
        linarith

private lemma sum_Icc_inv_sq_le (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  have hstep : ∀ n ∈ Finset.Icc (M + 1) N,
      (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) ≤
        2 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := fun n hn ↦ by
    have hnM : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnm1_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [show 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) by
      field_simp [h1.ne', h2.ne']; linarith]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htelesc : ∀ k : ℕ, M ≤ k →
      ∑ n ∈ Finset.Icc (M + 1) k, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (M : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Finset.Icc (M + 1) (m + 1) = insert (m + 1) (Finset.Icc (M + 1) m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc (M + 1) m := by simp [Finset.mem_Icc]
      rw [hIcc, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]
      ring
  calc ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc (M + 1) N, 2 * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = 2 * (1 / (M : ℝ) - 1 / (N : ℝ)) := by rw [← Finset.mul_sum, htelesc N hMN]
    _ = 2 / (M : ℝ) - 2 / (N : ℝ) := by ring
    _ ≤ 2 / (M : ℝ) := by
        have : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
        linarith

private lemma rpow_div_exp_le {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) :
    u ^ A ≤ A ^ A * Real.exp u := by
  have h1 : u / A ≤ Real.exp (u / A) := by linarith [Real.add_one_le_exp (u / A)]
  have hp := Real.rpow_le_rpow (by positivity) h1 hA.le
  rw [Real.div_rpow hu hA.le, ← Real.exp_mul, div_mul_cancel₀ u hA.ne'] at hp
  have hpos : (0 : ℝ) < A ^ A := Real.rpow_pos_of_pos hA A
  exact (div_le_iff₀ hpos).mp hp |>.trans_eq (mul_comm _ _)

/-- **Quantitative oscillatory cosine prime-sum bound:** for every real $A > 0$, there exists a
constant $C > 0$ depending only on $A$ such that for all $t \neq 0$ and all $2 \le x_0 \le x$,
$\bigl|\sum_{x_0 < p \le x} \frac{\cos(t \log p)}{p}\bigr| \le
C \bigl(\frac{1}{|t| \log x_0} + \frac{1 + |t|}{(\log x_0)^A}\bigr)$. -/
theorem exists_abs_sum_cos_log_div_prime_le {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t x₀ x : ℝ), t ≠ 0 → 2 ≤ x₀ → x₀ ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x₀⌋₊, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
        C * (1 / (|t| * Real.log x₀) + (1 + |t|) / (Real.log x₀) ^ A) := by
  obtain ⟨CA, hCA, hPNT⟩ := PaperLib.exists_abs_theta_sub_le A hA
  refine ⟨6 + 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A,
    by positivity, fun t x₀ x ht hx₀ hx₀x ↦ ?_⟩
  set M := ⌊x₀⌋₊
  set N := ⌊x⌋₊
  have hMN : M ≤ N := Nat.floor_mono hx₀x
  have hM2 : 2 ≤ M := (Nat.le_floor_iff (by linarith)).mpr hx₀
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos (by linarith)
  by_cases hMeq : M = N
  · have hemp : Nat.primesLE N \ Nat.primesLE M = ∅ := by rw [hMeq, Finset.sdiff_self]
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity
  have hMltN : M < N := lt_of_le_of_ne hMN hMeq
  have hM_ge_half : x₀ / 2 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one x₀
    linarith
  have hlogM_ge : Real.log x₀ / 2 ≤ Real.log (M : ℝ) := by
    have hx₀_le_Msq : x₀ ≤ (M : ℝ) ^ (2 : ℕ) := by
      have hlt := Nat.lt_floor_add_one x₀
      nlinarith
    have hle := Real.log_le_log (by linarith) hx₀_le_Msq
    rw [Real.log_pow] at hle
    norm_num at hle
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hinv_log_le2 : ∀ {y : ℝ}, 2 ≤ y → 1 / Real.log y ≤ 2 := fun {y} hy ↦ by
    have hhalf : (1 / 2 : ℝ) < Real.log y :=
      half_lt_log_two.trans_le (Real.log_le_log two_pos hy)
    rw [div_le_iff₀ (Real.log_pos (by linarith))]
    linarith
  have hpow_M_inv : ∀ {y : ℝ}, Real.log x₀ / 2 ≤ Real.log y →
      1 / (Real.log y) ^ A ≤ (2 : ℝ) ^ A / (Real.log x₀) ^ A := fun {y} hy ↦ by
    have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hy
    have hp := Real.rpow_le_rpow (by positivity) hy hA.le
    rw [Real.div_rpow hlogx₀_pos.le zero_le_two] at hp
    have hmul : (Real.log x₀) ^ A ≤ (2 : ℝ) ^ A * (Real.log y) ^ A := by
      rwa [div_le_iff₀ (Real.rpow_pos_of_pos two_pos A), mul_comm] at hp
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogy_pos A) (Real.rpow_pos_of_pos hlogx₀_pos A)]
    simpa [mul_comm] using hmul
  let g : ℕ → ℝ := fun n ↦ Real.cos (t * Real.log (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ))
  let E : ℕ → ℝ := fun n ↦ Chebyshev.theta (n : ℝ) - (n : ℝ)
  have hsum_eq : ∑ p ∈ Nat.primesLE N \ Nat.primesLE M,
        Real.cos (t * Real.log (p : ℝ)) / (p : ℝ) =
      ∑ n ∈ Finset.Icc (M + 1) N, (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) *
        g n := by
    have hsub : Nat.primesLE N \ Nat.primesLE M = (Finset.Icc (M + 1) N).filter Nat.Prime := by
      ext n; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hnN, hp⟩, hnot⟩
        refine ⟨⟨?_, hnN⟩, hp⟩
        by_contra hle; exact hnot ⟨by omega, hp⟩
      · rintro ⟨⟨hMn, hnN⟩, hp⟩
        exact ⟨⟨hnN, hp⟩, fun ⟨h, _⟩ ↦ by omega⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [theta_nat_sub_pred n hn1]
    split_ifs with hp
    · have hlogn : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      dsimp only [g]
      field_simp [hlogn]
    · simp
  rw [hsum_eq]
  have hsplit : ∀ n ∈ Finset.Icc (M + 1) N,
      (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) * g n =
        g n + (E n - E (n - 1)) * g n := fun n hn ↦ by
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) hn1; simpa using this
    dsimp only [E]
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have habel := abel_sum_Icc E g M N hMN
  rw [ite_eq_left hMltN] at habel
  rw [habel]
  -- Bound Part 1: |∑ g n|
  have hpart1 : |∑ n ∈ Finset.Icc (M + 1) N, g n| ≤
      6 / (|t| * Real.log x₀) + 24 * A ^ A * ((1 + |t|) / (Real.log x₀) ^ A) := by
    have hint_cos_log : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
        IntervalIntegrable (fun u : ℝ ↦ Real.cos (t * Real.log u) / (u * Real.log u))
          MeasureTheory.volume a b := fun {a b} ha hab ↦ by
      have ha1 : 1 < a := by linarith
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      have hlog_cont : ContinuousOn Real.log (Set.Icc a b) :=
        Real.continuousOn_log.mono fun u hu ↦ (zero_lt_one.trans (ha1.trans_le hu.1)).ne'
      refine ContinuousOn.div
        (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlog_cont))
        (continuousOn_id.mul hlog_cont) fun u hu ↦ ?_
      have hu1 : 1 < u := ha1.trans_le hu.1
      exact mul_ne_zero (zero_lt_one.trans hu1).ne' (Real.log_pos hu1).ne'
    have hint_sum_gen : ∀ k : ℕ, M ≤ k →
        ∫ u in (M : ℝ)..(k : ℝ), Real.cos (t * Real.log u) / (u * Real.log u) =
          ∑ n ∈ Finset.Icc (M + 1) k, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
            Real.cos (t * Real.log u) / (u * Real.log u) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hIcc : Finset.Icc (M + 1) (j + 1) = insert (j + 1) (Finset.Icc (M + 1) j) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : j + 1 ∉ Finset.Icc (M + 1) j := by simp [Finset.mem_Icc]
        rw [hIcc, Finset.sum_insert hnot, ← ih]
        simp only [Nat.add_sub_cancel]
        have hMj : (M : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        have hjj1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ j)
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_cos_log hM_ge2 hMj) (hint_cos_log (hM_ge2.trans hMj) hjj1)).symm.trans
          (add_comm _ _)
    have hint_sum := hint_sum_gen N hMN
    have hdiff_eq : (∑ n ∈ Finset.Icc (M + 1) N, g n) -
        (∫ u in (M : ℝ)..(N : ℝ), Real.cos (t * Real.log u) / (u * Real.log u)) =
        ∑ n ∈ Finset.Icc (M + 1) N, (g n - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
          Real.cos (t * Real.log u) / (u * Real.log u)) := by
      rw [hint_sum, Finset.sum_sub_distrib]
    have hdiff_bd : |∑ n ∈ Finset.Icc (M + 1) N, (g n - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
          Real.cos (t * Real.log u) / (u * Real.log u))| ≤
        2 * (|t| + 3) * (2 / (M : ℝ)) := by
      calc |∑ n ∈ Finset.Icc (M + 1) N, (g n - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
              Real.cos (t * Real.log u) / (u * Real.log u))|
          ≤ ∑ n ∈ Finset.Icc (M + 1) N, |g n - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
              Real.cos (t * Real.log u) / (u * Real.log u)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc (M + 1) N, 2 * (|t| + 3) * (1 / (((n - 1 : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hnM : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnm1_geM : (M : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show M ≤ n - 1 by omega)
            have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := hM_pos.trans_le hnm1_geM
            have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
            have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
              have := Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega); simp at this; linarith
            have hgn_int : g n = ∫ _u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g n := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
            rw [hgn_int, ← intervalIntegral.integral_sub intervalIntegrable_const
              (hint_cos_log (hM_ge2.trans hnm1_geM) hnm1_le)]
            have hnb := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ))
              (C := 2 * (|t| + 3) * (1 / (((n - 1 : ℕ) : ℝ) ^ 2)))
              (fun u hu ↦ by
                rw [Set.uIoc_of_le hnm1_le] at hu
                have hu_ge : 2 ≤ u := hM_ge2.trans (hnm1_geM.trans hu.1.le)
                have hmv := abs_cos_log_div_sub_le t hu_ge hu.2
                have hlogu_half : (1 / 2 : ℝ) < Real.log u :=
                  half_lt_log_two.trans_le (Real.log_le_log two_pos hu_ge)
                have hdiff_le1 : (n : ℝ) - u ≤ 1 := by linarith [hu.1, hlen]
                rw [Real.norm_eq_abs]
                calc |g n - Real.cos (t * Real.log u) / (u * Real.log u)|
                    ≤ (|t| + 3) / (u ^ 2 * Real.log u) * ((n : ℝ) - u) := hmv
                  _ ≤ (|t| + 3) / (u ^ 2 * Real.log u) * 1 :=
                      mul_le_mul_of_nonneg_left hdiff_le1 (by positivity)
                  _ = (|t| + 3) / (u ^ 2 * Real.log u) := mul_one _
                  _ ≤ (|t| + 3) / (((n - 1 : ℕ) : ℝ) ^ 2 * (1 / 2)) := by
                      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                      exact mul_le_mul (pow_le_pow_left₀ hnm1_pos.le hu.1.le 2)
                        hlogu_half.le (by norm_num) (by positivity)
                  _ = 2 * (|t| + 3) * (1 / (((n - 1 : ℕ) : ℝ) ^ 2)) := by ring)
            simpa [Real.norm_eq_abs, hlen] using hnb
        _ = 2 * (|t| + 3) * ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (|t| + 3) * (2 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le M N hM2 hMN) (by positivity)
    have hmain_int := abs_integral_cos_log_div_le ht hM_ge2 (Nat.cast_le.mpr hMN)
    have hmain_bd : 3 / (|t| * Real.log (M : ℝ)) ≤ 6 / (|t| * Real.log x₀) := by
      have ht_pos : 0 < |t| := abs_pos.mpr ht
      calc 3 / (|t| * Real.log (M : ℝ))
          ≤ 3 / (|t| * (Real.log x₀ / 2)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hlogM_ge ht_pos.le)
        _ = 6 / (|t| * Real.log x₀) := by ring
    have hrem_bd : 2 * (|t| + 3) * (2 / (M : ℝ)) ≤
        24 * A ^ A * ((1 + |t|) / (Real.log x₀) ^ A) := by
      have hexp := rpow_div_exp_le hA hlogx₀_pos.le
      rw [Real.exp_log (by linarith)] at hexp
      have hinv_x₀ : 1 / x₀ ≤ A ^ A / (Real.log x₀) ^ A := by
        rw [div_le_div_iff₀ (by linarith) (Real.rpow_pos_of_pos hlogx₀_pos A)]
        linarith
      have hinv_M : 1 / (M : ℝ) ≤ 2 * (A ^ A / (Real.log x₀) ^ A) := by
        have hM_inv : 1 / (M : ℝ) ≤ 2 / x₀ := by
          rw [div_le_div_iff₀ hM_pos (by linarith)]
          linarith
        calc 1 / (M : ℝ) ≤ 2 / x₀ := hM_inv
          _ = 2 * (1 / x₀) := by ring
          _ ≤ 2 * (A ^ A / (Real.log x₀) ^ A) := mul_le_mul_of_nonneg_left hinv_x₀ zero_le_two
      have ht3 : |t| + 3 ≤ 3 * (1 + |t|) := by linarith [abs_nonneg t]
      calc 2 * (|t| + 3) * (2 / (M : ℝ)) = 4 * (|t| + 3) * (1 / (M : ℝ)) := by ring
        _ ≤ 4 * (3 * (1 + |t|)) * (2 * (A ^ A / (Real.log x₀) ^ A)) :=
            mul_le_mul (by linarith) hinv_M (by positivity) (by positivity)
        _ = 24 * A ^ A * ((1 + |t|) / (Real.log x₀) ^ A) := by ring
    have htri : |∑ n ∈ Finset.Icc (M + 1) N, g n| ≤
        |∫ u in (M : ℝ)..(N : ℝ), Real.cos (t * Real.log u) / (u * Real.log u)| +
          |(∑ n ∈ Finset.Icc (M + 1) N, g n) -
            (∫ u in (M : ℝ)..(N : ℝ), Real.cos (t * Real.log u) / (u * Real.log u))| := by
      have h := abs_add_le
        (∫ u in (M : ℝ)..(N : ℝ), Real.cos (t * Real.log u) / (u * Real.log u))
        ((∑ n ∈ Finset.Icc (M + 1) N, g n) -
          (∫ u in (M : ℝ)..(N : ℝ), Real.cos (t * Real.log u) / (u * Real.log u)))
      simpa using h
    rw [hdiff_eq] at htri
    linarith
  -- Bound Part 2: |E N * g N - E M * g (M + 1)|
  have hpart2 : |E N * g N - E M * g (M + 1)| ≤
      (2 : ℝ) ^ (A + 2) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := by
    have hbd_val : ∀ {y : ℝ}, 2 ≤ y → Real.log x₀ / 2 ≤ Real.log y →
        CA / ((Real.log y) ^ A * Real.log y) ≤
          (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := fun {y} hy2 hy_ge ↦ by
      have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
      have h1 : CA / ((Real.log y) ^ A * Real.log y) =
          CA * (1 / (Real.log y) ^ A) * (1 / Real.log y) := by ring
      rw [h1]
      have hmul : CA * (1 / (Real.log y) ^ A) * (1 / Real.log y) ≤
          CA * ((2 : ℝ) ^ A / (Real.log x₀) ^ A) * 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hpow_M_inv hy_ge) hCA.le)
          (hinv_log_le2 hy2) (by positivity) (by positivity)
      have h2eq : (2 : ℝ) ^ A * 2 = (2 : ℝ) ^ (A + 1) := by
        rw [Real.rpow_add_one two_ne_zero A]
      have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
      calc CA * (1 / (Real.log y) ^ A) * (1 / Real.log y)
          ≤ CA * ((2 : ℝ) ^ A / (Real.log x₀) ^ A) * 2 := hmul
        _ = (2 : ℝ) ^ (A + 1) * CA * (1 / (Real.log x₀) ^ A) := by
            rw [← h2eq]; ring
        _ ≤ (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right h1t (by positivity)
    have hEN : |E N * g N| ≤ (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := hM_ge2.trans (Nat.cast_le.mpr hMN)
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hlogN_ge : Real.log x₀ / 2 ≤ Real.log (N : ℝ) :=
        hlogM_ge.trans (Real.log_le_log hM_pos (Nat.cast_le.mpr hMN))
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      have h1 : |E N| ≤ CA * (N : ℝ) / (Real.log (N : ℝ)) ^ A := hPNT (N : ℝ) hN2
      have hgN : |g N| ≤ 1 / ((N : ℝ) * Real.log (N : ℝ)) := by
        dsimp only [g]
        rw [abs_div, abs_of_pos (show 0 < (N : ℝ) * Real.log (N : ℝ) by positivity)]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      rw [abs_mul]
      calc |E N| * |g N| ≤ (CA * (N : ℝ) / (Real.log (N : ℝ)) ^ A) *
              (1 / ((N : ℝ) * Real.log (N : ℝ))) :=
            mul_le_mul h1 hgN (abs_nonneg _) (by positivity)
        _ = CA / ((Real.log (N : ℝ)) ^ A * Real.log (N : ℝ)) := by
            field_simp [hNpos.ne', hlogN_pos.ne']
        _ ≤ (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := hbd_val hN2 hlogN_ge
    have hEM : |E M * g (M + 1)| ≤ (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := by
      have h1 : |E M| ≤ CA * (M : ℝ) / (Real.log (M : ℝ)) ^ A := hPNT (M : ℝ) hM_ge2
      have hgM1 : |g (M + 1)| ≤ 1 / ((M : ℝ) * Real.log (M : ℝ)) := by
        dsimp only [g]
        have hM1_ge : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ M)
        have hlogM1_pos : 0 < Real.log ((M + 1 : ℕ) : ℝ) :=
          hlogM_pos.trans_le (Real.log_le_log hM_pos hM1_ge)
        rw [abs_div,
          abs_of_pos (show 0 < ((M + 1 : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) by positivity)]
        calc |Real.cos (t * Real.log ((M + 1 : ℕ) : ℝ))| /
              (((M + 1 : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ))
            ≤ 1 / (((M + 1 : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
          _ ≤ 1 / ((M : ℝ) * Real.log (M : ℝ)) := by
              refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
              exact mul_le_mul hM1_ge (Real.log_le_log hM_pos hM1_ge) hlogM_pos.le (by positivity)
      rw [abs_mul]
      calc |E M| * |g (M + 1)| ≤ (CA * (M : ℝ) / (Real.log (M : ℝ)) ^ A) *
              (1 / ((M : ℝ) * Real.log (M : ℝ))) :=
            mul_le_mul h1 hgM1 (abs_nonneg _) (by positivity)
        _ = CA / ((Real.log (M : ℝ)) ^ A * Real.log (M : ℝ)) := by
            field_simp [hM_pos.ne', hlogM_pos.ne']
        _ ≤ (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := hbd_val hM_ge2 hlogM_ge
    have h2eq : 2 * (2 : ℝ) ^ (A + 1) = (2 : ℝ) ^ (A + 2) := by
      rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add_one two_ne_zero (A + 1)]
      ring
    calc |E N * g N - E M * g (M + 1)| ≤ |E N * g N| + |E M * g (M + 1)| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) +
            (2 : ℝ) ^ (A + 1) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := by linarith
      _ = (2 : ℝ) ^ (A + 2) * CA * ((1 + |t|) / (Real.log x₀) ^ A) := by
          rw [← h2eq]; ring
  -- Bound Part 3: |∑ E n * (g n - g (n + 1))|
  have hpart3 : |∑ n ∈ Finset.Icc (M + 1) (N - 1), E n * (g n - g (n + 1))| ≤
      (3 * (2 : ℝ) ^ A * CA / A) * ((1 + |t|) / (Real.log x₀) ^ A) := by
    have hpt : ∀ n ∈ Finset.Icc (M + 1) (N - 1),
        |E n * (g n - g (n + 1))| ≤
          CA * (|t| + 3) * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A + 1))) := fun n hn ↦ by
      have hnM : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hE : |E n| ≤ CA * (n : ℝ) / (Real.log (n : ℝ)) ^ A := hPNT (n : ℝ) hn2
      have hgdiff : |g n - g (n + 1)| ≤ (|t| + 3) / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
        rw [abs_sub_comm]
        have hmv := abs_cos_log_div_sub_le t hn2 (Nat.cast_le.mpr (Nat.le_succ n))
        have h1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        simpa [g, h1] using hmv
      rw [abs_mul]
      calc |E n| * |g n - g (n + 1)|
          ≤ (CA * (n : ℝ) / (Real.log (n : ℝ)) ^ A) *
              ((|t| + 3) / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) :=
            mul_le_mul hE hgdiff (abs_nonneg _) (by positivity)
        _ = CA * (|t| + 3) * (1 / ((n : ℝ) * ((Real.log (n : ℝ)) ^ A * Real.log (n : ℝ)))) := by
            field_simp [hn_pos.ne', hlogn_pos.ne']
        _ = CA * (|t| + 3) * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A + 1))) := by
            rw [← Real.rpow_add_one hlogn_pos.ne']
    have hsum_bd := sum_Icc_inv_mul_log_rpow_le A hA M (N - 1) hM2 (by omega)
    have hrem_fac : (|t| + 3) * (1 / (A * (Real.log (M : ℝ)) ^ A)) ≤
        (3 * (2 : ℝ) ^ A / A) * ((1 + |t|) / (Real.log x₀) ^ A) := by
      have ht3 : |t| + 3 ≤ 3 * (1 + |t|) := by linarith [abs_nonneg t]
      have hM_inv := hpow_M_inv hlogM_ge
      calc (|t| + 3) * (1 / (A * (Real.log (M : ℝ)) ^ A))
          = (|t| + 3) / A * (1 / (Real.log (M : ℝ)) ^ A) := by ring
        _ ≤ (3 * (1 + |t|) / A) * ((2 : ℝ) ^ A / (Real.log x₀) ^ A) :=
            mul_le_mul (div_le_div_of_nonneg_right ht3 hA.le) hM_inv (by positivity) (by positivity)
        _ = (3 * (2 : ℝ) ^ A / A) * ((1 + |t|) / (Real.log x₀) ^ A) := by ring
    calc |∑ n ∈ Finset.Icc (M + 1) (N - 1), E n * (g n - g (n + 1))|
        ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1), |E n * (g n - g (n + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1),
            CA * (|t| + 3) * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A + 1))) :=
          Finset.sum_le_sum hpt
      _ = CA * (|t| + 3) *
            ∑ n ∈ Finset.Icc (M + 1) (N - 1), (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (A +
              1)) := by
          rw [← Finset.mul_sum]
      _ ≤ CA * (|t| + 3) * (1 / (A * (Real.log (M : ℝ)) ^ A)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = CA * ((|t| + 3) * (1 / (A * (Real.log (M : ℝ)) ^ A))) := by ring
      _ ≤ CA * ((3 * (2 : ℝ) ^ A / A) * ((1 + |t|) / (Real.log x₀) ^ A)) :=
          mul_le_mul_of_nonneg_left hrem_fac hCA.le
      _ = (3 * (2 : ℝ) ^ A * CA / A) * ((1 + |t|) / (Real.log x₀) ^ A) := by ring
  -- Combine all three bounds
  set u₁ : ℝ := 1 / (|t| * Real.log x₀)
  set u₂ : ℝ := (1 + |t|) / (Real.log x₀) ^ A
  have hu₁_nn : 0 ≤ u₁ := by positivity
  have hu₂_nn : 0 ≤ u₂ := by positivity
  have hC1 : 6 ≤ 6 + 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A := by
    have : 0 ≤ 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A := by positivity
    linarith
  have hC2 : 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A ≤
      6 + 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A := by linarith
  calc |(∑ n ∈ Finset.Icc (M + 1) N, g n) +
          (E N * g N - E M * g (M + 1) +
            ∑ n ∈ Finset.Icc (M + 1) (N - 1), E n * (g n - g (n + 1)))|
      ≤ |∑ n ∈ Finset.Icc (M + 1) N, g n| +
          |E N * g N - E M * g (M + 1)| +
          |∑ n ∈ Finset.Icc (M + 1) (N - 1), E n * (g n - g (n + 1))| := by
        have h1 := abs_add_le (∑ n ∈ Finset.Icc (M + 1) N, g n)
          (E N * g N - E M * g (M + 1) +
            ∑ n ∈ Finset.Icc (M + 1) (N - 1), E n * (g n - g (n + 1)))
        have h2 := abs_add_le (E N * g N - E M * g (M + 1))
          (∑ n ∈ Finset.Icc (M + 1) (N - 1), E n * (g n - g (n + 1)))
        linarith
    _ ≤ (6 * u₁ + 24 * A ^ A * u₂) + (2 : ℝ) ^ (A + 2) * CA * u₂ +
          (3 * (2 : ℝ) ^ A * CA / A) * u₂ := by
        have h6 : 6 / (|t| * Real.log x₀) = 6 * u₁ := by dsimp only [u₁]; ring
        rw [h6] at hpart1
        exact add_le_add (add_le_add hpart1 hpart2) hpart3
    _ = 6 * u₁ + (24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A) * u₂ := by
        ring
    _ ≤ (6 + 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A) * u₁ +
          (6 + 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A) * u₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hu₁_nn) (mul_le_mul_of_nonneg_right hC2 hu₂_nn)
    _ = (6 + 24 * A ^ A + (2 : ℝ) ^ (A + 2) * CA + 3 * (2 : ℝ) ^ A * CA / A) * (u₁ + u₂) := by
        ring

/-- **Uniform oscillatory cosine prime-sum bound:** for every real $A > 0$, there exists a constant
$B_0 > 0$ depending only on $A$ such that for all $t \neq 0$ and all $2 \le x_0 \le x$ satisfying
$\log x_0 \ge \max(|t|^{-1}, (1 + |t|)^{1/A})$,
$\bigl|\sum_{x_0 < p \le x} \frac{\cos(t \log p)}{p}\bigr| \le B_0$. -/
theorem exists_abs_sum_cos_log_div_prime_le_uniform {A : ℝ} (hA : 0 < A) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (t x₀ x : ℝ), t ≠ 0 → 2 ≤ x₀ → |t|⁻¹ ≤ Real.log x₀ →
      (1 + |t|) ^ (1 / A) ≤ Real.log x₀ → x₀ ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x₀⌋₊, Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)| ≤
        B₀ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sum_cos_log_div_prime_le hA
  refine ⟨2 * C, by positivity, fun t x₀ x ht hx₀ hlog_t hlog_pow hx₀x ↦ ?_⟩
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos (by linarith)
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hterm1 : 1 / (|t| * Real.log x₀) ≤ 1 := by
    have h1 : 1 ≤ |t| * Real.log x₀ := by
      have := mul_le_mul_of_nonneg_left hlog_t ht_pos.le
      rwa [mul_inv_cancel₀ ht_pos.ne'] at this
    exact (div_le_one (mul_pos ht_pos hlogx₀_pos)).mpr h1
  have hterm2 : (1 + |t|) / (Real.log x₀) ^ A ≤ 1 := by
    have hp := Real.rpow_le_rpow (by positivity) hlog_pow hA.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hA.ne', Real.rpow_one] at hp
    exact (div_le_one (Real.rpow_pos_of_pos hlogx₀_pos A)).mpr hp
  calc |∑ p ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x₀⌋₊,
          Real.cos (t * Real.log (p : ℝ)) / (p : ℝ)|
      ≤ C * (1 / (|t| * Real.log x₀) + (1 + |t|) / (Real.log x₀) ^ A) :=
        hbound t x₀ x ht hx₀ hx₀x
    _ ≤ C * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = 2 * C := by ring

end PaperLib.AnalyticNumberTheory

end

end

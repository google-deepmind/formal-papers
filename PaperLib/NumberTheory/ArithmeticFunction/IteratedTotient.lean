/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerProduct.MertensProduct
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Primorial

import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Iterated Euler Totients, Halving Decay, and Primorial Mertens Bounds

This module develops reusable infrastructure for iterated Euler totient functions
$\varphi^{[k]}(n)$ (`Nat.totient^[k] n`), proved unconditionally under standard Lean axioms:

1. **Euler product representation**: bridges `Nat.totient_eq_mul_prod_factors` to real-valued
   identities `(n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))` and its
   iterated analogue.
2. **Halving decay under iteration**: proves `Nat.totient_le_div_two_of_even`,
   `Nat.totient_iterate_lt_div_two_of_two_lt` ($\varphi^{[k+1]}(n) < n / 2$ for $n > 2$ and
   $k \ge 1$), and the exponential halving bound `Nat.totient_iterate_lt_div_two_pow_of_one_lt`
   ($\varphi^{[k+1]}(n) < n / 2^k$ whenever $\varphi^{[k+1]}(n) > 1$).
3. **Primorial Mertens sieve splitting**: links `primorial ⌊y⌋₊ ∣ Nat.totient^[k] n` via
   Mertens' third theorem (`EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log`) to
   $\varphi^{[k+1]}(n) < \varphi^{[k]}(n) / \log y$ for sufficiently large $y$, together with the
   corresponding counting decomposition on `Finset.Icc 1 ⌊x⌋₊`.

## Main results

- `Nat.cast_totient_eq_mul_prod`, `Nat.cast_totient_iterate_succ_eq_mul_prod`: real Euler
  product identities for $\varphi(n)$ and $\varphi^{[k+1]}(n)$.
- `Nat.totient_le_div_two_of_even`, `Nat.cast_totient_le_half_of_even`,
  `Nat.totient_iterate_pos`, `Nat.totient_iterate_le_self`, `Nat.totient_iterate_le_of_le`,
  `Nat.two_lt_totient_iterate_of_le_of_one_lt`, `Nat.even_totient_iterate_of_pos_of_one_lt`,
  `Nat.totient_iterate_lt_div_two_of_two_lt`, `Nat.totient_iterate_lt_div_two_pow_of_one_lt`,
  `Nat.le_div_of_le_totient_iterate_of_two_pow_gt`: monotonicity and halving inequalities for
  iterated totients.
- `Nat.totient_iterate_le_mul_prod_primesLE_of_primorial_dvd`,
  `Nat.exists_primorial_prod_one_sub_inv_lt`,
  `Nat.eventually_prod_primesLE_one_sub_inv_lt_inv_log`,
  `Nat.not_primorial_dvd_totient_iterate_of_lt`,
  `Nat.card_filter_totient_iterate_le_add_not_primorial`: primorial Euler-product decay and
  counting decompositions.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers* (6th ed., revised by
  D. R. Heath-Brown and J. H. Silverman, Oxford University Press, 2008), §5.5 and Theorem 429.
* F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie* (1874), J. Reine Angew. Math. 78,
  46–62.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (1995), Cambridge
  Studies in Advanced Mathematics 46, Cambridge University Press, Chapter I.1,
  ISBN 0-521-41261-7.
* Pei Gao, Qiyu Yang, *An improved upper bound for the distribution of iterated Euler totient
  functions*, arXiv:2506.23882 (2025) (source licensed under CC BY 4.0).

## Tags

Euler totient, iterated totient, Mertens' theorem, primorial, sieve splitting
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

section EulerProductAndHalving

/-- Real Euler product identity $\varphi(n) = n \prod_{p \mid n} (1 - 1 / p)$ for all
$n \in \mathbb{N}$. -/
theorem cast_totient_eq_mul_prod (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq := congr_arg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa [one_div] using hq

/-- Iterated Euler product identity $\varphi^{[k+1]}(n) = \varphi^{[k]}(n)
\prod_{p \mid \varphi^{[k]}(n)} (1 - 1 / p)$. -/
theorem cast_totient_iterate_succ_eq_mul_prod (k n : ℕ) :
    (Nat.totient^[k + 1] n : ℝ) =
      (Nat.totient^[k] n : ℝ) *
        ∏ p ∈ (Nat.totient^[k] n).primeFactors, (1 - 1 / (p : ℝ)) := by
  rw [Function.iterate_succ_apply', cast_totient_eq_mul_prod]

/-- For every even natural number $n$, $\varphi(n) \le n / 2$. -/
theorem totient_le_div_two_of_even {n : ℕ} (hn : Even n) : n.totient ≤ n / 2 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
  rw [Nat.mul_div_right m Nat.zero_lt_two, Nat.totient_eq_card_coprime]
  have hsub : (Finset.range (2 * m)).filter (Nat.Coprime (2 * m)) ⊆
      (Finset.range (2 * m)).filter (fun k ↦ k % 2 = 1) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_lt, hk_cop⟩
    refine Finset.mem_filter.mpr ⟨hk_lt, ?_⟩
    by_contra hmod
    have hk2 : 2 ∣ k := by omega
    have h2dvd : 2 ∣ Nat.gcd (2 * m) k := Nat.dvd_gcd (dvd_mul_right 2 m) hk2
    rw [hk_cop] at h2dvd
    omega
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_le_card_of_injOn (t := Finset.range m) (fun k ↦ k / 2)
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hdiv ↦ ?_)).trans_eq (Finset.card_range m)
  · rcases Finset.mem_filter.mp hk with ⟨hk_lt, _⟩
    dsimp only
    rw [Finset.mem_range] at hk_lt
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · rcases Finset.mem_filter.mp hk₁ with ⟨_, h1⟩
    rcases Finset.mem_filter.mp hk₂ with ⟨_, h2⟩
    dsimp only at hdiv
    omega

/-- Real halving inequality $\varphi(n) \le n / 2$ for every even natural number $n$. -/
theorem cast_totient_le_half_of_even {n : ℕ} (hn : Even n) :
    (n.totient : ℝ) ≤ (n : ℝ) / 2 := by
  exact (Nat.cast_le.mpr (totient_le_div_two_of_even hn)).trans (by exact_mod_cast Nat.cast_div_le)

/-- Positivity of iterated Euler totients for positive integers:
$0 < \varphi^{[k]}(n)$ when $0 < n$. -/
@[simp]
theorem totient_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Nat.totient^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => simpa only [Function.iterate_succ_apply'] using Nat.totient_pos.mpr ih

/-- Iterated Euler totients are bounded by the argument: $\varphi^{[k]}(n) \le n$. -/
theorem totient_iterate_le_self (k n : ℕ) : Nat.totient^[k] n ≤ n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using (Nat.totient_le _).trans ih

/-- Monotonicity of $\varphi^{[k]}(n)$ in the iteration depth $k$: if $j \le k$ then
$\varphi^{[k]}(n) \le \varphi^{[j]}(n)$. -/
theorem totient_iterate_le_of_le {j k : ℕ} (hjk : j ≤ k) (n : ℕ) :
    Nat.totient^[k] n ≤ Nat.totient^[j] n := by
  rw [← Nat.sub_add_cancel hjk, Function.iterate_add_apply]
  exact totient_iterate_le_self (k - j) (Nat.totient^[j] n)

/-- If $\varphi^{[k+1]}(n) > 1$, then $2 < \varphi^{[j]}(n)$ for every intermediate iterate
$j \le k$. -/
theorem two_lt_totient_iterate_of_le_of_one_lt {j k n : ℕ} (hj : j ≤ k)
    (hn : 1 < Nat.totient^[k + 1] n) : 2 < Nat.totient^[j] n := by
  have hk2 : 2 < Nat.totient^[k] n := by
    by_contra! hle
    have hlt : Nat.totient^[k + 1] n ≤ 1 := by
      rw [Function.iterate_succ_apply']
      rcases (by omega : Nat.totient^[k] n = 0 ∨ Nat.totient^[k] n = 1 ∨
          Nat.totient^[k] n = 2) with h | h | h <;> simp [h]
    omega
  exact lt_of_lt_of_le hk2 (totient_iterate_le_of_le hj n)

/-- Every iterate $\varphi^{[j]}(n)$ with $1 \le j \le k$ is even whenever
$\varphi^{[k+1]}(n) > 1$. -/
theorem even_totient_iterate_of_pos_of_one_lt {j k n : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ k)
    (hn : 1 < Nat.totient^[k + 1] n) : Even (Nat.totient^[j] n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Function.iterate_succ_apply']
  have hm_lt : 2 < Nat.totient^[m] n := two_lt_totient_iterate_of_le_of_one_lt (by omega) hn
  rw [← Nat.not_odd_iff_even, Nat.odd_totient_iff]
  omega

/-- For $n > 2$ and $k \ge 1$, $\varphi^{[k+1]}(n) < n / 2$. -/
theorem totient_iterate_lt_div_two_of_two_lt {n k : ℕ} (hn : 2 < n) (hk : 1 ≤ k) :
    (Nat.totient^[k + 1] n : ℝ) < (n : ℝ) / 2 := by
  have hmono : (Nat.totient^[k + 1] n : ℝ) ≤ (Nat.totient^[2] n : ℝ) := by
    exact_mod_cast totient_iterate_le_of_le (Nat.succ_le_succ hk) n
  have heven : Even n.totient := by
    rw [← Nat.not_odd_iff_even, Nat.odd_totient_iff]
    omega
  have hstep2 : (Nat.totient^[2] n : ℝ) ≤ (n.totient : ℝ) / 2 := by
    simpa [Function.iterate_succ_apply'] using cast_totient_le_half_of_even heven
  have hlt1 : (n.totient : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.totient_lt n (by omega)
  linarith

/-- Exponential halving bound: whenever $\varphi^{[k+1]}(n) > 1$,
$\varphi^{[k+1]}(n) < n / 2^k$. -/
theorem totient_iterate_lt_div_two_pow_of_one_lt {n k : ℕ}
    (hn : 1 < Nat.totient^[k + 1] n) :
    (Nat.totient^[k + 1] n : ℝ) < (n : ℝ) / 2 ^ k := by
  have hbound : ∀ j : ℕ, j ≤ k →
      (Nat.totient^[j + 1] n : ℝ) ≤ (n.totient : ℝ) / 2 ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ m ih =>
      have heven : Even (Nat.totient^[m + 1] n) :=
        even_totient_iterate_of_pos_of_one_lt (by omega) hj hn
      have hstep : (Nat.totient^[m + 2] n : ℝ) ≤ (Nat.totient^[m + 1] n : ℝ) / 2 := by
        simpa [Function.iterate_succ_apply'] using cast_totient_le_half_of_even heven
      calc (Nat.totient^[m + 2] n : ℝ)
          ≤ ((n.totient : ℝ) / 2 ^ m) / 2 := by linarith [ih (by omega)]
        _ = (n.totient : ℝ) / 2 ^ (m + 1) := by rw [pow_succ]; ring
  have h2lt : 2 < n := by
    simpa using two_lt_totient_iterate_of_le_of_one_lt (j := 0) (Nat.zero_le k) hn
  have hlt1 : (n.totient : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.totient_lt n (by omega)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact (hbound k le_rfl).trans_lt (div_lt_div_of_pos_right hlt1 hpow_pos)

/-- If $c > 0$, $2^{-k} < c$, and $\varphi^{[k+1]}(n) \ge c n$, then necessarily
$n \le 1 / c$. -/
theorem le_div_of_le_totient_iterate_of_two_pow_gt {n k : ℕ} {c : ℝ} (hc : 0 < c)
    (h2 : (1 : ℝ) / 2 ^ k < c) (hle : c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ)) :
    (n : ℝ) ≤ 1 / c := by
  by_cases hn1 : 1 < Nat.totient^[k + 1] n
  · have hlt := totient_iterate_lt_div_two_pow_of_one_lt hn1
    have hn_pos : (0 : ℝ) < n := by
      have h2n := two_lt_totient_iterate_of_le_of_one_lt (j := 0) (Nat.zero_le k) hn1
      simp only [Function.iterate_zero_apply] at h2n
      exact_mod_cast (by omega : 0 < n)
    have hmul : (n : ℝ) / 2 ^ k < c * (n : ℝ) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_lt_mul_of_pos_right h2 hn_pos
    linarith
  · have hle1 : (Nat.totient^[k + 1] n : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : Nat.totient^[k + 1] n ≤ 1)
    exact (le_div_iff₀ hc).mpr (by linarith)

end EulerProductAndHalving

section PrimorialMertensSplitting

private lemma primesLE_eq_filter_Icc_one_local (m : ℕ) :
    Nat.primesLE m = (Finset.Icc 1 m).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hpm, hp⟩ ↦ ⟨⟨hp.one_le, hpm⟩, hp⟩, fun ⟨⟨_, hpm⟩, hp⟩ ↦ ⟨hpm, hp⟩⟩

/-- When $P(\lfloor y \rfloor_+) \mid \varphi^{[k]}(n)$ with $\varphi^{[k]}(n) \ne 0$,
$\varphi^{[k+1]}(n) \le \varphi^{[k]}(n) \prod_{p \le y} (1 - 1 / p)$. -/
theorem totient_iterate_le_mul_prod_primesLE_of_primorial_dvd {n k : ℕ} {y : ℝ}
    (hdvd : primorial ⌊y⌋₊ ∣ Nat.totient^[k] n) (hne : Nat.totient^[k] n ≠ 0) :
    (Nat.totient^[k + 1] n : ℝ) ≤
      (Nat.totient^[k] n : ℝ) * ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) := by
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ (Nat.totient^[k] n).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primesLE hp,
        ((Nat.prime_of_mem_primesLE hp).dvd_primorial_iff.mpr
          (Nat.le_of_mem_primesLE hp)).trans hdvd,
        hne⟩
  have hsplit : ∏ p ∈ (Nat.totient^[k] n).primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))) *
        ∏ p ∈ (Nat.totient^[k] n).primeFactors \ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
  have htail_le :
      ∏ p ∈ (Nat.totient^[k] n).primeFactors \ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
        have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith)
      (fun p _ ↦ by
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith)
  have hmain_nonneg : 0 ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
  rw [cast_totient_iterate_succ_eq_mul_prod, hsplit]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hmain_nonneg htail_le)
    (Nat.cast_nonneg _)

/-- By Mertens' third theorem, for any $c > 0$ there exists $y_0 \ge 2$ such that
$\prod_{p \le y_0} (1 - 1 / p) < c$. -/
theorem exists_primorial_prod_one_sub_inv_lt {c : ℝ} (hc : 0 < c) :
    ∃ y₀ : ℝ, 2 ≤ y₀ ∧ ∏ p ∈ Nat.primesLE ⌊y₀⌋₊, (1 - 1 / (p : ℝ)) < c := by
  have hmul := EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log
  have hdiv : Tendsto (fun x : ℝ ↦
      ((∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log x) /
        Real.log x) atTop (𝓝 0) :=
    hmul.div_atTop Real.tendsto_log_atTop
  have hev : ∀ᶠ x : ℝ in atTop,
      2 ≤ x ∧ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) < c := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      eventually_ge_atTop (2 : ℝ), hdiv.eventually (gt_mem_nhds hc)] with x hlog h2 hlt
    refine ⟨h2, ?_⟩
    rw [primesLE_eq_filter_Icc_one_local]
    rwa [mul_div_cancel_right₀ _ hlog.ne'] at hlt
  exact hev.exists

/-- By Mertens' third theorem and $\gamma > 0$, $\prod_{p \le y} (1 - 1 / p) < 1 / \log y$ for all
sufficiently large $y$. -/
theorem eventually_prod_primesLE_one_sub_inv_lt_inv_log :
    ∀ᶠ y : ℝ in atTop, ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) < 1 / Real.log y := by
  have hexp_lt : Real.exp (-Real.eulerMascheroniConstant) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hev := EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log.eventually
    (gt_mem_nhds hexp_lt)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ)), hev]
    with y hlog hy
  rw [primesLE_eq_filter_Icc_one_local]
  exact (lt_div_iff₀ hlog).mpr hy

/-- If $n > 0$, $c > 0$, $\delta / \log y \le c$, $\prod_{p \le y} (1 - 1 / p) < 1 / \log y$, and
$c n \le \varphi^{[k+1]}(n)$, then either $\delta n \le \varphi^{[k]}(n)$ or
$P(\lfloor y \rfloor_+) \nmid \varphi^{[k]}(n)$. -/
theorem not_primorial_dvd_totient_iterate_of_lt {n k : ℕ} {c δ y : ℝ}
    (hn : 0 < n) (hy1 : 1 < y)
    (hmert : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) < 1 / Real.log y)
    (hδ : δ / Real.log y ≤ c)
    (hge : c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))
    (hlt : (Nat.totient^[k] n : ℝ) < δ * (n : ℝ)) :
    ¬ primorial ⌊y⌋₊ ∣ Nat.totient^[k] n := by
  intro hdvd
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hne : Nat.totient^[k] n ≠ 0 := (totient_iterate_pos hn k).ne'
  have hpos : (0 : ℝ) < Nat.totient^[k] n := by exact_mod_cast totient_iterate_pos hn k
  have h1 := totient_iterate_le_mul_prod_primesLE_of_primorial_dvd hdvd hne
  have h2 : (Nat.totient^[k] n : ℝ) * ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) <
      (Nat.totient^[k] n : ℝ) / Real.log y := by
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hmert hpos
  have h3 : (Nat.totient^[k] n : ℝ) / Real.log y < δ * (n : ℝ) / Real.log y :=
    div_lt_div_of_pos_right hlt hlog
  have h4 : δ * (n : ℝ) / Real.log y ≤ c * (n : ℝ) := by
    calc δ * (n : ℝ) / Real.log y = (δ / Real.log y) * (n : ℝ) := by ring
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)
  linarith

/-- Iterated-totient sieve splitting inequality on $[1, \lfloor x \rfloor_+]$:
$\#\{1 \le n \le x : \varphi^{[k+1]}(n) \ge c n\} \le
\#\{1 \le n \le x : \varphi^{[k]}(n) \ge \delta n\}
+ \#\{1 \le n \le x : P(\lfloor y \rfloor_+) \nmid \varphi^{[k]}(n)\}$ whenever $y > 1$,
$\prod_{p \le y}(1 - 1/p) < 1 / \log y$, and $\delta / \log y \le c$. -/
theorem card_filter_totient_iterate_le_add_not_primorial (k : ℕ) {c δ y x : ℝ}
    (hy1 : 1 < y) (hmert : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) < 1 / Real.log y)
    (hδ : δ / Real.log y ≤ c) :
    ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))).card ≤
      ((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ δ * (n : ℝ) ≤ (Nat.totient^[k] n : ℝ))).card +
        ((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ¬ primorial ⌊y⌋₊ ∣ Nat.totient^[k] n)).card := by
  refine (Finset.card_le_card (t :=
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ δ * (n : ℝ) ≤ (Nat.totient^[k] n : ℝ))) ∪
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ primorial ⌊y⌋₊ ∣ Nat.totient^[k] n)))
    fun n hn ↦ ?_).trans (Finset.card_union_le _ _)
  rcases Finset.mem_filter.mp hn with ⟨hn_icc, hge⟩
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_icc).1
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases hδ_ge : δ * (n : ℝ) ≤ (Nat.totient^[k] n : ℝ)
  · exact Or.inl ⟨hn_icc, hδ_ge⟩
  · exact Or.inr ⟨hn_icc,
      not_primorial_dvd_totient_iterate_of_lt hn_pos hy1 hmert hδ hge (lt_of_not_ge hδ_ge)⟩

end PrimorialMertensSplitting

end Nat

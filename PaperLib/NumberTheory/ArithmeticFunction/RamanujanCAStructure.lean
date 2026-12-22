/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Bertrand

/-!
# Structural Bounds for Large Colossally Abundant Numbers

This module collects the unconditional structural, prime-exponent, and elementary asymptotic
lemmas used in the conditional asymptotic expansion of Ramanujan's function $T(n)$ on colossally
abundant numbers (`PaperLib.NumberTheory.ArithmeticFunction.RamanujanAsymptotic`).

## Main Results

* `PaperLib.ArithmeticFunction.ca_inv_eps_sandwich`: parameter sandwich relating the colossally
  abundant witness $\varepsilon^{-1}$ to $q \log q$, where $q$ is the greatest prime factor of $n$.
* `PaperLib.ArithmeticFunction.ca_factorization_eq_one_of_gt_y2p`,
  `PaperLib.ArithmeticFunction.ca_factorization_ge_two_of_le_y2m`,
  `PaperLib.ArithmeticFunction.ca_factorization_le_two_of_gt_cube`: prime-exponent cutoff bounds
  around $\sqrt{2 q}$ and $q^{1/3}$.
* `PaperLib.ArithmeticFunction.ca_log_eq_sum_primesLE` and
  `PaperLib.ArithmeticFunction.ca_log_abundancyIndex_eq`: exact prime-factor decompositions of
  $\log n$ and $\log(\sigma(n)/n)$.

## References

- L. Alaoglu and P. Erdős (1944), *On highly composite and similar numbers*, Trans. Amer. Math.
  Soc. 56, 448–469, Theorem 10, DOI `10.1090/S0002-9947-1944-0011087-2`.
- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, §2–3, DOI `10.1007/s11139-022-00572-6`.
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.ArithmeticFunction

/-! ### 1. Elementary Logarithm, Exponential, and Critical-Parameter Bounds -/

private lemma log_one_add_le {u : ℝ} (hu : -1 < u) : Real.log (1 + u) ≤ u := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]

private lemma div_one_add_le_log_one_add {u : ℝ} (hu : -1 < u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have h1 : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hinv
  have heq : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1.ne']; ring
  linarith

/-- Quadratic remainder bound `|log (1 + t) - t| ≤ 2 t^2` for `|t| ≤ 1 / 2`. -/
theorem abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have ht1 : -1 / 2 ≤ t := by linarith [(abs_le.mp ht).1]
  have h1 : 1 / 2 ≤ 1 + t := by linarith
  have hpos : 0 < 1 + t := by linarith
  have hup : Real.log (1 + t) - t ≤ 2 * t ^ 2 := by
    have := log_one_add_le (by linarith : -1 < t)
    nlinarith [sq_nonneg t]
  have hlo : -(2 * t ^ 2) ≤ Real.log (1 + t) - t := by
    have hdiv := div_one_add_le_log_one_add (by linarith : -1 < t)
    have hsub : t / (1 + t) - t = -(t ^ 2 / (1 + t)) := by field_simp [hpos.ne']; ring
    have hbd : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg t]
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma abs_log_one_add_le_two_mul_abs {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have h := abs_log_one_add_sub_le ht
  have hsq : t ^ 2 ≤ |t| / 2 := by
    have := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
    rw [← sq_abs]
    linarith
  have htri : |Real.log (1 + t)| ≤ |Real.log (1 + t) - t| + |t| := by
    have := abs_add_le (Real.log (1 + t) - t) t
    simpa using this
  linarith

/-- Two-sided bound `u ≤ -log (1 - u) ≤ u + 2 u^2` for `u ≤ 1 / 2`. -/
theorem neg_log_one_sub_bounds {u : ℝ} (hu1 : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) - u ∧ -Real.log (1 - u) - u ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  have hlo : 0 ≤ -Real.log (1 - u) - u := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hup : -Real.log (1 - u) - u ≤ 2 * u ^ 2 := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hsub : (1 - u)⁻¹ - 1 - u = u ^ 2 / (1 - u) := by field_simp [hpos.ne']; ring
    have hbd : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg u]
    linarith
  exact ⟨hlo, hup⟩

/-- Linear upper bound `-log (1 - u) ≤ 2 u` for `0 ≤ u ≤ 1 / 2`. -/
theorem neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have h := (neg_log_one_sub_bounds hu1).2
  nlinarith

/-- Quadratic remainder bound `|(1 - exp (-u)) - u| ≤ 2 u^2` for `|u| ≤ 1 / 2`. -/
theorem abs_one_sub_exp_neg_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 - Real.exp (-u)) - u| ≤ 2 * u ^ 2 := by
  have h1 : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hpos : 0 < 1 + u := by linarith
  have hup : (1 - Real.exp (-u)) - u ≤ 2 * u ^ 2 := by
    have := Real.add_one_le_exp (-u)
    nlinarith [sq_nonneg u]
  have hlo : -(2 * u ^ 2) ≤ (1 - Real.exp (-u)) - u := by
    have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos hexp
    have hsub : (1 + u)⁻¹ - (1 - u) = u ^ 2 / (1 + u) := by field_simp [hpos.ne']; ring
    have hbd : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg u]
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Elementary bound `(log x)^k ≤ (k / α)^k * x^α` for `k ≥ 1`, `α > 0`, and `x ≥ 1`. -/
theorem log_pow_le_rpow (k : ℕ) (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ k ≤ ((k : ℝ) / α) ^ k * x ^ α := by
  have hx0 : 0 < x := by linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hβ : 0 < α / (k : ℝ) := div_pos hα hk0
  have h1 := Real.log_le_rpow_div hx0.le hβ
  have h2 : Real.log x ≤ ((k : ℝ) / α) * x ^ (α / (k : ℝ)) := by
    have heq : x ^ (α / (k : ℝ)) / (α / (k : ℝ)) = ((k : ℝ) / α) * x ^ (α / (k : ℝ)) := by
      field_simp [hα.ne', hk0.ne']
    linarith
  have hpow := pow_le_pow_left₀ (Real.log_nonneg hx) h2 k
  rw [mul_pow, ← Real.rpow_natCast (x ^ (α / (k : ℝ))), ← Real.rpow_mul hx0.le] at hpow
  have hmul : α / (k : ℝ) * (k : ℝ) = α := div_mul_cancel₀ α hk0.ne'
  rw [hmul] at hpow
  exact hpow

private lemma caCriticalParam_antitone_right {p a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.caCriticalParam p b ≤ Nat.caCriticalParam p a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (Nat.caCriticalParam_strictAnti_right hp ha hlt).le

private lemma caCriticalParam_le_inv_pow_mul_log {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    Nat.caCriticalParam p a ≤ 1 / ((p : ℝ) ^ a * Real.log (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpa_gt1 : (1 : ℝ) < (p : ℝ) ^ a := one_lt_pow₀ (by linarith) (by omega)
  have hden_pos : 0 < (p : ℝ) ^ (a + 1) - (p : ℝ) := by
    rw [pow_succ]; nlinarith
  have hratio : ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) =
      1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1)) := by
    have h1 : (p : ℝ) ^ a - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) ^ (a + 1) - (p : ℝ) = (p : ℝ) * ((p : ℝ) ^ a - 1) := by
      rw [pow_succ]; ring
    rw [h2]; field_simp [hp0.ne', h1]; ring
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hpa1_sub : 0 < (p : ℝ) ^ a - 1 := by linarith
  have hu_pos : 0 < ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1)) := by positivity
  have hu_le : ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1)) ≤ 1 / (p : ℝ) ^ a := by
    have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ (a - 1) := one_le_pow₀ (by linarith)
    have hsub : ((p : ℝ) - 1) * (p : ℝ) ^ (a - 1) ≤ (p : ℝ) ^ a - 1 := by
      have hpa : (p : ℝ) ^ a = (p : ℝ) * (p : ℝ) ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpa : (p : ℝ) ^ a = (p : ℝ) * (p : ℝ) ^ (a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel ha]
    nlinarith
  rw [Nat.caCriticalParam_def, hratio]
  have hlog_le : Real.log (1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1))) ≤
      1 / (p : ℝ) ^ a := (log_one_add_le (by linarith)).trans hu_le
  calc Real.log (1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1))) / Real.log (p : ℝ)
      ≤ (1 / (p : ℝ) ^ a) / Real.log (p : ℝ) := div_le_div_of_nonneg_right hlog_le hlogp.le
    _ = 1 / ((p : ℝ) ^ a * Real.log (p : ℝ)) := by rw [div_div]

/-- Lower bound `(2 p^a log p)⁻¹ ≤ caCriticalParam p a` for prime `p` and `a ≥ 1`. -/
theorem inv_two_mul_pow_mul_log_le_caCriticalParam {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    1 / (2 * (p : ℝ) ^ a * Real.log (p : ℝ)) ≤ Nat.caCriticalParam p a := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpa_gt1 : (1 : ℝ) < (p : ℝ) ^ a := one_lt_pow₀ (by linarith) (by omega)
  have hpa1_pos : 0 < (p : ℝ) ^ (a + 1) - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have hratio : ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) =
      1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1)) := by
    have h1 : (p : ℝ) ^ a - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) ^ (a + 1) - (p : ℝ) = (p : ℝ) * ((p : ℝ) ^ a - 1) := by
      rw [pow_succ]; ring
    rw [h2]; field_simp [hp0.ne', h1]; ring
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hpa1_sub : 0 < (p : ℝ) ^ a - 1 := by linarith
  set u : ℝ := ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1))
  have hu_pos : 0 < u := by positivity
  have hdiv_eq : u / (1 + u) = ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - 1) := by
    have h1u : 1 + u ≠ 0 := by linarith
    rw [div_eq_div_iff h1u hpa1_pos.ne']
    dsimp only [u]
    field_simp [hp0.ne', hpa1_sub.ne']
    rw [pow_succ]; ring
  have hge : 1 / (2 * (p : ℝ) ^ a) ≤ u / (1 + u) := by
    rw [hdiv_eq, div_le_div_iff₀ (by positivity) hpa1_pos]
    rw [pow_succ]
    nlinarith [pow_pos hp0 a]
  rw [Nat.caCriticalParam_def, hratio]
  have hlog_ge : 1 / (2 * (p : ℝ) ^ a) ≤ Real.log (1 + u) :=
    hge.trans (div_one_add_le_log_one_add (by linarith))
  calc 1 / (2 * (p : ℝ) ^ a * Real.log (p : ℝ))
      = (1 / (2 * (p : ℝ) ^ a)) / Real.log (p : ℝ) := by rw [div_div]
    _ ≤ Real.log (1 + u) / Real.log (p : ℝ) := div_le_div_of_nonneg_right hlog_ge hlogp.le

private lemma inv_succ_mul_log_le_caCriticalParam_one {p : ℕ} (hp : p.Prime) :
    1 / (((p : ℝ) + 1) * Real.log (p : ℝ)) ≤ Nat.caCriticalParam p 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  rw [Nat.caCriticalParam_one hp]
  have hge := div_one_add_le_log_one_add (u := 1 / (p : ℝ))
    (by linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity])
  have heq : (1 / (p : ℝ)) / (1 + 1 / (p : ℝ)) = 1 / ((p : ℝ) + 1) := by
    field_simp [hp0.ne', (by linarith : (p : ℝ) + 1 ≠ 0)]
  rw [heq] at hge
  calc 1 / (((p : ℝ) + 1) * Real.log (p : ℝ))
      = (1 / ((p : ℝ) + 1)) / Real.log (p : ℝ) := by rw [div_div]
    _ ≤ Real.log (1 + 1 / (p : ℝ)) / Real.log (p : ℝ) := div_le_div_of_nonneg_right hge hlogp.le

private lemma inv_succ_sq_mul_log_le_caCriticalParam_two {p : ℕ} (hp : p.Prime) :
    1 / (((p : ℝ) + 1) ^ 2 * Real.log (p : ℝ)) ≤ Nat.caCriticalParam p 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hratio : ((p : ℝ) ^ (2 + 1) - 1) / ((p : ℝ) ^ (2 + 1) - (p : ℝ)) =
      1 + 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    have hden1 : (p : ℝ) ^ (2 + 1) - (p : ℝ) ≠ 0 := by
      have : (p : ℝ) ^ (2 + 1) - (p : ℝ) = (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by ring
      nlinarith
    have hden2 : (p : ℝ) * ((p : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden1, hden2]; ring
  set u : ℝ := 1 / ((p : ℝ) * ((p : ℝ) + 1))
  have hdiv_eq : u / (1 + u) = 1 / ((p : ℝ) ^ 2 + (p : ℝ) + 1) := by
    have h1 : (p : ℝ) * ((p : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (p : ℝ) ^ 2 + (p : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [u]; field_simp [h1, h2]
  have hge : 1 / ((p : ℝ) + 1) ^ 2 ≤ u / (1 + u) := by
    rw [hdiv_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [Nat.caCriticalParam_def, hratio]
  have hlog_ge : 1 / ((p : ℝ) + 1) ^ 2 ≤ Real.log (1 + u) :=
    hge.trans (div_one_add_le_log_one_add (by linarith [show 0 < u by positivity]))
  calc 1 / (((p : ℝ) + 1) ^ 2 * Real.log (p : ℝ))
      = (1 / ((p : ℝ) + 1) ^ 2) / Real.log (p : ℝ) := by rw [div_div]
    _ ≤ Real.log (1 + u) / Real.log (p : ℝ) := div_le_div_of_nonneg_right hlog_ge hlogp.le

/-! ### 2. Structure of Large Colossally Abundant Numbers and RH Prime Gap -/

/-- The prime factors of a colossally abundant number `n ≥ 2` are exactly the primes
`≤ n.greatestPrimeFactor`. -/
theorem primeFactors_eq_primesLE_of_isColossallyAbundant {n : ℕ}
    (hn : n.IsColossallyAbundant) (hn2 : 2 ≤ n) :
    n.primeFactors = Nat.primesLE n.greatestPrimeFactor := by
  ext p
  simp only [Nat.mem_primesLE]
  constructor
  · intro hp
    exact ⟨Nat.le_greatestPrimeFactor_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hp⟩
  · rintro ⟨hle, hp⟩
    exact Nat.mem_primeFactors_of_prime_le_greatestPrimeFactor hn hn2 hp hle

/-- Every sufficiently large colossally abundant number has greatest prime factor `≥ Q`. -/
theorem exists_ca_greatestPrimeFactor_ge (Q : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n.IsColossallyAbundant → Q ≤ n.greatestPrimeFactor := by
  let q'Max : ℕ := Nat.nextPrime Q
  let B : ℕ := 2 * (q'Max + 1) * q'Max
  refine ⟨B ^ Q + 2, fun n hn hca ↦ ?_⟩
  by_contra! hlt
  obtain ⟨ε, hεpos, hεn⟩ := hca
  have hn2 : 2 ≤ n := by omega
  let q := n.greatestPrimeFactor
  let q' := Nat.nextPrime q
  have hq'_prime : q'.Prime := Nat.nextPrime_prime q
  have hq'_gt : q < q' := Nat.lt_nextPrime q
  have hq'_not : q' ∉ n.primeFactors := fun hmem ↦
    (Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem).not_gt hq'_gt
  have hq'_fac : n.factorization q' = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hq'_not)
  have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεn.pos).mp hεn
  have hε_lb : 1 / (((q' : ℝ) + 1) * Real.log (q' : ℝ)) ≤ ε := by
    have h1 := (hloc q' hq'_prime).2
    rw [hq'_fac, zero_add] at h1
    exact (inv_succ_mul_log_le_caCriticalParam_one hq'_prime).trans h1
  have hq'_le : q' ≤ q'Max := Nat.nextPrime_mono hlt.le
  have hpow_le : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B := fun p hp ↦ by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have ha1 : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    have hε_ub : ε ≤ 1 / ((p : ℝ) ^ n.factorization p * Real.log (p : ℝ)) :=
      ((hloc p hp_pr).1 ha1).trans (caCriticalParam_le_inv_pow_mul_log hp_pr ha1)
    have hlogp : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) := by
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have := Real.log_le_log (by norm_num) h2
      linarith [Real.log_two_gt_d9]
    have hlogq' : Real.log (q' : ℝ) ≤ (q' : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq'_prime.pos : (0 : ℝ) < q')
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_prime.pos
    have hlogq'_pos : 0 < Real.log (q' : ℝ) := Real.log_pos (by exact_mod_cast hq'_prime.one_lt)
    have hcomb := hε_lb.trans hε_ub
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcomb
    have hreal : ((p : ℝ) ^ n.factorization p) ≤ (B : ℝ) := by
      have hq'r : (q' : ℝ) ≤ (q'Max : ℝ) := by exact_mod_cast hq'_le
      have hBr : (B : ℝ) = 2 * ((q'Max : ℝ) + 1) * (q'Max : ℝ) := by
        dsimp only [B]; push_cast; ring
      rw [hBr]
      nlinarith
    exact_mod_cast hreal
  have hsub : n.primeFactors ⊆ Finset.range Q := fun p hp ↦ by
    rw [Finset.mem_range]
    exact (Nat.le_greatestPrimeFactor_of_mem_primeFactors hp).trans_lt hlt
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hεn.ne_zero
  have hn_le : n ≤ B ^ Q := by
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod_eq.symm
      _ ≤ ∏ _p ∈ n.primeFactors, B :=
          Finset.prod_le_prod (fun p hp ↦ hpow_le p hp)
      _ = B ^ n.primeFactors.card := by simp
      _ ≤ B ^ Q := by
        have hB1 : 1 ≤ B := by
          have : 2 ≤ q'Max := (Nat.nextPrime_prime Q).two_le
          dsimp only [B]; nlinarith
        exact Nat.pow_le_pow_right hB1 ((Finset.card_le_card hsub).trans (by simp))
  omega

private lemma theta_nextPrime_sub_one_eq (q : ℕ) :
    Chebyshev.theta ((Nat.nextPrime q - 1 : ℕ) : ℝ) = Chebyshev.theta (q : ℝ) := by
  have hq_lt : q < Nat.nextPrime q := Nat.lt_nextPrime q
  have hle : q ≤ Nat.nextPrime q - 1 := by omega
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    Nat.floor_natCast, Nat.floor_natCast]
  refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hle))
    fun p hp hnot ↦ ?_).symm
  exfalso
  have hp_mem := Finset.mem_filter.mp hp
  have hp_pr : p.Prime := hp_mem.2
  have hp_le : p ≤ Nat.nextPrime q - 1 := (Finset.mem_Icc.mp hp_mem.1).2
  have hp_gt : q < p := by
    by_contra! h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h⟩, hp_pr⟩)
  have := Nat.nextPrime_le_of_prime_gt hp_pr hp_gt
  omega

private lemma nextPrime_sub_le_of_rh {Cθ : ℝ} (hCθpos : 0 < Cθ)
    (hCθ : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * Real.sqrt x * (Real.log x) ^ 2)
    {q : ℕ} (hq : q.Prime) (hq4 : 4 ≤ q) :
    (Nat.nextPrime q : ℝ) - (q : ℝ) ≤
      (16 * Cθ + 1) * Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
  obtain ⟨p, hp_pr, hqp, hp2q⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have hq'_le : Nat.nextPrime q ≤ 2 * q := (Nat.nextPrime_le_of_prime_gt hp_pr hqp).trans hp2q
  have hq_lt : q < Nat.nextPrime q := Nat.lt_nextPrime q
  let m : ℕ := Nat.nextPrime q - 1
  have hm_ge : q ≤ m := by omega
  have hm_le : m ≤ 2 * q := by omega
  have hqr : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
  have hmr_ge2 : (2 : ℝ) ≤ (m : ℝ) := by
    have : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hmr_le : (m : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hm_le
  have hθ_eq : Chebyshev.theta (m : ℝ) = Chebyshev.theta (q : ℝ) :=
    theta_nextPrime_sub_one_eq q
  have hsub : (m : ℝ) - (q : ℝ) =
      ((m : ℝ) - Chebyshev.theta (m : ℝ)) + (Chebyshev.theta (q : ℝ) - (q : ℝ)) := by
    rw [hθ_eq]; ring
  have h1 := hCθ (m : ℝ) hmr_ge2
  have h2 := hCθ (q : ℝ) (by linarith)
  have hlog2q : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log (q : ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ (q : ℝ))
    linarith
  have hlogm : Real.log (m : ℝ) ≤ 2 * Real.log (q : ℝ) :=
    (Real.log_le_log (by linarith) hmr_le).trans hlog2q
  have hsqm : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (q : ℝ)) := Real.sqrt_le_sqrt hmr_le
      _ = Real.sqrt 2 * Real.sqrt (q : ℝ) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt (q : ℝ) := mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    have h4 : (2 : ℝ) * (1 / 2) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact (by linarith : (1 : ℝ) ≤ Real.log 4).trans (Real.log_le_log (by norm_num) hqr)
  have hsqq_ge2 : (2 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hm_bd : |(m : ℝ) - Chebyshev.theta (m : ℝ)| ≤
      8 * Cθ * Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
    rw [abs_sub_comm]
    calc |Chebyshev.theta (m : ℝ) - (m : ℝ)|
        ≤ Cθ * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := h1
      _ ≤ Cθ * (2 * Real.sqrt (q : ℝ)) * (2 * Real.log (q : ℝ)) ^ 2 := by
          gcongr
      _ = 8 * Cθ * Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by ring
  have hq_bd : |Chebyshev.theta (q : ℝ) - (q : ℝ)| ≤
      8 * Cθ * Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
    calc |Chebyshev.theta (q : ℝ) - (q : ℝ)|
        ≤ Cθ * Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := h2
      _ ≤ 8 * Cθ * Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
          nlinarith [mul_nonneg hCθpos.le (Real.sqrt_nonneg (q : ℝ)),
            sq_nonneg (Real.log (q : ℝ))]
  have hq'_cast : (Nat.nextPrime q : ℝ) = (m : ℝ) + 1 := by
    dsimp only [m]
    have h1 : 1 ≤ Nat.nextPrime q := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  have h1_le : (1 : ℝ) ≤ Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
    have : (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hm_sub_le : (m : ℝ) - (q : ℝ) ≤
      16 * Cθ * Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
    have := le_abs_self ((m : ℝ) - Chebyshev.theta (m : ℝ))
    have := le_abs_self (Chebyshev.theta (q : ℝ) - (q : ℝ))
    linarith
  linarith

/-! ### 3. Parameter Sandwich and Exponent Cutoffs for Large CA Numbers -/

/-- Parameter sandwich `q log q ≤ ε⁻¹ ≤ q log q + C_gap √q (log q)^3` for a colossally
abundant witness `(n, ε)` under an `O(√x (log x)^2)` Chebyshev bound. -/
theorem ca_inv_eps_sandwich {Cθ : ℝ} (hCθpos : 0 < Cθ)
    (hCθ : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * Real.sqrt x * (Real.log x) ^ 2)
    {ε : ℝ} {n : ℕ} (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hn2 : 2 ≤ n)
    (hq4 : 4 ≤ n.greatestPrimeFactor)
    (hsmall : (16 * Cθ + 2) * (Real.log (n.greatestPrimeFactor : ℝ)) ^ 2 /
        Real.sqrt (n.greatestPrimeFactor : ℝ) ≤ 1) :
    let q : ℝ := (n.greatestPrimeFactor : ℝ)
    q * Real.log q ≤ ε⁻¹ ∧
      ε⁻¹ ≤ q * Real.log q * (1 + 3 * (16 * Cθ + 2) * (Real.log q) ^ 2 / Real.sqrt q) := by
  intro q
  set qN := n.greatestPrimeFactor
  have hq_pr : qN.Prime := Nat.greatestPrimeFactor_prime hn2
  have hqr : (4 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq4
  have hq0 : 0 < q := by linarith
  have hlogq : 1 ≤ Real.log q := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact h4.trans (Real.log_le_log (by norm_num) hqr)
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεn.pos).mp hεn
  have hq_mem : qN ∈ n.primeFactors := Nat.greatestPrimeFactor_mem_primeFactors hn2
  have ha_q : 1 ≤ n.factorization qN :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq_mem))
  have hε_ub : ε ≤ 1 / (q * Real.log q) := by
    have h1 := (hloc qN hq_pr).1 ha_q
    have h2 := caCriticalParam_antitone_right hq_pr le_rfl ha_q
    have h3 := caCriticalParam_le_inv_pow_mul_log hq_pr le_rfl
    simpa [q, pow_one] using h1.trans (h2.trans h3)
  have hlb : q * Real.log q ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hεpos]
    simpa [one_div] using hε_ub
  let q' := Nat.nextPrime qN
  have hq'_pr : q'.Prime := Nat.nextPrime_prime qN
  have hq'_not : q' ∉ n.primeFactors := fun hmem ↦
    (Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem).not_gt (Nat.lt_nextPrime qN)
  have hq'_fac : n.factorization q' = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hq'_not)
  have hε_lb : 1 / (((q' : ℝ) + 1) * Real.log (q' : ℝ)) ≤ ε := by
    have h1 := (hloc q' hq'_pr).2
    rw [hq'_fac, zero_add] at h1
    exact (inv_succ_mul_log_le_caCriticalParam_one hq'_pr).trans h1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pr.pos
  have hlogq'_pos : 0 < Real.log (q' : ℝ) := Real.log_pos (by exact_mod_cast hq'_pr.one_lt)
  have hinv_le : ε⁻¹ ≤ ((q' : ℝ) + 1) * Real.log (q' : ℝ) := by
    rw [inv_le_comm₀ hεpos (by positivity)]
    simpa [one_div] using hε_lb
  have hgap := nextPrime_sub_le_of_rh hCθpos hCθ hq_pr hq4
  set δ : ℝ := (16 * Cθ + 2) * (Real.log q) ^ 2 / Real.sqrt q
  have hδ_nn : 0 ≤ δ := by positivity
  have hq'_add : (q' : ℝ) + 1 ≤ q * (1 + δ) := by
    have hsq_eq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
    have h1_le : (1 : ℝ) ≤ Real.sqrt q * (Real.log q) ^ 2 := by
      have : (2 : ℝ) ≤ Real.sqrt q := by
        rw [Real.le_sqrt (by norm_num) hq0.le]; linarith
      nlinarith
    have hqδ : q * δ = (16 * Cθ + 2) * Real.sqrt q * (Real.log q) ^ 2 := by
      dsimp only [δ]
      have : q * ((16 * Cθ + 2) * (Real.log q) ^ 2 / Real.sqrt q) =
          (Real.sqrt q * Real.sqrt q) * ((16 * Cθ + 2) * (Real.log q) ^ 2 / Real.sqrt q) := by
        rw [hsq_eq]
      rw [this]; field_simp [hsqq.ne']
    linarith
  have hlogq'_le : Real.log (q' : ℝ) ≤ Real.log q * (1 + δ) := by
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pr.pos
    have hdiv : (q' : ℝ) / q ≤ 1 + δ := by
      rw [div_le_iff₀ hq0]; linarith
    have hlog_div : Real.log ((q' : ℝ) / q) ≤ δ := by
      have h1 := Real.log_le_log (div_pos hq'_pos hq0) hdiv
      exact h1.trans (log_one_add_le (by linarith))
    rw [Real.log_div hq'_pos.ne' hq0.ne'] at hlog_div
    have hδ_le : δ ≤ Real.log q * δ := by nlinarith
    linarith
  have hub : ε⁻¹ ≤ q * Real.log q * (1 + 3 * δ) := by
    calc ε⁻¹ ≤ ((q' : ℝ) + 1) * Real.log (q' : ℝ) := hinv_le
      _ ≤ (q * (1 + δ)) * (Real.log q * (1 + δ)) :=
          mul_le_mul hq'_add hlogq'_le (Real.log_nonneg (by exact_mod_cast hq'_pr.one_lt.le))
            (by positivity)
      _ = q * Real.log q * (1 + 2 * δ + δ ^ 2) := by ring
      _ ≤ q * Real.log q * (1 + 3 * δ) := by
          have hδ1 : δ ≤ 1 := hsmall
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hring : 3 * δ = 3 * (16 * Cθ + 2) * (Real.log q) ^ 2 / Real.sqrt q := by
    dsimp only [δ]; ring
  rw [hring] at hub
  exact ⟨hlb, hub⟩

/-- Primes above the quadratic cutoff `y₂⁺` divide a colossally abundant number to
multiplicity exactly `1`. -/
theorem ca_factorization_eq_one_of_gt_y2p {ε : ℝ} {n p : ℕ}
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hn2 : 2 ≤ n)
    (hp : p.Prime) (hp_le : p ≤ n.greatestPrimeFactor)
    (hq_ge : (100 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hinv_ub : ε⁻¹ ≤ (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) *
        (1 + 1 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hp_gt : Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
        (1 + 4 / Real.log (n.greatestPrimeFactor : ℝ)) < (p : ℝ)) :
    n.factorization p = 1 := by
  set q : ℝ := (n.greatestPrimeFactor : ℝ)
  have hlogq : 2 ≤ Real.log q := by
    have h4 : (4 : ℝ) * (1 / 2) ≤ Real.log 16 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_gt_d9]
    exact (by linarith : (2 : ℝ) ≤ Real.log 16).trans (Real.log_le_log (by norm_num) (by linarith))
  have ha_ge1 : 1 ≤ n.factorization p := by
    have hca : n.IsColossallyAbundant := ⟨ε, hεpos, hεn⟩
    have hmem := Nat.mem_primeFactors_of_prime_le_greatestPrimeFactor hca hn2 hp hp_le
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem))
  suffices hle1 : n.factorization p ≤ 1 by omega
  by_contra! hge2
  have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεn.pos).mp hεn
  have hε_ub : ε ≤ 1 / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
    have h1 := (hloc p hp).1 (by omega)
    have h2 := caCriticalParam_antitone_right hp (a := 2) (by norm_num) hge2
    have h3 := caCriticalParam_le_inv_pow_mul_log hp (a := 2) (by norm_num)
    exact h1.trans (h2.trans h3)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp2_logp : (p : ℝ) ^ 2 * Real.log (p : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hεpos]
    simpa [one_div] using hε_ub
  have hsq_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by linarith)
  have hlogp_ge : Real.log q / 2 ≤ Real.log (p : ℝ) := by
    have h1 : Real.sqrt (2 * q) < (p : ℝ) := by
      have : (1 : ℝ) < 1 + 4 / Real.log q := by
        have : 0 < 4 / Real.log q := by positivity
        linarith
      nlinarith
    have h2 := Real.log_le_log hsq_pos h1.le
    rw [Real.log_sqrt (by linarith), Real.log_mul (by norm_num) (by linarith)] at h2
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hp2_gt : 2 * q * (1 + 8 / Real.log q) < (p : ℝ) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hp_gt (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    have hexp : (1 + 4 / Real.log q) ^ 2 = 1 + 8 / Real.log q + 16 / (Real.log q) ^ 2 := by ring
    have hpos16 : 0 < 16 / (Real.log q) ^ 2 := by positivity
    nlinarith
  have hprod_gt : q * Real.log q * (1 + 8 / Real.log q) < (p : ℝ) ^ 2 * Real.log (p : ℝ) := by
    calc q * Real.log q * (1 + 8 / Real.log q)
        = (2 * q * (1 + 8 / Real.log q)) * (Real.log q / 2) := by ring
      _ < (p : ℝ) ^ 2 * (Real.log q / 2) :=
          mul_lt_mul_of_pos_right hp2_gt (by positivity)
      _ ≤ (p : ℝ) ^ 2 * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_left hlogp_ge (by positivity)
  have hlt : q * Real.log q * (1 + 1 / Real.log q) < q * Real.log q * (1 + 8 / Real.log q) := by
    have hpos : 0 < q * Real.log q := by positivity
    have h18 : 1 / Real.log q < 8 / Real.log q := by
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    nlinarith
  linarith

/-- Primes at or below the lower quadratic cutoff `y₂⁻` divide a colossally abundant
number to multiplicity at least `2`. -/
theorem ca_factorization_ge_two_of_le_y2m {ε : ℝ} {n p : ℕ}
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n)
    (hp : p.Prime) (hq_ge : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hinv_lb : (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) ≤ ε⁻¹)
    (hp_le : (p : ℝ) ≤ Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
        (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ))) :
    2 ≤ n.factorization p := by
  set q : ℝ := (n.greatestPrimeFactor : ℝ)
  have hlogq : 6 ≤ Real.log q := by
    have h1000 : (6 : ℝ) ≤ Real.log 1000 := by
      have hexp : Real.exp 6 ≤ 1000 := by
        have h3 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h6]
        calc (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 6
          _ ≤ 1000 := by norm_num
      exact (by rw [Real.log_exp] : (6 : ℝ) = Real.log (Real.exp 6)) ▸
        Real.log_le_log (Real.exp_pos 6) hexp
    exact h1000.trans (Real.log_le_log (by norm_num) hq_ge)
  have hlogq_pos : 0 < Real.log q := by linarith
  by_contra! hlt2
  have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεn.pos).mp hεn
  have hε_lb : 1 / (((p : ℝ) + 1) ^ 2 * Real.log (p : ℝ)) ≤ ε := by
    have h1 := (hloc p hp).2
    have h2 := caCriticalParam_antitone_right hp (by omega)
      (by omega : n.factorization p + 1 ≤ 2)
    exact (inv_succ_sq_mul_log_le_caCriticalParam_two hp).trans (h2.trans h1)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hle_prod : q * Real.log q ≤ ((p : ℝ) + 1) ^ 2 * Real.log (p : ℝ) := by
    have h1 : ε⁻¹ ≤ ((p : ℝ) + 1) ^ 2 * Real.log (p : ℝ) := by
      rw [inv_le_comm₀ hεpos (by positivity)]
      simpa [one_div] using hε_lb
    exact hinv_lb.trans h1
  have hlog_le_sq : Real.log q ≤ Real.sqrt (2 * q) := by
    have h1 := log_pow_le_rpow 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 ≤ q)
    rw [pow_one, pow_one, ← Real.sqrt_eq_rpow] at h1
    have h2 : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q := Real.sqrt_mul (by norm_num) _
    have hsq2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1_4 : Real.log q ≤ 2 * Real.sqrt q := by linarith
    have hlog4 := log_pow_le_rpow 1 le_rfl (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 1 ≤ q)
    rw [pow_one, pow_one] at hlog4
    have hq4 : 4 * q ^ ((1 : ℝ) / 4) ≤ Real.sqrt (2 * q) := by
      have hsq : (4 * q ^ ((1 : ℝ) / 4)) ^ 2 ≤ (Real.sqrt (2 * q)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (q ^ ((1 : ℝ) / 4)), ← Real.rpow_mul (by linarith),
          Real.sq_sqrt (by linarith)]
        norm_num [← Real.sqrt_eq_rpow]
        have : (30 : ℝ) ≤ Real.sqrt q := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hqq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by linarith)
        nlinarith
      nlinarith [Real.sqrt_nonneg (2 * q), Real.rpow_nonneg (by linarith : 0 ≤ q) ((1 : ℝ) / 4)]
    linarith
  have hp1_le : (p : ℝ) + 1 ≤ Real.sqrt (2 * q) * (1 - 3 / Real.log q) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * q) / Real.log q :=
      (one_le_div hlogq_pos).mpr hlog_le_sq
    have h2 : Real.sqrt (2 * q) * (1 - 3 / Real.log q) =
        Real.sqrt (2 * q) * (1 - 4 / Real.log q) + Real.sqrt (2 * q) / Real.log q := by ring
    linarith
  have h1m3_pos : 0 < 1 - 3 / Real.log q := by
    have : 3 / Real.log q ≤ 1 / 2 := by rw [div_le_div_iff₀ hlogq_pos (by norm_num)]; linarith
    linarith
  have hp1_sq : ((p : ℝ) + 1) ^ 2 ≤ 2 * q * (1 - 3 / Real.log q) := by
    have hsq := pow_le_pow_left₀ (by positivity) hp1_le 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    have hle1 : (1 - 3 / Real.log q) ^ 2 ≤ 1 - 3 / Real.log q := by
      have : 1 - 3 / Real.log q ≤ 1 := by
        have : 0 ≤ 3 / Real.log q := by positivity
        linarith
      nlinarith
    exact hsq.trans (mul_le_mul_of_nonneg_left hle1 (by linarith))
  have hlogp_le : Real.log (p : ℝ) ≤ (Real.log q / 2) * (1 + 1 / Real.log q) := by
    have hp_le_sq : (p : ℝ) ≤ Real.sqrt (2 * q) := by
      have : 1 - 4 / Real.log q ≤ 1 := by
        have : 0 ≤ 4 / Real.log q := by positivity
        linarith
      nlinarith [Real.sqrt_nonneg (2 * q)]
    have h1 := Real.log_le_log (by exact_mod_cast hp.pos) hp_le_sq
    rw [Real.log_sqrt (by linarith), Real.log_mul (by norm_num) (by linarith)] at h1
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have heq : (Real.log q / 2) * (1 + 1 / Real.log q) = (Real.log q + 1) / 2 := by
      field_simp [hlogq_pos.ne']
    linarith
  have hprod_lt : ((p : ℝ) + 1) ^ 2 * Real.log (p : ℝ) < q * Real.log q := by
    calc ((p : ℝ) + 1) ^ 2 * Real.log (p : ℝ)
        ≤ (2 * q * (1 - 3 / Real.log q)) * ((Real.log q / 2) * (1 + 1 / Real.log q)) :=
          mul_le_mul hp1_sq hlogp_le hlogp_pos.le (by positivity)
      _ = q * Real.log q * (1 - 2 / Real.log q - 3 / (Real.log q) ^ 2) := by ring
      _ < q * Real.log q := by
          have h1 : 0 < 2 / Real.log q + 3 / (Real.log q) ^ 2 := by positivity
          have h2 : 0 < q * Real.log q := by positivity
          nlinarith
  linarith

/-- Primes above the cubic cutoff divide a colossally abundant number to multiplicity
at most `2`. -/
theorem ca_factorization_le_two_of_gt_cube {ε : ℝ} {n p : ℕ}
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n)
    (hp : p.Prime) (hq_ge : (100 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hinv_ub : ε⁻¹ ≤ 2 * (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ))
    (hp_gt : 4 * (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 3) < (p : ℝ)) :
    n.factorization p ≤ 2 := by
  set q : ℝ := (n.greatestPrimeFactor : ℝ)
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  by_contra! hge3
  have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεn.pos).mp hεn
  have hε_ub : ε ≤ 1 / ((p : ℝ) ^ 3 * Real.log (p : ℝ)) := by
    have h1 := (hloc p hp).1 (by omega)
    have h2 := caCriticalParam_antitone_right hp (a := 3) (by norm_num) hge3
    have h3 := caCriticalParam_le_inv_pow_mul_log hp (a := 3) (by norm_num)
    exact h1.trans (h2.trans h3)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp3_logp : (p : ℝ) ^ 3 * Real.log (p : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hεpos]
    simpa [one_div] using hε_ub
  have hcube_pos : 0 < q ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq0 _
  have hp_gt_q3 : q ^ ((1 : ℝ) / 3) < (p : ℝ) := by linarith
  have hlogp_gt : Real.log q / 3 < Real.log (p : ℝ) := by
    have h := Real.log_lt_log hcube_pos hp_gt_q3
    rw [Real.log_rpow hq0] at h
    linarith
  have hp3_gt : 64 * q < (p : ℝ) ^ 3 := by
    have h := pow_lt_pow_left₀ hp_gt (by positivity) (by norm_num : 3 ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast (q ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hq0.le] at h
    norm_num at h
    exact h
  have hprod : 2 * q * Real.log q < (p : ℝ) ^ 3 * Real.log (p : ℝ) := by
    calc 2 * q * Real.log q < (64 * q) * (Real.log q / 3) := by nlinarith
      _ < (p : ℝ) ^ 3 * Real.log (p : ℝ) :=
          mul_lt_mul'' hp3_gt hlogp_gt (by positivity) (by positivity)
  linarith

/-- Uniform upper bound on `v_p(n) * log p` for primes dividing a colossally abundant
number `n` with witness `ε`. -/
theorem ca_factorization_mul_log_le {ε : ℝ} {n p : ℕ}
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hp : p.Prime)
    (hq_ge : (100 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hinv_ub : ε⁻¹ ≤ 2 * (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ)) :
    (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ 3 * Real.log (n.greatestPrimeFactor : ℝ) := by
  set q : ℝ := (n.greatestPrimeFactor : ℝ)
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  by_cases ha0 : n.factorization p = 0
  · rw [ha0]; simp only [Nat.cast_zero, zero_mul]; positivity
  have ha1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero ha0
  have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεn.pos).mp hεn
  have hε_ub : ε ≤ 1 / ((p : ℝ) ^ n.factorization p * Real.log (p : ℝ)) :=
    ((hloc p hp).1 ha1).trans (caCriticalParam_le_inv_pow_mul_log hp ha1)
  have hlogp_ge : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) := by
    have := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ (p : ℝ))
    linarith [Real.log_two_gt_d9]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_pow_le : (p : ℝ) ^ n.factorization p ≤ 4 * q * Real.log q := by
    have h1 : (p : ℝ) ^ n.factorization p * Real.log (p : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hεpos]
      simpa [one_div] using hε_ub
    nlinarith [pow_pos hp_pos (n.factorization p)]
  have hlog_le : Real.log ((p : ℝ) ^ n.factorization p) ≤ Real.log (q ^ 3) := by
    refine Real.log_le_log (by positivity) (hp_pow_le.trans ?_)
    have hlogq_le_q : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hq0]
    have h1 : 4 * q * Real.log q ≤ 4 * q ^ 2 := by nlinarith
    have h2 : 4 * q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
    linarith
  rw [Real.log_pow, Real.log_pow] at hlog_le
  simpa using hlog_le

/-! ### 4. Asymptotic Expansions of `log n`, `log log n`, `log log log n`, and Euler Defect -/

/-- The sum of `log p` over `Nat.primesLE ⌊x⌋₊` equals `Chebyshev.theta x`. -/
theorem sum_primesLE_log_eq_theta (x : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hle, hp⟩; exact ⟨⟨Nat.zero_le _, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hle, hp⟩

/-- Expansion of `log n` as `∑ p ∈ primesLE q, v_p(n) * log p` for colossally abundant
`n ≥ 2`. -/
theorem ca_log_eq_sum_primesLE {n : ℕ} (hn : n.IsColossallyAbundant) (hn2 : 2 ≤ n) :
    Real.log (n : ℝ) =
      ∑ p ∈ Nat.primesLE n.greatestPrimeFactor, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn.ne_zero
  have hreal : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast hprod.symm
  rw [hreal, Real.log_prod fun p hp ↦
      (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _).ne',
    primeFactors_eq_primesLE_of_isColossallyAbundant hn hn2]
  refine Finset.sum_congr rfl fun p _ ↦ Real.log_pow _ _

/-- Decomposition of `log (σ(n) / n)` into the prime Euler product minus the finite-order
defect sum over primes `p ≤ n.greatestPrimeFactor`. -/
theorem ca_log_abundancyIndex_eq {n : ℕ} (hn : n.IsColossallyAbundant) (hn2 : 2 ≤ n) :
    Real.log (n.abundancyIndex : ℝ) =
      (∑ p ∈ Nat.primesLE n.greatestPrimeFactor, -Real.log (1 - (p : ℝ)⁻¹)) -
        ∑ p ∈ Nat.primesLE n.greatestPrimeFactor,
          -Real.log (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹) := by
  rw [Nat.cast_abundancyIndex_eq_abundancyEulerProd_mul hn.ne_zero]
  have hH_pos : 0 < n.abundancyEulerProd := Nat.abundancyEulerProd_pos n
  have hdef_pos : 0 < ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (n.factorization p + 1)) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (n.factorization p + 1) := by
      calc (2 : ℝ) ≤ (p : ℝ) := hp2
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ (n.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have : 1 / (p : ℝ) ^ (n.factorization p + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  rw [Real.log_mul hH_pos.ne' hdef_pos.ne', Nat.abundancyEulerProd_def,
    primeFactors_eq_primesLE_of_isColossallyAbundant hn hn2]
  rw [Real.log_prod fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact (div_pos (by linarith) (by linarith)).ne']
  rw [Real.log_prod fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (n.factorization p + 1) := by
      calc (2 : ℝ) ≤ (p : ℝ) := hp2
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ (n.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have : 1 / (p : ℝ) ^ (n.factorization p + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith]
  have h1 : ∀ p ∈ Nat.primesLE n.greatestPrimeFactor,
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) = -Real.log (1 - (p : ℝ)⁻¹) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hinv : (p : ℝ) / ((p : ℝ) - 1) = (1 - (p : ℝ)⁻¹)⁻¹ := by
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    rw [hinv, Real.log_inv]
  rw [Finset.sum_congr rfl h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ by rw [one_div, neg_neg]

/-- Asymptotic comparison between `(y * log y)⁻¹` and `√2 / (√q * log q)` for
`y = √(2 q) * (1 + s / log q)`. -/
theorem inv_y2_mul_log_y2_sub_asymptotic {q s : ℝ} (hq : 1000 ≤ q) (hs : |s| ≤ 4)
    (hlogq : 16 ≤ Real.log q) :
    let y := Real.sqrt (2 * q) * (1 + s / Real.log q)
    |1 / (y * Real.log y) - Real.sqrt 2 / (Real.sqrt q * Real.log q)| ≤
      40 / (Real.sqrt q * (Real.log q) ^ 2) := by
  intro y
  have hq0 : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let a : ℝ := s / Real.log q
  have ha_abs : |a| ≤ 4 / Real.log q := by
    rw [abs_div, abs_of_pos hlogq_pos]
    exact div_le_div_of_nonneg_right hs hlogq_pos.le
  have ha_quarter : |a| ≤ 1 / 4 :=
    ha_abs.trans (by rw [div_le_div_iff₀ hlogq_pos (by norm_num)]; linarith)
  have h1a_pos : 0 < 1 + a := by linarith [(abs_le.mp ha_quarter).1]
  have hy_eq : y = Real.sqrt 2 * Real.sqrt q * (1 + a) := by
    dsimp only [y, a]; rw [Real.sqrt_mul (by norm_num)]
  have hlogy : Real.log y =
      (Real.log q / 2) * (1 + (Real.log 2 + 2 * Real.log (1 + a)) / Real.log q) := by
    rw [show y = Real.sqrt (2 * q) * (1 + a) from rfl,
      Real.log_mul (Real.sqrt_pos.mpr (by linarith)).ne' h1a_pos.ne',
      Real.log_sqrt (by linarith), Real.log_mul (by norm_num) hq0.ne']
    field_simp [hlogq_pos.ne']; ring
  let b : ℝ := (Real.log 2 + 2 * Real.log (1 + a)) / Real.log q
  have hb_abs : |b| ≤ 3 / Real.log q := by
    rw [abs_div, abs_of_pos hlogq_pos]
    refine div_le_div_of_nonneg_right ?_ hlogq_pos.le
    have hlog2 : |Real.log 2| ≤ 1 := by
      rw [abs_of_pos (Real.log_pos (by norm_num))]; linarith [Real.log_two_lt_d9]
    have hloga : |Real.log (1 + a)| ≤ 2 * |a| := abs_log_one_add_le_two_mul_abs (by linarith)
    have h2a : 2 * |a| ≤ 1 / 2 := by linarith
    have htri := abs_add_le (Real.log 2) (2 * Real.log (1 + a))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  have hb_quarter : |b| ≤ 1 / 4 :=
    hb_abs.trans (by rw [div_le_div_iff₀ hlogq_pos (by norm_num)]; linarith)
  have h1b_pos : 0 < 1 + b := by linarith [(abs_le.mp hb_quarter).1]
  have hprod_ge : 1 / 2 ≤ (1 + a) * (1 + b) := by
    have ha1 : 3 / 4 ≤ 1 + a := by linarith [(abs_le.mp ha_quarter).1]
    have hb1 : 3 / 4 ≤ 1 + b := by linarith [(abs_le.mp hb_quarter).1]
    nlinarith
  have hprod_sub : |(1 + a) * (1 + b) - 1| ≤ 8 / Real.log q := by
    have hrew : (1 + a) * (1 + b) - 1 = a + b + a * b := by ring
    rw [hrew]
    have hab : |a * b| ≤ 1 / Real.log q := by
      rw [abs_mul]
      calc |a| * |b| ≤ (1 / 4) * (3 / Real.log q) :=
            mul_le_mul ha_quarter hb_abs (abs_nonneg b) (by norm_num)
        _ ≤ 1 / Real.log q := by
            rw [show (1 / 4 : ℝ) * (3 / Real.log q) = (3 / 4) / Real.log q by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hlogq_pos.le
    have htri : |a + b + a * b| ≤ |a| + |b| + |a * b| := by
      linarith [abs_add_le (a + b) (a * b), abs_add_le a b]
    have hsum : 4 / Real.log q + 3 / Real.log q + 1 / Real.log q = 8 / Real.log q := by ring
    linarith
  have hy_logy : y * Real.log y =
      (Real.sqrt q * Real.log q / Real.sqrt 2) * ((1 + a) * (1 + b)) := by
    rw [hlogy, hy_eq]
    dsimp only [b]
    field_simp [hsq2.ne']
    rw [Real.sq_sqrt (by norm_num)]
  have hdiff : 1 / (y * Real.log y) - Real.sqrt 2 / (Real.sqrt q * Real.log q) =
      (Real.sqrt 2 / (Real.sqrt q * Real.log q)) *
        ((1 - (1 + a) * (1 + b)) / ((1 + a) * (1 + b))) := by
    rw [hy_logy]
    field_simp [hsq2.ne', hsqq.ne', hlogq_pos.ne', (by linarith : (1 + a) * (1 + b) ≠ 0)]
  rw [hdiff, abs_mul,
    abs_of_pos (by positivity : 0 < Real.sqrt 2 / (Real.sqrt q * Real.log q)), abs_div,
    abs_of_pos (by linarith : 0 < (1 + a) * (1 + b)), abs_sub_comm]
  have hsq2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc (Real.sqrt 2 / (Real.sqrt q * Real.log q)) *
        (|(1 + a) * (1 + b) - 1| / ((1 + a) * (1 + b)))
      ≤ (2 / (Real.sqrt q * Real.log q)) * ((8 / Real.log q) / (1 / 2)) := by
        gcongr
    _ = 32 / (Real.sqrt q * (Real.log q) ^ 2) := by ring
    _ ≤ 40 / (Real.sqrt q * (Real.log q) ^ 2) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)


private lemma y2m_le_y2p_of_log_pos {q : ℝ} (hlogq : 0 < Real.log q) :
    Real.sqrt (2 * q) * (1 - 4 / Real.log q) ≤ Real.sqrt (2 * q) * (1 + 4 / Real.log q) := by
  have : 0 < 4 / Real.log q := by positivity
  nlinarith [Real.sqrt_nonneg (2 * q)]

private lemma ca_log_n_split {ε : ℝ} {n : ℕ}
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hn2 : 2 ≤ n)
    (hq1000 : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hlogq16 : 16 ≤ Real.log (n.greatestPrimeFactor : ℝ))
    (hy2p_le_q : Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 + 4 / Real.log (n.greatestPrimeFactor : ℝ)) ≤ (n.greatestPrimeFactor : ℝ))
    (hcube_le_y2m : 4 * (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 3) ≤
      Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
        (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (h4_le_y2m : 4 ≤ Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hinv_lb : (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) ≤ ε⁻¹)
    (hinv_ub1 : ε⁻¹ ≤ (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) *
      (1 + 1 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hinv_ub2 : ε⁻¹ ≤ 2 * (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ)) :
    let qN : ℕ := n.greatestPrimeFactor
    let q : ℝ := (qN : ℝ)
    let y₂m : ℝ := Real.sqrt (2 * q) * (1 - 4 / Real.log q)
    let y₂p : ℝ := Real.sqrt (2 * q) * (1 + 4 / Real.log q)
    let z : ℝ := 4 * q ^ ((1 : ℝ) / 3)
    (∑ p ∈ Nat.primesLE qN, ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) -
      Chebyshev.theta y₂m =
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
        ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
        ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) -
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z), Real.log (p : ℝ)) := by
  intro qN q y₂m y₂p z
  have hlogq : 0 < Real.log q := by linarith
  have hy2m_pos : 0 < y₂m := by linarith
  have hy2m_le_y2p : y₂m ≤ y₂p := y2m_le_y2p_of_log_pos hlogq
  have hθ_y2m : Chebyshev.theta y₂m =
      ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m), Real.log (p : ℝ) := by
    rw [← sum_primesLE_log_eq_theta y₂m]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_filter]
    constructor
    · rintro ⟨hle, hp⟩
      have hpr : (p : ℝ) ≤ y₂m := (Nat.le_floor_iff hy2m_pos.le).mp hle
      have hpq : p ≤ qN := by exact_mod_cast hpr.trans (hy2m_le_y2p.trans hy2p_le_q)
      exact ⟨⟨hpq, hp⟩, hpr⟩
    · rintro ⟨⟨_, hp⟩, hpr⟩
      exact ⟨Nat.le_floor hpr, hp⟩
  rw [hθ_y2m]
  -- Split primesLE qN into: p ≤ z, z < p ≤ y₂m, y₂m < p ≤ y₂p, y₂p < p
  have hzero_hi : ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂p < (p : ℝ)),
      ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have ⟨hmem, hgt⟩ := Finset.mem_filter.mp hp
    have h1 := ca_factorization_eq_one_of_gt_y2p hεpos hεn hn2
      (Nat.prime_of_mem_primesLE hmem) (Nat.le_of_mem_primesLE hmem) (by linarith) hinv_ub1 hgt
    simp [h1]
  have htwo_mid : ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ y₂m),
      ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ y₂m),
        Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have ⟨hmem, hgt, hle⟩ := Finset.mem_filter.mp hp
    have hp_pr := Nat.prime_of_mem_primesLE hmem
    have hge2 := ca_factorization_ge_two_of_le_y2m hεpos hεn hp_pr hq1000 hinv_lb hle
    have hle2 := ca_factorization_le_two_of_gt_cube hεpos hεn hp_pr (by linarith) hinv_ub2 hgt
    have h2 : n.factorization p = 2 := by omega
    simp [h2]
  have hpart_all :
      (∑ p ∈ Nat.primesLE qN, ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) =
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ y₂m),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂p < (p : ℝ)),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    let g : ℕ → ℝ := fun p ↦ ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)
    have s1 := (Finset.sum_filter_add_sum_filter_not (Nat.primesLE qN)
      (fun p : ℕ ↦ (p : ℝ) ≤ y₂p) g).symm
    have s2 := (Finset.sum_filter_add_sum_filter_not
      ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p))
      (fun p : ℕ ↦ (p : ℝ) ≤ y₂m) g).symm
    have s3 := (Finset.sum_filter_add_sum_filter_not
      (((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p)).filter
        (fun p : ℕ ↦ (p : ℝ) ≤ y₂m))
      (fun p : ℕ ↦ (p : ℝ) ≤ z) g).symm
    have eq1 : (((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p)).filter
        (fun p : ℕ ↦ (p : ℝ) ≤ y₂m)).filter (fun p : ℕ ↦ (p : ℝ) ≤ z) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z) := by
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨⟨h, _⟩, _⟩, hz⟩; exact ⟨h, hz⟩
      · rintro ⟨h, hz⟩; exact ⟨⟨⟨h, hz.trans (hcube_le_y2m.trans hy2m_le_y2p)⟩,
          hz.trans hcube_le_y2m⟩, hz⟩
    have eq2 : (((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p)).filter
        (fun p : ℕ ↦ (p : ℝ) ≤ y₂m)).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ z) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ y₂m) := by
      ext p; simp only [Finset.mem_filter, not_le]; constructor
      · rintro ⟨⟨⟨h, _⟩, hm⟩, hz⟩; exact ⟨h, hz, hm⟩
      · rintro ⟨h, hz, hm⟩; exact ⟨⟨⟨h, hm.trans hy2m_le_y2p⟩, hm⟩, hz⟩
    have eq3 : ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂p)).filter
        (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y₂m) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p) := by
      ext p; simp only [Finset.mem_filter, not_le]; constructor
      · rintro ⟨⟨h, hp⟩, hm⟩; exact ⟨h, hm, hp⟩
      · rintro ⟨h, hm, hp⟩; exact ⟨⟨h, hp⟩, hm⟩
    have eq4 : (Nat.primesLE qN).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y₂p) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂p < (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [s1, s2, s3, eq1, eq2, eq3, eq4]
  have hpart_y2m :
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m), Real.log (p : ℝ)) =
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z), Real.log (p : ℝ)) +
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ y₂m),
          Real.log (p : ℝ)) := by
    have s := (Finset.sum_filter_add_sum_filter_not
      ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m))
      (fun p : ℕ ↦ (p : ℝ) ≤ z) (fun p : ℕ ↦ Real.log (p : ℝ))).symm
    have eq1 : ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m)).filter
        (fun p : ℕ ↦ (p : ℝ) ≤ z) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z) := by
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨h, _⟩, hz⟩; exact ⟨h, hz⟩
      · rintro ⟨h, hz⟩; exact ⟨⟨h, hz.trans hcube_le_y2m⟩, hz⟩
    have eq2 : ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ y₂m)).filter
        (fun p : ℕ ↦ ¬ (p : ℝ) ≤ z) =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ z < (p : ℝ) ∧ (p : ℝ) ≤ y₂m) := by
      ext p; simp only [Finset.mem_filter, not_le]; constructor
      · rintro ⟨⟨h, hm⟩, hz⟩; exact ⟨h, hz, hm⟩
      · rintro ⟨h, hz, hm⟩; exact ⟨⟨h, hm⟩, hz⟩
    rw [s, eq1, eq2]
  rw [hpart_all, hzero_hi, htwo_mid, hpart_y2m]; ring

private lemma ca_log_n_mid_bound {Cθ ε : ℝ} {n : ℕ}
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n)
    (hq1000 : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hlogq16 : 16 ≤ Real.log (n.greatestPrimeFactor : ℝ))
    (hy2p_le_q : Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 + 4 / Real.log (n.greatestPrimeFactor : ℝ)) ≤ (n.greatestPrimeFactor : ℝ))
    (hcube_le_y2m : 4 * (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 3) ≤
      Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
        (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (h4_le_y2m : 4 ≤ Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hinv_ub2 : ε⁻¹ ≤ 2 * (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ))
    (hθ_err : ∀ y : ℝ, 4 ≤ y → y ≤ 4 * Real.sqrt (n.greatestPrimeFactor : ℝ) →
      |Chebyshev.theta y - y| ≤
        2 * Cθ * Real.sqrt (n.greatestPrimeFactor : ℝ) / Real.log (n.greatestPrimeFactor : ℝ)) :
    let qN : ℕ := n.greatestPrimeFactor
    let q : ℝ := (qN : ℝ)
    let y₂m : ℝ := Real.sqrt (2 * q) * (1 - 4 / Real.log q)
    let y₂p : ℝ := Real.sqrt (2 * q) * (1 + 4 / Real.log q)
    |∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
      ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)| ≤
      (4 * Cθ + 16) * Real.sqrt q / Real.log q := by
  intro qN q y₂m y₂p
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hy2m_pos : 0 < y₂m := by linarith
  have hy2m_le_y2p : y₂m ≤ y₂p := y2m_le_y2p_of_log_pos hlogq
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq2q_le : Real.sqrt (2 * q) ≤ 2 * Real.sqrt q := by
    rw [Real.sqrt_mul (by norm_num)]; exact mul_le_mul_of_nonneg_right hsq2_le2 hsqq.le
  have hy2p_le_4sq : y₂p ≤ 4 * Real.sqrt q := by
    dsimp only [y₂p]
    have : 1 + 4 / Real.log q ≤ 2 := by
      have : 4 / Real.log q ≤ 1 := by rw [div_le_one hlogq]; linarith
      linarith
    nlinarith [Real.sqrt_nonneg (2 * q)]
  have hy2m_le_4sq : y₂m ≤ 4 * Real.sqrt q := hy2m_le_y2p.trans hy2p_le_4sq
  let z : ℝ := 4 * q ^ ((1 : ℝ) / 3)
  have hnn : 0 ≤ ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
      ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p hp ↦
      mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt.le))
  rw [abs_of_nonneg hnn]
  have hle_log : ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
      ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
        Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have ⟨hmem, hgt, _⟩ := Finset.mem_filter.mp hp
    have hp_pr := Nat.prime_of_mem_primesLE hmem
    have hle2 := ca_factorization_le_two_of_gt_cube hεpos hεn hp_pr (by linarith) hinv_ub2
      (hcube_le_y2m.trans_lt hgt)
    have h1 : ((n.factorization p - 1 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : n.factorization p - 1 ≤ 1)
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    nlinarith
  have hθ_diff : ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
      Real.log (p : ℝ) = Chebyshev.theta y₂p - Chebyshev.theta y₂m := by
    rw [← sum_primesLE_log_eq_theta y₂p,
      ← sum_primesLE_log_eq_theta y₂m]
    have hsub : Nat.primesLE ⌊y₂m⌋₊ ⊆ Nat.primesLE ⌊y₂p⌋₊ := fun p hp ↦ by
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.floor_mono hy2m_le_y2p), hp.2⟩
    have hsdiff : Nat.primesLE ⌊y₂p⌋₊ \ Nat.primesLE ⌊y₂m⌋₊ =
        (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p) := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hlep, hp⟩, hnot⟩
        have hp_lep : (p : ℝ) ≤ y₂p := (Nat.le_floor_iff (by linarith)).mp hlep
        have hp_gtm : y₂m < (p : ℝ) := by
          by_contra! hle
          exact hnot ⟨Nat.le_floor hle, hp⟩
        have hpq : p ≤ qN := by exact_mod_cast hp_lep.trans hy2p_le_q
        exact ⟨⟨hpq, hp⟩, hp_gtm, hp_lep⟩
      · rintro ⟨⟨_, hp⟩, hgt, hlep⟩
        refine ⟨⟨Nat.le_floor hlep, hp⟩, fun h ↦ ?_⟩
        have := (Nat.le_floor_iff hy2m_pos.le).mp h.1
        linarith
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hθ_diff] at hle_log
  have h1 := hθ_err y₂p (h4_le_y2m.trans hy2m_le_y2p) hy2p_le_4sq
  have h2 := hθ_err y₂m h4_le_y2m hy2m_le_4sq
  have hgap_y : y₂p - y₂m ≤ 16 * Real.sqrt q / Real.log q := by
    have heq : y₂p - y₂m = 8 * Real.sqrt (2 * q) / Real.log q := by
      dsimp only [y₂p, y₂m]; ring
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hlogq.le
  have hrew : Chebyshev.theta y₂p - Chebyshev.theta y₂m =
      (Chebyshev.theta y₂p - y₂p) - (Chebyshev.theta y₂m - y₂m) + (y₂p - y₂m) := by ring
  have hle_abs : Chebyshev.theta y₂p - Chebyshev.theta y₂m ≤
      |Chebyshev.theta y₂p - y₂p| + |Chebyshev.theta y₂m - y₂m| + (y₂p - y₂m) := by
    rw [hrew]
    have := le_abs_self (Chebyshev.theta y₂p - y₂p)
    have := neg_le_abs (Chebyshev.theta y₂m - y₂m)
    linarith
  calc _ ≤ Chebyshev.theta y₂p - Chebyshev.theta y₂m := hle_log
    _ ≤ 2 * Cθ * Real.sqrt q / Real.log q + 2 * Cθ * Real.sqrt q / Real.log q +
          16 * Real.sqrt q / Real.log q := by linarith
    _ = (4 * Cθ + 16) * Real.sqrt q / Real.log q := by ring

/-- Asymptotic expansion of `log n` for a large colossally abundant number `n` with witness `ε`
and greatest prime factor `q` under an `O(√x (log x)^2)` Chebyshev bound. -/
theorem ca_log_n_asymptotic {Cθ ε : ℝ} {n : ℕ}
    (hCθpos : 0 < Cθ)
    (hCθ : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * Real.sqrt x * (Real.log x) ^ 2)
    (hεpos : 0 < ε) (hεn : Nat.IsColossallyAbundantAt ε n) (hn2 : 2 ≤ n)
    (hq1000 : (1000 : ℝ) ≤ (n.greatestPrimeFactor : ℝ))
    (hlogq16 : 16 ≤ Real.log (n.greatestPrimeFactor : ℝ))
    (hlog4_q4 : (Real.log (n.greatestPrimeFactor : ℝ)) ^ 4 ≤
      (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 4))
    (hq3_log2 : (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 3) *
      (Real.log (n.greatestPrimeFactor : ℝ)) ^ 2 ≤ Real.sqrt (n.greatestPrimeFactor : ℝ))
    (hy2p_le_q : Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 + 4 / Real.log (n.greatestPrimeFactor : ℝ)) ≤ (n.greatestPrimeFactor : ℝ))
    (hcube_le_y2m : 4 * (n.greatestPrimeFactor : ℝ) ^ ((1 : ℝ) / 3) ≤
      Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
        (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (h4_le_y2m : 4 ≤ Real.sqrt (2 * (n.greatestPrimeFactor : ℝ)) *
      (1 - 4 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hinv_lb : (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) ≤ ε⁻¹)
    (hinv_ub1 : ε⁻¹ ≤ (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ) *
      (1 + 1 / Real.log (n.greatestPrimeFactor : ℝ)))
    (hinv_ub2 : ε⁻¹ ≤ 2 * (n.greatestPrimeFactor : ℝ) * Real.log (n.greatestPrimeFactor : ℝ)) :
    let q : ℝ := (n.greatestPrimeFactor : ℝ)
    |Real.log (n : ℝ) - (Chebyshev.theta q + Real.sqrt (2 * q))| ≤
      (40 + 6 * Cθ + 4 * Real.log 4) * Real.sqrt q / Real.log q := by
  intro q
  set qN : ℕ := n.greatestPrimeFactor
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  let y₂m : ℝ := Real.sqrt (2 * q) * (1 - 4 / Real.log q)
  let y₂p : ℝ := Real.sqrt (2 * q) * (1 + 4 / Real.log q)
  let z : ℝ := 4 * q ^ ((1 : ℝ) / 3)
  have hy2m_pos : 0 < y₂m := by linarith
  have hy2m_le_y2p : y₂m ≤ y₂p := y2m_le_y2p_of_log_pos hlogq
  have hz_pos : 0 < z := by positivity
  rw [ca_log_eq_sum_primesLE ⟨ε, hεpos, hεn⟩ hn2]
  have hθq : Chebyshev.theta q = ∑ p ∈ Nat.primesLE qN, Real.log (p : ℝ) := by
    have := sum_primesLE_log_eq_theta q
    rw [Nat.floor_natCast] at this
    exact this.symm
  have hdiff_sum :
      (∑ p ∈ Nat.primesLE qN, (n.factorization p : ℝ) * Real.log (p : ℝ)) -
        Chebyshev.theta q =
      ∑ p ∈ Nat.primesLE qN, ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [hθq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem : p ∈ n.primeFactors := by
      rw [primeFactors_eq_primesLE_of_isColossallyAbundant ⟨ε, hεpos, hεn⟩ hn2]; exact hp
    have ha1 : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
    rw [Nat.cast_sub ha1, Nat.cast_one]; ring
  have hsplit_main :=
    ca_log_n_split hεpos hεn hn2 hq1000 hlogq16 hy2p_le_q hcube_le_y2m h4_le_y2m
      hinv_lb hinv_ub1 hinv_ub2
  -- Bound each piece using y ≤ 4 * √q
  have hθ_err : ∀ y : ℝ, 4 ≤ y → y ≤ 4 * Real.sqrt q →
      |Chebyshev.theta y - y| ≤ 2 * Cθ * Real.sqrt q / Real.log q := fun y hy4 hy_le ↦ by
    have h1 := hCθ y (by linarith)
    have h4sq_le_q : 4 * Real.sqrt q ≤ q := by
      have : (4 * Real.sqrt q) ^ 2 ≤ q ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hq0.le]; nlinarith
      nlinarith [hsqq]
    have hlogy : Real.log y ≤ Real.log q := Real.log_le_log (by linarith) (hy_le.trans h4sq_le_q)
    have hsqy : Real.sqrt y ≤ 2 * q ^ ((1 : ℝ) / 4) := by
      calc Real.sqrt y ≤ Real.sqrt (4 * Real.sqrt q) := Real.sqrt_le_sqrt hy_le
        _ = 2 * Real.sqrt (Real.sqrt q) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]]
        _ = 2 * q ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]; norm_num
    have hlog3_le : (Real.log q) ^ 3 ≤ q ^ ((1 : ℝ) / 4) := by
      have : (Real.log q) ^ 3 ≤ (Real.log q) ^ 4 := by
        have h16 : (1 : ℝ) ≤ Real.log q := by linarith
        calc (Real.log q) ^ 3 = (Real.log q) ^ 3 * 1 := (mul_one _).symm
          _ ≤ (Real.log q) ^ 3 * Real.log q := mul_le_mul_of_nonneg_left h16 (by positivity)
          _ = (Real.log q) ^ 4 := by ring
      exact this.trans hlog4_q4
    have hq4_sq : q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4) = Real.sqrt q := by
      rw [← Real.rpow_add hq0, Real.sqrt_eq_rpow]; norm_num
    calc |Chebyshev.theta y - y|
        ≤ Cθ * Real.sqrt y * (Real.log y) ^ 2 := h1
      _ ≤ Cθ * (2 * q ^ ((1 : ℝ) / 4)) * (Real.log q) ^ 2 := by
          gcongr; exact Real.log_nonneg (by linarith)
      _ ≤ 2 * Cθ * Real.sqrt q / Real.log q := by
          rw [le_div_iff₀ hlogq]
          calc Cθ * (2 * q ^ ((1 : ℝ) / 4)) * (Real.log q) ^ 2 * Real.log q
              = 2 * Cθ * q ^ ((1 : ℝ) / 4) * (Real.log q) ^ 3 := by ring
            _ ≤ 2 * Cθ * q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left hlog3_le (by positivity)
            _ = 2 * Cθ * (q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 4)) := by ring
            _ = 2 * Cθ * Real.sqrt q := by rw [hq4_sq]
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq2q_le : Real.sqrt (2 * q) ≤ 2 * Real.sqrt q := by
    rw [Real.sqrt_mul (by norm_num)]; exact mul_le_mul_of_nonneg_right hsq2_le2 hsqq.le
  have hy2p_le_4sq : y₂p ≤ 4 * Real.sqrt q := by
    dsimp only [y₂p]
    have : 1 + 4 / Real.log q ≤ 2 := by
      have : 4 / Real.log q ≤ 1 := by rw [div_le_one hlogq]; linarith
      linarith
    nlinarith [Real.sqrt_nonneg (2 * q)]
  have hy2m_le_4sq : y₂m ≤ 4 * Real.sqrt q := hy2m_le_y2p.trans hy2p_le_4sq
  have hterm1 : |Chebyshev.theta y₂m - Real.sqrt (2 * q)| ≤
      (2 * Cθ + 8) * Real.sqrt q / Real.log q := by
    have h1 := hθ_err y₂m h4_le_y2m hy2m_le_4sq
    have h2 : |y₂m - Real.sqrt (2 * q)| ≤ 8 * Real.sqrt q / Real.log q := by
      have heq : y₂m - Real.sqrt (2 * q) = -(4 * Real.sqrt (2 * q) / Real.log q) := by
        dsimp only [y₂m]; ring
      rw [heq, abs_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) hlogq.le
    have htri : |Chebyshev.theta y₂m - Real.sqrt (2 * q)| ≤
        |Chebyshev.theta y₂m - y₂m| + |y₂m - Real.sqrt (2 * q)| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (Chebyshev.theta y₂m - y₂m) (y₂m - Real.sqrt (2 * q))
    calc |Chebyshev.theta y₂m - Real.sqrt (2 * q)|
        ≤ 2 * Cθ * Real.sqrt q / Real.log q + 8 * Real.sqrt q / Real.log q := by linarith
      _ = (2 * Cθ + 8) * Real.sqrt q / Real.log q := by ring
  have hterm2 :=
    ca_log_n_mid_bound hεpos hεn hq1000 hlogq16 hy2p_le_q hcube_le_y2m h4_le_y2m
      hinv_ub2 hθ_err
  have hterm3 : |∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
      ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)| ≤
      12 * Real.sqrt q / Real.log q := by
    have hnn : 0 ≤ ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
        ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p hp ↦
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by
            exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt.le))
    rw [abs_of_nonneg hnn]
    have hterm_le : ∀ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
        ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 3 * Real.log q := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
      have h1 : ((n.factorization p - 1 : ℕ) : ℝ) ≤ (n.factorization p : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      exact (mul_le_mul_of_nonneg_right h1 hlogp_nn).trans
        (ca_factorization_mul_log_le hεpos hεn hp_pr (by linarith) hinv_ub2)
    have hcard : (((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card : ℝ) ≤ z := by
      have hsub : (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z) ⊆ Finset.Icc 1 ⌊z⌋₊ :=
        fun p hp ↦ by
        have ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hmem).pos, Nat.le_floor hle⟩
      have hc : ((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card ≤ ⌊z⌋₊ :=
        (Finset.card_le_card hsub).trans (by simp)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hz_pos.le)
    calc ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ (((Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card : ℝ) * (3 * Real.log q) := by
          simpa using Finset.sum_le_sum hterm_le
      _ ≤ z * (3 * Real.log q) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 12 * (q ^ ((1 : ℝ) / 3) * Real.log q) := by dsimp only [z]; ring
      _ ≤ 12 * Real.sqrt q / Real.log q := by
          rw [le_div_iff₀ hlogq]
          calc 12 * (q ^ ((1 : ℝ) / 3) * Real.log q) * Real.log q
              = 12 * (q ^ ((1 : ℝ) / 3) * (Real.log q) ^ 2) := by ring
            _ ≤ 12 * Real.sqrt q := by linarith [hq3_log2]
  have hterm4 : |∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z), Real.log (p : ℝ)| ≤
      4 * Real.log 4 * Real.sqrt q / Real.log q := by
    have hnn : 0 ≤ ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z), Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p hp ↦
        Real.log_nonneg (by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_lt.le)
    rw [abs_of_nonneg hnn]
    have hsub : (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z) ⊆ Nat.primesLE ⌊z⌋₊ :=
      fun p hp ↦ by
      have ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, Nat.prime_of_mem_primesLE hmem⟩
    have hle_θ : ∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z), Real.log (p : ℝ) ≤
        Chebyshev.theta z := by
      rw [← sum_primesLE_log_eq_theta z]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
    have hθz : Chebyshev.theta z ≤ Real.log 4 * z := Chebyshev.theta_le_log4_mul_x hz_pos.le
    calc _ ≤ Real.log 4 * z := hle_θ.trans hθz
      _ = 4 * Real.log 4 * q ^ ((1 : ℝ) / 3) := by dsimp only [z]; ring
      _ ≤ 4 * Real.log 4 * Real.sqrt q / Real.log q := by
          rw [le_div_iff₀ hlogq]
          have h1 : q ^ ((1 : ℝ) / 3) * Real.log q ≤ q ^ ((1 : ℝ) / 3) * (Real.log q) ^ 2 := by
            have hle : Real.log q ≤ (Real.log q) ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_right hlogq.le (by linarith [hlogq16])
            exact mul_le_mul_of_nonneg_left hle (by positivity)
          have h2 := h1.trans hq3_log2
          have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          calc 4 * Real.log 4 * q ^ ((1 : ℝ) / 3) * Real.log q
              = 4 * Real.log 4 * (q ^ ((1 : ℝ) / 3) * Real.log q) := by ring
            _ ≤ 4 * Real.log 4 * Real.sqrt q :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
  have hrew_logn :
      (∑ p ∈ Nat.primesLE qN, (n.factorization p : ℝ) * Real.log (p : ℝ)) -
        (Chebyshev.theta q + Real.sqrt (2 * q)) =
      (Chebyshev.theta y₂m - Real.sqrt (2 * q)) +
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ y₂m < (p : ℝ) ∧ (p : ℝ) ≤ y₂p),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) -
      (∑ p ∈ (Nat.primesLE qN).filter (fun p : ℕ ↦ (p : ℝ) ≤ z), Real.log (p : ℝ)) := by
    linarith [hdiff_sum, hsplit_main]
  rw [hrew_logn]
  have htri4 : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦
    calc |a + b + c - d| ≤ |a + b + c| + |d| := abs_sub _ _
      _ ≤ |a + b| + |c| + |d| := by linarith [abs_add_le (a + b) c]
      _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]
  refine (htri4 _ _ _ _).trans ?_
  calc _ ≤ (2 * Cθ + 8) * Real.sqrt q / Real.log q + (4 * Cθ + 16) * Real.sqrt q / Real.log q +
          12 * Real.sqrt q / Real.log q + 4 * Real.log 4 * Real.sqrt q / Real.log q := by
            linarith [hterm1, hterm2, hterm3, hterm4]
    _ = (36 + 6 * Cθ + 4 * Real.log 4) * Real.sqrt q / Real.log q := by ring
    _ ≤ (40 + 6 * Cθ + 4 * Real.log 4) * Real.sqrt q / Real.log q := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hsqq.le) hlogq.le

end PaperLib.ArithmeticFunction

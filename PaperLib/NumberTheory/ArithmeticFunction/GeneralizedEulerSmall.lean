module

public import PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEuler

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Formulas for Cai's Generalized Euler Function at $e = 3, 4, 6$

This file proves the explicit formulas for Cai's generalized Euler function $\varphi_e(n)$ for
$e \in \{3, 4, 6\}$ (Cai–Shen–Hu 2013; Shen–Cai–Hu 2016) unconditionally in Lean with standard
axioms, using the Möbius inversion formula, Jacobi-symbol floor identities, and multiplicative
Euler products from `PaperLib.NumberTheory.ArithmeticFunction.GeneralizedEuler`.

## Main declarations

- `Nat.ratCast_generalizedTotient_three_eq`: explicit formula for $\varphi_3(n)$ for $n > 3$
  (Cai–Shen–Hu 2013).
- `Nat.ratCast_generalizedTotient_four_eq`: explicit formula for $\varphi_4(n)$ for $n > 4$
  (Shen–Cai–Hu 2016).
- `Nat.ratCast_generalizedTotient_six_eq`: explicit formula for $\varphi_6(n)$ for $n > 6$
  (Shen–Cai–Hu 2016).
- `Nat.ratCast_generalizedTotient_three_of_coprime_three`,
  `Nat.four_mul_generalizedTotient_four_of_odd`,
  `Nat.six_mul_generalizedTotient_six_of_coprime_six`:
  exact formulas on coprime/odd/smooth parts used in recursive reductions.

## References

* Shichun Yang, Qunying Liao, Shan Du, Huili Wang, *The Explicit Formula and Parity for Some
  Generalized Euler Functions*, arXiv:2112.11725 (2021) (source licensed under CC BY 4.0).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.omega
open scoped NumberTheorySymbols

namespace Nat

section Helpers

/-- For any positive integer $n$, $\sum_{d \mid n} \mu(n / d) d = \varphi(n)$. -/
private theorem sum_moebius_mul_self {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) = (n.totient : ℤ) := by
  have h := cast_generalizedTotient_eq_sum_moebius (e := 1) hn
  simpa using h.symm

/-- For $n > 1$, $\sum_{d \mid n} \mu(n / d) = 0$. -/
private theorem sum_moebius_div_eq_zero {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, μ (n / d) = 0 := by
  have h1 : ∑ d ∈ n.divisors, μ (n / d) = ∑ d ∈ n.divisors, μ d := by
    rw [← Nat.sum_divisorsAntidiagonal' (fun k _ ↦ μ k),
      Nat.sum_divisorsAntidiagonal (fun k _ ↦ μ k)]
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  simp only [hn.ne', ↓reduceIte] at h2
  exact h2

/-- Splitting $n = p^a m$ with $p \nmid m$: helper for `cardFactors` and `cardDistinctFactors`. -/
private theorem cardFactors_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    Ω (p ^ a * m) = a + Ω m := by
  rw [cardFactors_mul (pow_ne_zero a hp.ne_zero) hm.ne', cardFactors_apply_prime_pow hp]

private theorem cardDistinctFactors_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hm : 0 < m) (hpm : ¬ p ∣ m) :
    ω (p ^ a * m) = 1 + ω m := by
  have hcop : (p ^ a).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left a
  rw [cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm.ne',
    Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
    Nat.primeFactors_pow p ha.ne', hp.primeFactors, Finset.card_singleton]

end Helpers

section PhiFour

/-- Exact integer formula for $4 \varphi_4(m)$ when $m > 1$ is odd:
$4 \varphi_4(m) = \varphi(m) + (-1)^{\Omega(m)} 2^{\omega(m)}$ if every prime $p \mid m$ satisfies
$p \equiv 3 \pmod 4$, and $4 \varphi_4(m) = \varphi(m)$ otherwise. -/
public theorem four_mul_generalizedTotient_four_of_odd {m : ℕ} (hm1 : 1 < m) (hodd : Odd m) :
    (4 * generalizedTotient 4 m : ℤ) =
      if ∀ p ∈ m.primeFactors, p % 4 = 3 then
        (m.totient : ℤ) + (-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m)
      else
        (m.totient : ℤ) := by
  have hm0 : 0 < m := by omega
  have hcast : (4 * generalizedTotient 4 m : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * (4 * (d / 4 : ℕ) : ℤ) := by
    rw [cast_generalizedTotient_eq_sum_moebius hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hcast]
  have hstep : ∑ d ∈ m.divisors, μ (m / d) * (4 * (d / 4 : ℕ) : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 2 + J(-1 | d)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdodd : Odd d := hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    rw [four_mul_div_four_of_odd hdodd]
  rw [hstep]
  have hsplit : ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 2 + J(-1 | d)) =
      (∑ d ∈ m.divisors, μ (m / d) * (d : ℤ)) - 2 * (∑ d ∈ m.divisors, μ (m / d)) +
        ∑ d ∈ m.divisors, μ (m / d) * J(-1 | d) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hsplit, sum_moebius_mul_self hm0, sum_moebius_div_eq_zero hm1, mul_zero, sub_zero,
    sum_moebius_mul_jacobiSym (-1) hm0.ne']
  split_ifs with h3
  · rw [prod_pow_sub_pow_pred_eq_of_forall_neg_one]
    intro p hp
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rw [jacobiSym_neg_one_eq_ite hpodd]
    have hp3 := h3 p hp
    simp [show p % 4 ≠ 1 by omega]
  · rw [prod_pow_sub_pow_pred_eq_zero_of_exists_one, add_zero]
    push Not at h3
    rcases h3 with ⟨p, hp, hpne3⟩
    have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp1 : p % 4 = 1 := by
      have := Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hpodd)
      omega
    exact ⟨p, hp, by rw [jacobiSym_neg_one_eq_ite hpodd]; simp [hp1]⟩

/-- Explicit formula for $\varphi_4(n)$ for every integer $n > 4$ (Shen–Cai–Hu 2016). -/
public theorem ratCast_generalizedTotient_four_eq {n : ℕ} (hn : 4 < n) :
    (generalizedTotient 4 n : ℚ) =
      if n.factorization 2 ≤ 1 ∧ ∀ p ∈ n.primeFactors, p ≠ 2 → p % 4 = 3 then
        (n.totient : ℚ) / 4 +
          ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - n.factorization 2)) / 4
      else
        (n.totient : ℚ) / 4 := by
  have hn0 : 0 < n := by omega
  set a := n.factorization 2
  obtain ⟨m, hm_not_dvd, hnm⟩ : ∃ m, ¬ 2 ∣ m ∧ n = 2 ^ a * m :=
    ⟨ordCompl[2] n, Nat.not_dvd_ordCompl Nat.prime_two hn0.ne',
      (Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hnm; omega
    · exact h
  have hmodd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hm_not_dvd)
  have hcop2m : (2 ^ a).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.2 hm_not_dvd).pow_left a
  have hpf_iff : (∀ p ∈ n.primeFactors, p ≠ 2 → p % 4 = 3) ↔
      (∀ p ∈ m.primeFactors, p % 4 = 3) := by
    rw [hnm, Nat.primeFactors_mul (pow_ne_zero a (by decide)) hmpos.ne']
    constructor
    · intro h p hp
      have hpne2 : p ≠ 2 := by
        rintro rfl
        exact hm_not_dvd (Nat.dvd_of_mem_primeFactors hp)
      exact h p (Finset.mem_union_right _ hp) hpne2
    · intro h p hp hpne2
      rcases Finset.mem_union.1 hp with hp2 | hpm
      · have : p ∣ 2 ^ a := Nat.dvd_of_mem_primeFactors hp2
        have hp' := Nat.prime_of_mem_primeFactors hp2
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 (hp'.dvd_of_dvd_pow this)
        exact absurd this hpne2
      · exact h p hpm
  rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | ha2
  · have ha_eq : a = 0 := by omega
    have hnm_eq : n = m := by simpa [ha_eq] using hnm
    have hm1 : 1 < m := by omega
    simp only [ha_eq, Nat.zero_le, true_and, hpf_iff, Nat.sub_zero]
    rw [hnm_eq]
    have h4 := four_mul_generalizedTotient_four_of_odd hm1 hmodd
    have h4q := congrArg (fun z : ℤ ↦ (z : ℚ)) h4
    split_ifs at h4q ⊢ <;> push_cast at h4q <;> linarith
  · have hnm_eq : n = 2 * m := by simpa [ha1] using hnm
    have hm1 : 1 < m := by omega
    have hm2 : 2 < m := by
      have := Nat.odd_iff.1 hmodd
      omega
    have hrec := cast_generalizedTotient_mul_prime (e := 4) Nat.prime_two hmpos hm_not_dvd
      (by decide)
    rw [show (4 / 2 : ℕ) = 2 by decide, ← hnm_eq] at hrec
    have h2m := two_mul_generalizedTotient_two_left hm2
    have h4m := four_mul_generalizedTotient_four_of_odd hm1 hmodd
    have htot : n.totient = m.totient := by
      rw [hnm_eq, Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.2 hm_not_dvd)]
      simp
    have hOm : Ω n = 1 + Ω m := by
      rw [hnm_eq]
      simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_two hmpos
    have hom : ω n = 1 + ω m := by
      rw [hnm_eq]
      simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_two (by decide) hmpos
        hm_not_dvd
    have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
    have h2mq := congrArg (fun k : ℕ ↦ (k : ℚ)) h2m
    have h4mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h4m
    simp only [ha1, le_refl, true_and, hpf_iff, hom, Nat.add_sub_cancel_left]
    rw [htot, hOm, pow_add, pow_one]
    split_ifs at h4mq ⊢ <;> push_cast at hrecq h2mq h4mq <;> linarith
  · have hge2 : 2 ≤ a := by omega
    have hnotle : ¬ a ≤ 1 := by omega
    simp only [hnotle, false_and, ↓reduceIte]
    have hstep1 : generalizedTotient 4 n = generalizedTotient 2 (2 ^ (a - 1) * m) := by
      rw [hnm]
      simpa using generalizedTotient_prime_pow_mul (e := 4) Nat.prime_two hge2 hmpos hm_not_dvd
        (by decide)
    have hgt2 : 2 < 2 ^ (a - 1) * m := by
      have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      have : 2 * (2 ^ (a - 1) * m) = n := by
        rw [hnm, ← mul_assoc, ← hpow]
      omega
    have h2 := two_mul_generalizedTotient_two_left hgt2
    have htot : n.totient = 2 * (2 ^ (a - 1) * m).totient := by
      rw [hnm, Nat.totient_mul hcop2m,
        Nat.totient_mul ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not_dvd).pow_left (a - 1)),
        Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime_pow Nat.prime_two (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
      ring
    rw [hstep1, htot]
    have h2q := congrArg (fun k : ℕ ↦ (k : ℚ)) h2
    push_cast at h2q ⊢
    linarith

end PhiFour

section PhiSixAndThree

/-- Exact integer formula for $6 \varphi_6(m)$ when $m > 1$ is coprime to $6$:
$6 \varphi_6(m) = \varphi(m) + 2 (-1)^{\Omega(m)} 2^{\omega(m)}$ if every prime $p \mid m$ satisfies
$p \equiv 5 \pmod 6$, and $6 \varphi_6(m) = \varphi(m)$ otherwise. -/
public theorem six_mul_generalizedTotient_six_of_coprime_six {m : ℕ} (hm1 : 1 < m)
    (hcop : m.Coprime 6) :
    (6 * generalizedTotient 6 m : ℤ) =
      if ∀ p ∈ m.primeFactors, p % 6 = 5 then
        (m.totient : ℤ) + 2 * ((-1 : ℤ) ^ (Ω m) * (2 : ℤ) ^ (ω m))
      else
        (m.totient : ℤ) := by
  have hm0 : 0 < m := by omega
  have hcast : (6 * generalizedTotient 6 m : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * (6 * (d / 6 : ℕ) : ℤ) := by
    rw [cast_generalizedTotient_eq_sum_moebius hm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hcast]
  have hstep : ∑ d ∈ m.divisors, μ (m / d) * (6 * (d / 6 : ℕ) : ℤ) =
      ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 3 + 2 * J(-3 | d)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdcop : d.Coprime 6 := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
    rw [six_mul_div_six_of_coprime_six hdcop]
  rw [hstep]
  have hsplit : ∑ d ∈ m.divisors, μ (m / d) * ((d : ℤ) - 3 + 2 * J(-3 | d)) =
      (∑ d ∈ m.divisors, μ (m / d) * (d : ℤ)) - 3 * (∑ d ∈ m.divisors, μ (m / d)) +
        2 * (∑ d ∈ m.divisors, μ (m / d) * J(-3 | d)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hsplit, sum_moebius_mul_self hm0, sum_moebius_div_eq_zero hm1, mul_zero, sub_zero,
    sum_moebius_mul_jacobiSym (-3) hm0.ne']
  split_ifs with h5
  · rw [prod_pow_sub_pow_pred_eq_of_forall_neg_one]
    intro p hp
    have hpcop : p.Coprime 6 := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    rw [jacobiSym_neg_three_eq_ite hpcop]
    have hp5 := h5 p hp
    simp [show p % 3 ≠ 1 by omega]
  · rw [prod_pow_sub_pow_pred_eq_zero_of_exists_one, mul_zero, add_zero]
    push Not at h5
    rcases h5 with ⟨p, hp, hpne5⟩
    have hpcop : p.Coprime 6 := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hp2 : ¬ 2 ∣ p :=
      Nat.prime_two.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
    have hp3 : ¬ 3 ∣ p :=
      Nat.prime_three.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
    have hp1 : p % 3 = 1 := by omega
    exact ⟨p, hp, by rw [jacobiSym_neg_three_eq_ite hpcop]; simp [hp1]⟩

/-- Exact formula for $\varphi_3(m)$ when $m > 1$ is coprime to $3$:
$\varphi_3(m) = \varphi(m) / 3 + (-1)^{\Omega(m)} 2^{\omega(m) - 1} / 3$ if every prime
$p \mid m$ satisfies $p \equiv 2 \pmod 3$, and $\varphi_3(m) = \varphi(m) / 3$ otherwise. -/
public theorem ratCast_generalizedTotient_three_of_coprime_three {m : ℕ} (hm1 : 1 < m)
    (hcop3 : m.Coprime 3) :
    (generalizedTotient 3 m : ℚ) =
      if ∀ p ∈ m.primeFactors, p % 3 = 2 then
        (m.totient : ℚ) / 3 + ((-1 : ℚ) ^ (Ω m) * (2 : ℚ) ^ (ω m - 1)) / 3
      else
        (m.totient : ℚ) / 3 := by
  have hm0 : 0 < m := by omega
  set a := m.factorization 2
  obtain ⟨u, hu_not_dvd, hmu⟩ : ∃ u, ¬ 2 ∣ u ∧ m = 2 ^ a * u :=
    ⟨ordCompl[2] m, Nat.not_dvd_ordCompl Nat.prime_two hm0.ne',
      (Nat.ordProj_mul_ordCompl_eq_self m 2).symm⟩
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at hmu; omega
    · exact h
  have hucop6 : u.Coprime 6 := by
    have hucop2 : u.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.2 hu_not_dvd).symm
    have hucop3 : u.Coprime 3 := hcop3.coprime_dvd_left ⟨2 ^ a, by rw [mul_comm, hmu]⟩
    exact hucop2.mul_right hucop3
  have hodd_formula : ∀ {w : ℕ}, 1 < w → w.Coprime 6 →
      (6 * generalizedTotient 3 w : ℤ) =
        if ∀ p ∈ w.primeFactors, p % 3 = 2 then
          2 * (w.totient : ℤ) + (-1 : ℤ) ^ (Ω w) * (2 : ℤ) ^ (ω w)
        else
          2 * (w.totient : ℤ) := by
    intro w hw1 hwcop
    have hw0 : 0 < w := by omega
    have hcast : (6 * generalizedTotient 3 w : ℤ) =
        ∑ d ∈ w.divisors, μ (w / d) * (6 * (d / 3 : ℕ) : ℤ) := by
      rw [cast_generalizedTotient_eq_sum_moebius hw0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hcast]
    have hstep : ∑ d ∈ w.divisors, μ (w / d) * (6 * (d / 3 : ℕ) : ℤ) =
        ∑ d ∈ w.divisors, μ (w / d) * (2 * (d : ℤ) - 3 + J(-3 | d)) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdcop : d.Coprime 6 := hwcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
      have hJ := jacobiSym_neg_three_eq_ite hdcop
      have hd3 : ¬ 3 ∣ d :=
        Nat.prime_three.coprime_iff_not_dvd.1 (hdcop.coprime_dvd_right (by decide)).symm
      have hdiv : 3 * (d / 3) + d % 3 = d := Nat.div_add_mod d 3
      have hmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rw [hJ]
      rcases hmod with h | h <;> simp [h] <;> omega
    rw [hstep]
    have hsplit : ∑ d ∈ w.divisors, μ (w / d) * (2 * (d : ℤ) - 3 + J(-3 | d)) =
        2 * (∑ d ∈ w.divisors, μ (w / d) * (d : ℤ)) - 3 * (∑ d ∈ w.divisors, μ (w / d)) +
          ∑ d ∈ w.divisors, μ (w / d) * J(-3 | d) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsplit, sum_moebius_mul_self hw0, sum_moebius_div_eq_zero hw1, mul_zero, sub_zero,
      sum_moebius_mul_jacobiSym (-3) hw0.ne']
    split_ifs with h2
    · rw [prod_pow_sub_pow_pred_eq_of_forall_neg_one]
      intro p hp
      have hpcop : p.Coprime 6 := hwcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      rw [jacobiSym_neg_three_eq_ite hpcop]
      have hp2 := h2 p hp
      simp [show p % 3 ≠ 1 by omega]
    · rw [prod_pow_sub_pow_pred_eq_zero_of_exists_one, add_zero]
      push Not at h2
      rcases h2 with ⟨p, hp, hpne2⟩
      have hpcop : p.Coprime 6 := hwcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      have hp3 : ¬ 3 ∣ p :=
        Nat.prime_three.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
      have hp1 : p % 3 = 1 := by omega
      exact ⟨p, hp, by rw [jacobiSym_neg_three_eq_ite hpcop]; simp [hp1]⟩
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · have hmu_eq : m = u := by simpa [ha0] using hmu
    rw [hmu_eq] at hm1 ⊢
    have h6 := hodd_formula hm1 hucop6
    have h6q := congrArg (fun z : ℤ ↦ (z : ℚ)) h6
    have hompos : 1 ≤ ω u := by
      have : 0 < ω u := cardDistinctFactors_pos.2 hm1
      omega
    have hpow : (2 : ℚ) ^ (ω u) = 2 * (2 : ℚ) ^ (ω u - 1) := by
      conv_lhs => rw [show ω u = (ω u - 1) + 1 by omega, pow_add, pow_one, mul_comm]
    split_ifs at h6q ⊢ <;> push_cast at h6q
    · rw [hpow] at h6q; linarith
    · linarith
  · have hcop2u : (2 ^ a).Coprime u :=
      (Nat.prime_two.coprime_iff_not_dvd.2 hu_not_dvd).pow_left a
    have hsum_red : (generalizedTotient 3 m : ℤ) =
        ∑ d ∈ u.divisors,
          μ (u / d) * (((2 ^ a * d / 3 : ℕ) : ℤ) - ((2 ^ (a - 1) * d / 3 : ℕ) : ℤ)) := by
      rw [cast_generalizedTotient_eq_sum_moebius hm0, hmu,
        sum_divisors_mul_of_coprime hcop2u, Nat.divisors_prime_pow Nat.prime_two]
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
      obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel, Finset.sum_range_succ]
      have hzero : ∀ i ∈ Finset.range k,
          ∑ d ∈ u.divisors, μ (2 ^ (k + 1) * u / (2 ^ i * d)) * ((2 ^ i * d / 3 : ℕ) : ℤ) = 0 := by
        intro i hi
        have hik : i < k := Finset.mem_range.1 hi
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hd
        have hpow : 2 ^ i ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.mul_div_mul_comm hpow hd_dvd, Nat.pow_div (by omega) (by decide)]
        have hsq : ¬ Squarefree (2 ^ (k + 1 - i) * (u / d)) := by
          intro hsf
          have hsf2 : Squarefree (2 ^ (k + 1 - i)) := hsf.squarefree_of_dvd (dvd_mul_right _ _)
          rw [Nat.squarefree_pow_iff (by decide) (by omega)] at hsf2
          omega
        simp [moebius_eq_zero_of_not_squarefree hsq]
      rw [Finset.sum_eq_zero hzero, zero_add, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hd
      have hpow1 : 2 ^ k ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hcop_div : Nat.Coprime 2 (u / d) :=
        (Nat.prime_two.coprime_iff_not_dvd.2 hu_not_dvd).coprime_dvd_right
          (Nat.div_dvd_of_dvd hd_dvd)
      rw [Nat.mul_div_mul_left u d (pow_pos (by decide : 0 < 2) (k + 1)),
        Nat.mul_div_mul_comm hpow1 hd_dvd, Nat.pow_div (by omega) (by decide),
        show k + 1 - k = 1 by omega, pow_one,
        isMultiplicative_moebius.map_mul_of_coprime hcop_div,
        moebius_apply_prime Nat.prime_two]
      ring
    have hterm_id : ∀ d ∈ u.divisors,
        3 * (((2 ^ a * d / 3 : ℕ) : ℤ) - ((2 ^ (a - 1) * d / 3 : ℕ) : ℤ)) =
          (2 ^ (a - 1) : ℤ) * (d : ℤ) + (-1 : ℤ) ^ a * J(-3 | d) := by
      intro d hd
      have hdcop : d.Coprime 6 := hucop6.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
      have hd3 : ¬ 3 ∣ d :=
        Nat.prime_three.coprime_iff_not_dvd.1 (hdcop.coprime_dvd_right (by decide)).symm
      rw [jacobiSym_neg_three_eq_ite hdcop]
      have hpow_rel : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      have hdiv1 : 3 * (2 ^ a * d / 3) + (2 ^ a * d) % 3 = 2 ^ a * d := Nat.div_add_mod _ 3
      have hdiv2 : 3 * (2 ^ (a - 1) * d / 3) + (2 ^ (a - 1) * d) % 3 = 2 ^ (a - 1) * d :=
        Nat.div_add_mod _ 3
      have h2pow_mod : ∀ k : ℕ, 2 ^ k % 3 = if Even k then 1 else 2 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          by_cases hk : Even k
          · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
            simp [hk, hnot]
          · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
            simp [hk, hev]
      have hmod1 : (2 ^ a * d) % 3 = ((2 ^ a % 3) * (d % 3)) % 3 := Nat.mul_mod _ _ 3
      have hmod2 : (2 ^ (a - 1) * d) % 3 = ((2 ^ (a - 1) % 3) * (d % 3)) % 3 := Nat.mul_mod _ _ 3
      rw [h2pow_mod a] at hmod1
      rw [h2pow_mod (a - 1)] at hmod2
      have hdmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
      have hpar : Even a ↔ ¬ Even (a - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
        rw [hk]
        simp [Nat.even_add_one]
      have hdiv1z : (3 : ℤ) * ((2 ^ a * d / 3 : ℕ) : ℤ) + (((2 ^ a * d) % 3 : ℕ) : ℤ) =
          2 * (2 ^ (a - 1) : ℤ) * (d : ℤ) := by
        have h : 3 * (2 ^ a * d / 3) + (2 ^ a * d) % 3 = 2 * 2 ^ (a - 1) * d := by
          rw [hdiv1, hpow_rel]
        exact_mod_cast h
      have hdiv2z : (3 : ℤ) * ((2 ^ (a - 1) * d / 3 : ℕ) : ℤ) +
          (((2 ^ (a - 1) * d) % 3 : ℕ) : ℤ) = (2 ^ (a - 1) : ℤ) * (d : ℤ) := by
        exact_mod_cast hdiv2
      by_cases haev : Even a
      · have hnot : ¬ Even (a - 1) := hpar.1 haev
        rw [haev.neg_one_pow]
        simp only [haev, ↓reduceIte, hnot] at hmod1 hmod2
        rcases hdmod with h | h
        · have hm1 : (2 ^ a * d) % 3 = 1 := by rw [hmod1, h]
          have hm2 : (2 ^ (a - 1) * d) % 3 = 2 := by rw [hmod2, h]
          simp only [h, ↓reduceIte, one_mul, hm1, hm2, Nat.cast_one, Nat.cast_ofNat]
            at hdiv1z hdiv2z ⊢
          linarith
        · have hm1 : (2 ^ a * d) % 3 = 2 := by rw [hmod1, h]
          have hm2 : (2 ^ (a - 1) * d) % 3 = 1 := by rw [hmod2, h]
          simp only [h, OfNat.ofNat_ne_one, ↓reduceIte, mul_neg, mul_one, hm1, hm2,
            Nat.cast_one, Nat.cast_ofNat] at hdiv1z hdiv2z ⊢
          linarith
      · have hev : Even (a - 1) := not_not.1 (mt hpar.2 haev)
        have haodd : Odd a := Nat.not_even_iff_odd.1 haev
        rw [haodd.neg_one_pow]
        simp only [haev, ↓reduceIte, hev] at hmod1 hmod2
        rcases hdmod with h | h
        · have hm1 : (2 ^ a * d) % 3 = 2 := by rw [hmod1, h]
          have hm2 : (2 ^ (a - 1) * d) % 3 = 1 := by rw [hmod2, h]
          simp only [h, ↓reduceIte, neg_mul, one_mul, hm1, hm2, Nat.cast_one, Nat.cast_ofNat]
            at hdiv1z hdiv2z ⊢
          linarith
        · have hm1 : (2 ^ a * d) % 3 = 1 := by rw [hmod1, h]
          have hm2 : (2 ^ (a - 1) * d) % 3 = 2 := by rw [hmod2, h]
          simp only [h, OfNat.ofNat_ne_one, ↓reduceIte, mul_neg, mul_one, neg_neg, hm1, hm2,
            Nat.cast_one, Nat.cast_ofNat] at hdiv1z hdiv2z ⊢
          linarith
    have h3m : (3 * generalizedTotient 3 m : ℤ) =
        (2 ^ (a - 1) : ℤ) * (u.totient : ℤ) +
          (-1 : ℤ) ^ a * ∑ d ∈ u.divisors, μ (u / d) * J(-3 | d) := by
      calc (3 * generalizedTotient 3 m : ℤ)
          = ∑ d ∈ u.divisors,
              μ (u / d) * (3 * (((2 ^ a * d / 3 : ℕ) : ℤ) - ((2 ^ (a - 1) * d / 3 : ℕ) : ℤ))) := by
            rw [hsum_red, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
        _ = ∑ d ∈ u.divisors,
              μ (u / d) * ((2 ^ (a - 1) : ℤ) * (d : ℤ) + (-1 : ℤ) ^ a * J(-3 | d)) := by
            refine Finset.sum_congr rfl fun d hd ↦ by rw [hterm_id d hd]
        _ = (2 ^ (a - 1) : ℤ) * (∑ d ∈ u.divisors, μ (u / d) * (d : ℤ)) +
              (-1 : ℤ) ^ a * (∑ d ∈ u.divisors, μ (u / d) * J(-3 | d)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
        _ = (2 ^ (a - 1) : ℤ) * (u.totient : ℤ) +
              (-1 : ℤ) ^ a * ∑ d ∈ u.divisors, μ (u / d) * J(-3 | d) := by
            rw [sum_moebius_mul_self hupos]
    rw [sum_moebius_mul_jacobiSym (-3) hupos.ne'] at h3m
    have htot_eq : (m.totient : ℤ) = (2 ^ (a - 1) : ℤ) * (u.totient : ℤ) := by
      rw [hmu, Nat.totient_mul hcop2u, Nat.totient_prime_pow Nat.prime_two hapos]
      push_cast
      ring
    have hpf_iff : (∀ p ∈ m.primeFactors, p % 3 = 2) ↔ (∀ p ∈ u.primeFactors, p % 3 = 2) := by
      rw [hmu, Nat.primeFactors_mul (pow_ne_zero a (by decide)) hupos.ne',
        Nat.primeFactors_pow 2 hapos.ne', Nat.prime_two.primeFactors]
      simp
    have hOm : Ω m = a + Ω u := by
      rw [hmu]; exact cardFactors_prime_pow_mul Nat.prime_two hupos
    have hom : ω m = 1 + ω u := by
      rw [hmu]; exact cardDistinctFactors_prime_pow_mul Nat.prime_two hapos hupos hu_not_dvd
    simp only [hpf_iff, hOm, hom, Nat.add_sub_cancel_left]
    split_ifs with h2
    · have hprod : ∏ p ∈ u.primeFactors,
          (J(-3 | p) ^ (u.factorization p) - J(-3 | p) ^ (u.factorization p - 1)) =
            (-1 : ℤ) ^ (Ω u) * (2 : ℤ) ^ (ω u) := by
        rw [prod_pow_sub_pow_pred_eq_of_forall_neg_one]
        intro p hp
        have hpcop : p.Coprime 6 := hucop6.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
        rw [jacobiSym_neg_three_eq_ite hpcop]
        have hp2 := h2 p hp
        simp [show p % 3 ≠ 1 by omega]
      rw [hprod, ← htot_eq] at h3m
      have h3mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h3m
      push_cast at h3mq ⊢
      rw [pow_add]
      linarith
    · have hprod : ∏ p ∈ u.primeFactors,
          (J(-3 | p) ^ (u.factorization p) - J(-3 | p) ^ (u.factorization p - 1)) = 0 := by
        rw [prod_pow_sub_pow_pred_eq_zero_of_exists_one]
        push Not at h2
        rcases h2 with ⟨p, hp, hpne2⟩
        have hpcop : p.Coprime 6 := hucop6.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
        have hp3 : ¬ 3 ∣ p :=
          Nat.prime_three.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
        have hp1 : p % 3 = 1 := by omega
        exact ⟨p, hp, by rw [jacobiSym_neg_three_eq_ite hpcop]; simp [hp1]⟩
      rw [hprod, mul_zero, add_zero, ← htot_eq] at h3m
      have h3mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h3m
      push_cast at h3mq ⊢
      linarith

/-- Explicit formula for $\varphi_3(n)$ for every integer $n > 3$ (Cai–Shen–Hu 2013). -/
public theorem ratCast_generalizedTotient_three_eq {n : ℕ} (hn : 3 < n) :
    (generalizedTotient 3 n : ℚ) =
      if n.factorization 3 ≤ 1 ∧ ∀ p ∈ n.primeFactors, p ≠ 3 → p % 3 = 2 then
        (n.totient : ℚ) / 3 +
          ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - n.factorization 3 - 1)) / 3
      else
        (n.totient : ℚ) / 3 := by
  have hn0 : 0 < n := by omega
  set a := n.factorization 3
  obtain ⟨m, hm_not_dvd, hnm⟩ : ∃ m, ¬ 3 ∣ m ∧ n = 3 ^ a * m :=
    ⟨ordCompl[3] n, Nat.not_dvd_ordCompl Nat.prime_three hn0.ne',
      (Nat.ordProj_mul_ordCompl_eq_self n 3).symm⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hnm; omega
    · exact h
  have hmcop3 : m.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.2 hm_not_dvd).symm
  have hcop3m : (3 ^ a).Coprime m :=
    (Nat.prime_three.coprime_iff_not_dvd.2 hm_not_dvd).pow_left a
  have hpf_iff : (∀ p ∈ n.primeFactors, p ≠ 3 → p % 3 = 2) ↔
      (∀ p ∈ m.primeFactors, p % 3 = 2) := by
    rw [hnm, Nat.primeFactors_mul (pow_ne_zero a (by decide)) hmpos.ne']
    constructor
    · intro h p hp
      have hpne3 : p ≠ 3 := by
        rintro rfl
        exact hm_not_dvd (Nat.dvd_of_mem_primeFactors hp)
      exact h p (Finset.mem_union_right _ hp) hpne3
    · intro h p hp hpne3
      rcases Finset.mem_union.1 hp with hp3 | hpm
      · have : p ∣ 3 ^ a := Nat.dvd_of_mem_primeFactors hp3
        have hp' := Nat.prime_of_mem_primeFactors hp3
        have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).1 (hp'.dvd_of_dvd_pow this)
        exact absurd this hpne3
      · exact h p hpm
  rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | ha2
  · have ha_eq : a = 0 := by omega
    have hnm_eq : n = m := by simpa [ha_eq] using hnm
    have hm1 : 1 < m := by omega
    simp only [ha_eq, Nat.zero_le, true_and, hpf_iff, Nat.sub_zero]
    rw [hnm_eq]
    exact ratCast_generalizedTotient_three_of_coprime_three hm1 hmcop3
  · have hnm_eq : n = 3 * m := by simpa [ha1] using hnm
    have hm1 : 1 < m := by omega
    have hrec := cast_generalizedTotient_mul_prime (e := 3) Nat.prime_three hmpos hm_not_dvd
      (by decide)
    rw [show (3 / 3 : ℕ) = 1 by decide, generalizedTotient_one_left, ← hnm_eq] at hrec
    have h3m := ratCast_generalizedTotient_three_of_coprime_three hm1 hmcop3
    have htot : n.totient = 2 * m.totient := by
      rw [hnm_eq, Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.2 hm_not_dvd),
        Nat.totient_prime Nat.prime_three]
    have hOm : Ω n = 1 + Ω m := by
      rw [hnm_eq]; simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_three hmpos
    have hom : ω n = 1 + ω m := by
      rw [hnm_eq]
      simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_three (by decide) hmpos
        hm_not_dvd
    have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
    simp only [ha1, le_refl, true_and, hpf_iff, hom, Nat.add_sub_cancel_left]
    rw [htot, hOm, pow_add, pow_one]
    push_cast at hrecq ⊢
    split_ifs at h3m ⊢ <;> linarith
  · have hge2 : 2 ≤ a := by omega
    have hnotle : ¬ a ≤ 1 := by omega
    simp only [hnotle, false_and, ↓reduceIte]
    have hstep1 : generalizedTotient 3 n = (3 ^ (a - 1) * m).totient := by
      rw [hnm]
      have h := generalizedTotient_prime_pow_mul (e := 3) Nat.prime_three hge2 hmpos hm_not_dvd
        (by decide)
      simpa using h
    have htot : n.totient = 3 * (3 ^ (a - 1) * m).totient := by
      rw [hnm, Nat.totient_mul hcop3m,
        Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not_dvd).pow_left (a - 1)),
        Nat.totient_prime_pow Nat.prime_three (by omega),
        Nat.totient_prime_pow Nat.prime_three (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
      ring
    rw [hstep1, htot]
    push_cast
    ring

/-- Explicit formula for $\varphi_6(n)$ for every integer $n > 6$ (Shen–Cai–Hu 2016). -/
public theorem ratCast_generalizedTotient_six_eq {n : ℕ} (hn : 6 < n) :
    (generalizedTotient 6 n : ℚ) =
      if n.factorization 3 ≤ 1 ∧ ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5 then
        if n.factorization 2 = 0 then
          (n.totient : ℚ) / 6 +
            ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n + 1 - n.factorization 3)) / 6
        else if n.factorization 2 = 1 then
          (n.totient : ℚ) / 6 +
            ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - 1 - n.factorization 3)) / 6
        else
          (n.totient : ℚ) / 6 -
            ((-1 : ℚ) ^ (Ω n) * (2 : ℚ) ^ (ω n - n.factorization 3)) / 6
      else
        (n.totient : ℚ) / 6 := by
  have hn0 : 0 < n := by omega
  set a := n.factorization 2
  set b := n.factorization 3
  obtain ⟨n', hn'_not2, hnn'⟩ : ∃ n', ¬ 2 ∣ n' ∧ n = 2 ^ a * n' :=
    ⟨ordCompl[2] n, Nat.not_dvd_ordCompl Nat.prime_two hn0.ne',
      (Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩
  have hn'pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with rfl | h
    · simp at hnn'; omega
    · exact h
  have hb_eq : n'.factorization 3 = b := by
    have h := @Nat.factorization_mul (2 ^ a) n' (pow_ne_zero a (by decide)) hn'pos.ne'
    have h3 := congrArg (fun f : ℕ →₀ ℕ ↦ f 3) h
    simp only [← hnn', FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul] at h3
    have h23 : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    simp only [h23, mul_zero, zero_add] at h3
    exact h3.symm
  obtain ⟨m, hm_not3, hn'm⟩ : ∃ m, ¬ 3 ∣ m ∧ n' = 3 ^ b * m := by
    rw [← hb_eq]
    exact ⟨ordCompl[3] n', Nat.not_dvd_ordCompl Nat.prime_three hn'pos.ne',
      (Nat.ordProj_mul_ordCompl_eq_self n' 3).symm⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hn'm; omega
    · exact h
  have hm_not2 : ¬ 2 ∣ m :=
    fun h ↦ hn'_not2 (dvd_trans h (dvd_mul_left m (3 ^ b)) |> fun hd ↦ hn'm ▸ hd)
  have hmcop6 : m.Coprime 6 :=
    ((Nat.prime_two.coprime_iff_not_dvd.2 hm_not2).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).symm)
  have hnm : n = 2 ^ a * (3 ^ b * m) := by rw [hnn', hn'm]
  have hpf_iff : (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p % 6 = 5) ↔
      (∀ p ∈ m.primeFactors, p % 6 = 5) := by
    constructor
    · intro h p hp
      have hp2 : p ≠ 2 := by rintro rfl; exact hm_not2 (Nat.dvd_of_mem_primeFactors hp)
      have hp3 : p ≠ 3 := by rintro rfl; exact hm_not3 (Nat.dvd_of_mem_primeFactors hp)
      have hpm : p ∈ n.primeFactors := by
        rw [hnm, Nat.primeFactors_mul (pow_ne_zero a (by decide))
            (mul_ne_zero (pow_ne_zero b (by decide)) hmpos.ne'),
          Nat.primeFactors_mul (pow_ne_zero b (by decide)) hmpos.ne']
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
      exact h p hpm hp2 hp3
    · intro h p hp hp2 hp3
      have hpr := Nat.prime_of_mem_primeFactors hp
      rw [hnm, Nat.primeFactors_mul (pow_ne_zero a (by decide))
          (mul_ne_zero (pow_ne_zero b (by decide)) hmpos.ne'),
        Nat.primeFactors_mul (pow_ne_zero b (by decide)) hmpos.ne'] at hp
      rcases Finset.mem_union.1 hp with h2 | h3m
      · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1
          (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h2))
        exact absurd this hp2
      · rcases Finset.mem_union.1 h3m with h3 | hm
        · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1
            (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h3))
          exact absurd this hp3
        · exact h p hm
  have hpf5_iff_2 : (∀ p ∈ m.primeFactors, p % 6 = 5) ↔ (∀ p ∈ m.primeFactors, p % 3 = 2) := by
    refine forall₂_congr fun p hp ↦ ?_
    have hpcop : p.Coprime 6 := hmcop6.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hp2 : ¬ 2 ∣ p :=
      Nat.prime_two.coprime_iff_not_dvd.1 (hpcop.coprime_dvd_right (by decide)).symm
    omega
  rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | ha2
  · have ha_eq : a = 0 := by omega
    have hne : n = 3 ^ b * m := by simpa [ha_eq] using hnm
    simp only [hpf_iff, ha_eq, ↓reduceIte]
    rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2
    · have hb_eq' : b = 0 := by omega
      have hnm_eq : n = m := by simpa [hb_eq'] using hne
      have hm1 : 1 < m := by omega
      have h6 := six_mul_generalizedTotient_six_of_coprime_six hm1 hmcop6
      have h6q := congrArg (fun z : ℤ ↦ (z : ℚ)) h6
      simp only [hb_eq', Nat.zero_le, true_and, Nat.sub_zero, hnm_eq]
      split_ifs at h6q ⊢ <;> push_cast at h6q ⊢
      · rw [pow_succ]; linarith
      · linarith
    · have hnm_eq : n = 3 * m := by simpa [hb1] using hne
      have hm2 : 2 < m := by
        have : 3 * m > 6 := by omega
        omega
      have hm1 : 1 < m := by omega
      have hrec := cast_generalizedTotient_mul_prime (e := 6) Nat.prime_three hmpos hm_not3
        (by decide)
      rw [show (6 / 3 : ℕ) = 2 by decide, ← hnm_eq] at hrec
      have h2m := two_mul_generalizedTotient_two_left hm2
      have h6m := six_mul_generalizedTotient_six_of_coprime_six hm1 hmcop6
      have htot : n.totient = 2 * m.totient := by
        rw [hnm_eq, Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.2 hm_not3),
          Nat.totient_prime Nat.prime_three]
      have hOm : Ω n = 1 + Ω m := by
        rw [hnm_eq]; simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_three hmpos
      have hom : ω n = 1 + ω m := by
        rw [hnm_eq]
        simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_three (by decide) hmpos
          hm_not3
      have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
      have h2mq := congrArg (fun k : ℕ ↦ (k : ℚ)) h2m
      have h6mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h6m
      simp only [hb1, le_refl, true_and, hom, Nat.add_sub_cancel]
      rw [htot, hOm, pow_add, pow_one]
      split_ifs at h6mq ⊢ <;> push_cast at hrecq h2mq h6mq ⊢
      · rw [show 1 + ω m = ω m + 1 by omega, pow_succ]; linarith
      · linarith
    · have hnotle : ¬ b ≤ 1 := by omega
      simp only [hnotle, false_and, ↓reduceIte]
      have hstep : generalizedTotient 6 n = generalizedTotient 2 (3 ^ (b - 1) * m) := by
        rw [hne]
        simpa using generalizedTotient_prime_pow_mul (e := 6) Nat.prime_three (by omega) hmpos
          hm_not3 (by decide)
      have hgt2 : 2 < 3 ^ (b - 1) * m := by
        have hpow : 3 ^ b = 3 * 3 ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
        have : 3 * (3 ^ (b - 1) * m) = n := by
          rw [hne, ← mul_assoc, ← hpow]
        omega
      have h2 := two_mul_generalizedTotient_two_left hgt2
      have htot : n.totient = 3 * (3 ^ (b - 1) * m).totient := by
        rw [hne,
          Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).pow_left b),
          Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).pow_left (b - 1)),
          Nat.totient_prime_pow Nat.prime_three (by omega),
          Nat.totient_prime_pow Nat.prime_three (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
        rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
        ring
      rw [hstep, htot]
      have h2q := congrArg (fun k : ℕ ↦ (k : ℚ)) h2
      push_cast at h2q ⊢
      linarith
  · have hnn'_eq : n = 2 * n' := by simpa [ha1] using hnn'
    have hn'3 : 3 < n' := by omega
    have hrec := cast_generalizedTotient_mul_prime (e := 6) Nat.prime_two hn'pos hn'_not2
      (by decide)
    rw [show (6 / 2 : ℕ) = 3 by decide, ← hnn'_eq] at hrec
    have h3n' := ratCast_generalizedTotient_three_eq hn'3
    simp only [hpf_iff, ha1, one_ne_zero, ↓reduceIte]
    have htot : n.totient = n'.totient := by
      rw [hnn'_eq, Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.2 hn'_not2)]
      simp
    have hOm : Ω n = 1 + Ω n' := by
      rw [hnn'_eq]; simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_two hn'pos
    have hom : ω n = 1 + ω n' := by
      rw [hnn'_eq]
      simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_two (by decide) hn'pos
        hn'_not2
    have hpf3_iff : (∀ p ∈ n'.primeFactors, p ≠ 3 → p % 3 = 2) ↔
        (∀ p ∈ m.primeFactors, p % 6 = 5) := by
      rw [hpf5_iff_2, hn'm, Nat.primeFactors_mul (pow_ne_zero b (by decide)) hmpos.ne']
      constructor
      · intro h p hp
        have hp3 : p ≠ 3 := by rintro rfl; exact hm_not3 (Nat.dvd_of_mem_primeFactors hp)
        exact h p (Finset.mem_union_right _ hp) hp3
      · intro h p hp hp3
        rcases Finset.mem_union.1 hp with h3 | hm
        · have hpr := Nat.prime_of_mem_primeFactors h3
          have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1
            (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h3))
          exact absurd this hp3
        · exact h p hm
    simp only [hb_eq, hpf3_iff] at h3n'
    rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2
    · have hb_eq' : b = 0 := by omega
      have hn'm_eq : n' = m := by simpa [hb_eq'] using hn'm
      have hm1 : 1 < m := by omega
      have h6m := six_mul_generalizedTotient_six_of_coprime_six hm1 hmcop6
      have h6mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h6m
      have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
      simp only [hb_eq', Nat.zero_le, true_and, Nat.sub_zero, hom, Nat.add_sub_cancel_left]
        at h3n' ⊢
      rw [hn'm_eq] at hrecq h3n' htot hOm ⊢
      have hompos : 1 ≤ ω m := by
        have : 0 < ω m := cardDistinctFactors_pos.2 hm1
        omega
      have hpow : (2 : ℚ) ^ (ω m) = 2 * (2 : ℚ) ^ (ω m - 1) := by
        conv_lhs => rw [show ω m = (ω m - 1) + 1 by omega, pow_add, pow_one, mul_comm]
      rw [htot, hOm, pow_add, pow_one]
      split_ifs at h3n' h6mq ⊢ <;> push_cast at hrecq h6mq ⊢
      · rw [hpow] at h6mq ⊢; linarith
      · linarith
    · have hn'm_eq : n' = 3 * m := by simpa [hb1] using hn'm
      have hm1 : 1 < m := by
        have : 3 * m > 3 := by omega
        omega
      have hrec' := cast_generalizedTotient_mul_prime (e := 6) Nat.prime_three hmpos hm_not3
        (by decide)
      rw [show (6 / 3 : ℕ) = 2 by decide, ← hn'm_eq] at hrec'
      have hm2 : 2 < m := by
        have hodd : Odd m := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hm_not2)
        have := Nat.odd_iff.1 hodd
        omega
      have h2m := two_mul_generalizedTotient_two_left hm2
      have h6m := six_mul_generalizedTotient_six_of_coprime_six hm1 hmcop6
      have htot' : n'.totient = 2 * m.totient := by
        rw [hn'm_eq, Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.2 hm_not3),
          Nat.totient_prime Nat.prime_three]
      have hOm' : Ω n' = 1 + Ω m := by
        rw [hn'm_eq]; simpa using cardFactors_prime_pow_mul (a := 1) Nat.prime_three hmpos
      have hom' : ω n' = 1 + ω m := by
        rw [hn'm_eq]
        simpa using cardDistinctFactors_prime_pow_mul (a := 1) Nat.prime_three (by decide) hmpos
          hm_not3
      have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
      have hrec'q := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec'
      have h2mq := congrArg (fun k : ℕ ↦ (k : ℚ)) h2m
      have h6mq := congrArg (fun z : ℤ ↦ (z : ℚ)) h6m
      simp only [hb1, le_refl, true_and, hom, hom', Nat.add_sub_cancel_left] at h3n' ⊢
      have hompos : 1 ≤ ω m := by
        have : 0 < ω m := cardDistinctFactors_pos.2 hm1
        omega
      have hpow : (2 : ℚ) ^ (ω m) = 2 * (2 : ℚ) ^ (ω m - 1) := by
        conv_lhs => rw [show ω m = (ω m - 1) + 1 by omega, pow_add, pow_one, mul_comm]
      rw [htot, htot', hOm, hOm', pow_add, pow_add, pow_one]
      rw [htot', hOm', pow_add, pow_one] at h3n'
      split_ifs at h3n' h6mq ⊢ <;> push_cast at hrecq hrec'q h2mq h6mq h3n' ⊢
      · rw [hpow] at h6mq ⊢; linarith
      · linarith
    · have hnotle : ¬ b ≤ 1 := by omega
      simp only [hnotle, false_and, ↓reduceIte] at h3n' ⊢
      have hstep : generalizedTotient 6 n' = generalizedTotient 2 (3 ^ (b - 1) * m) := by
        rw [hn'm]
        simpa using generalizedTotient_prime_pow_mul (e := 6) Nat.prime_three (by omega) hmpos
          hm_not3 (by decide)
      have hgt2 : 2 < 3 ^ (b - 1) * m := by
        have hpow : 3 ^ b = 3 * 3 ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
        have : 3 * (3 ^ (b - 1) * m) = n' := by
          rw [hn'm, ← mul_assoc, ← hpow]
        have : 9 ≤ 3 ^ b := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 := two_mul_generalizedTotient_two_left hgt2
      have htot' : n'.totient = 3 * (3 ^ (b - 1) * m).totient := by
        rw [hn'm,
          Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).pow_left b),
          Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.2 hm_not3).pow_left (b - 1)),
          Nat.totient_prime_pow Nat.prime_three (by omega),
          Nat.totient_prime_pow Nat.prime_three (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
        rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
        ring
      have hrecq := congrArg (fun z : ℤ ↦ (z : ℚ)) hrec
      have h2q := congrArg (fun k : ℕ ↦ (k : ℚ)) h2
      rw [hstep] at hrecq
      rw [htot', Nat.cast_mul, Nat.cast_ofNat] at h3n'
      rw [htot, htot']
      push_cast at hrecq h2q ⊢
      linarith
  · have hge2 : 2 ≤ a := by omega
    have hne0 : a ≠ 0 := by omega
    have hne1 : a ≠ 1 := by omega
    simp only [hpf_iff, hne0, hne1, ↓reduceIte]
    set n₁ := 2 ^ (a - 1) * n'
    have hstep : generalizedTotient 6 n = generalizedTotient 3 n₁ := by
      rw [hnn']
      simpa [n₁] using generalizedTotient_prime_pow_mul (e := 6) Nat.prime_two hge2 hn'pos
        hn'_not2 (by decide)
    have hn₁3 : 3 < n₁ := by
      have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      have : 2 * n₁ = n := by
        rw [hnn', ← mul_assoc, ← hpow]
      omega
    have h3 := ratCast_generalizedTotient_three_eq hn₁3
    have hcop2n' : (2 ^ a).Coprime n' :=
      (Nat.prime_two.coprime_iff_not_dvd.2 hn'_not2).pow_left a
    have hcop2n'1 : (2 ^ (a - 1)).Coprime n' :=
      (Nat.prime_two.coprime_iff_not_dvd.2 hn'_not2).pow_left (a - 1)
    have hfac3 : n₁.factorization 3 = b := by
      have h := @Nat.factorization_mul (2 ^ (a - 1)) n' (pow_ne_zero (a - 1) (by decide)) hn'pos.ne'
      have h3f := congrArg (fun f : ℕ →₀ ℕ ↦ f 3) h
      simp only [FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, hb_eq] at h3f
      have h23 : (2 : ℕ).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      simpa [n₁, h23] using h3f
    have hpf3_iff : (∀ p ∈ n₁.primeFactors, p ≠ 3 → p % 3 = 2) ↔
        (∀ p ∈ m.primeFactors, p % 6 = 5) := by
      rw [hpf5_iff_2, show n₁ = 2 ^ (a - 1) * (3 ^ b * m) by simp [n₁, hn'm],
        Nat.primeFactors_mul (pow_ne_zero (a - 1) (by decide))
          (mul_ne_zero (pow_ne_zero b (by decide)) hmpos.ne'),
        Nat.primeFactors_mul (pow_ne_zero b (by decide)) hmpos.ne',
        Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors]
      constructor
      · intro h p hp
        have hp3 : p ≠ 3 := by rintro rfl; exact hm_not3 (Nat.dvd_of_mem_primeFactors hp)
        exact h p (Finset.mem_union_right _ (Finset.mem_union_right _ hp)) hp3
      · intro h p hp hp3
        rcases Finset.mem_union.1 hp with h2 | h3m
        · have : p = 2 := Finset.mem_singleton.1 h2
          subst this; decide
        · rcases Finset.mem_union.1 h3m with h3 | hm
          · have hpr := Nat.prime_of_mem_primeFactors h3
            have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1
              (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h3))
            exact absurd this hp3
          · exact h p hm
    have htot : n.totient = 2 * n₁.totient := by
      rw [hnn', Nat.totient_mul hcop2n', Nat.totient_mul hcop2n'1,
        Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime_pow Nat.prime_two (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
      ring
    have hOm : Ω n = 1 + Ω n₁ := by
      rw [hnn', cardFactors_prime_pow_mul Nat.prime_two hn'pos,
        cardFactors_prime_pow_mul Nat.prime_two hn'pos]
      omega
    have hom : ω n = ω n₁ := by
      rw [hnn', cardDistinctFactors_prime_pow_mul Nat.prime_two (by omega) hn'pos hn'_not2,
        cardDistinctFactors_prime_pow_mul Nat.prime_two (by omega) hn'pos hn'_not2]
    simp only [hfac3, hpf3_iff] at h3
    rw [hstep, h3, htot, hOm, hom]
    split_ifs with hcond
    · have hle1 : b ≤ 1 := hcond.1
      have hom_ge : b + 1 ≤ ω n₁ := by
        rcases Nat.eq_zero_or_pos b with hb0 | hbpos
        · have : 0 < ω n₁ := cardDistinctFactors_pos.2 (by omega)
          omega
        · have h2mem : 2 ∈ n₁.primeFactors := by
            rw [Nat.mem_primeFactors]
            exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _, by omega⟩
          have h3mem : 3 ∈ n₁.primeFactors := by
            rw [Nat.mem_primeFactors]
            refine ⟨Nat.prime_three, ?_, by omega⟩
            rw [show n₁ = 2 ^ (a - 1) * (3 ^ b * m) by simp [n₁, hn'm]]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 hbpos.ne') _) _
          have hsub : ({2, 3} : Finset ℕ) ⊆ n₁.primeFactors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard : 2 ≤ n₁.primeFactors.card := by
            calc 2 = ({2, 3} : Finset ℕ).card := by decide
              _ ≤ n₁.primeFactors.card := Finset.card_le_card hsub
          rw [cardDistinctFactors_eq_card_primeFactors]
          omega
      have hpow : (2 : ℚ) ^ (ω n₁ - b) = 2 * (2 : ℚ) ^ (ω n₁ - b - 1) := by
        conv_lhs => rw [show ω n₁ - b = (ω n₁ - b - 1) + 1 by omega, pow_add, pow_one, mul_comm]
      rw [pow_add, pow_one, hpow]
      push_cast
      ring
    · push_cast
      ring

end PhiSixAndThree

end Nat

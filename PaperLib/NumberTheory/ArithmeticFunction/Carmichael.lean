module

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import TauCeti.Data.Nat.Totient

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic.TFAE
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh

/-!
# Carmichael Function API, Exact Divisibility Trees, and Composition Identities

Reusable theory complementing Mathlib's `ArithmeticFunction.carmichael` ($\lambda$) and Euler's
totient function `Nat.totient` ($\varphi$):

1. **Factorization formulas for $\varphi$**: exact prime-power multiplicity formula
   `Nat.factorization_totient` and prime and square divisibility characterizations
   (`Nat.prime_dvd_totient_iff`, `Nat.sq_dvd_totient_iff`).
2. **Basic API & exponent-of-$(\mathbb{Z}/n\mathbb{Z})^\times$ characterizations**: positivity,
   zero characterization, iterated positivity, unified prime-power evaluation
   `ArithmeticFunction.carmichael_prime_pow_eq`, odd-doubling invariance, existence of a unit
   attaining maximal order `ArithmeticFunction.exists_unit_orderOf_eq_carmichael`, greatest cyclic
   subgroup cardinality `ArithmeticFunction.isGreatest_card_zpowers_carmichael`, least universal
   exponent characterizations modulo $n$ over $\mathbb{N}$ and $\mathbb{Z}$
   (`ArithmeticFunction.isLeast_carmichael_modEq`,
   `ArithmeticFunction.isLeast_carmichael_intModEq`), and the cyclicity `List.TFAE`
   `ArithmeticFunction.tfae_carmichael_eq_totient`.
3. **Exact prime-factor & valuation formulas for $\lambda(n)$**:
   `ArithmeticFunction.factorization_carmichael_eq_sup`,
   `ArithmeticFunction.multiplicity_carmichael_eq_sup`,
   `ArithmeticFunction.padicValNat_carmichael`, exact max-sup formulas for odd primes and $q = 2$
   (`ArithmeticFunction.factorization_carmichael_eq_max_of_ne_two`,
   `ArithmeticFunction.factorization_carmichael_two`), exact support identity
   `ArithmeticFunction.primeFactors_carmichael_eq_totient`, and sharp one-step prime-power
   divisibility equivalences distinguishing $q = 2, \alpha \ge 2$
   (`ArithmeticFunction.prime_pow_dvd_carmichael_iff`,
   `ArithmeticFunction.two_pow_dvd_carmichael_iff_of_two_le`,
   `ArithmeticFunction.prime_dvd_carmichael_iff`).
4. **Two-step exact divisibility trees for $\lambda(\varphi(n))$ and $\lambda(\lambda(n))$**:
   reusing `ArithmeticFunction.prime_pow_dvd_carmichael_imp` and
   `ArithmeticFunction.prime_pow_dvd_carmichael_carmichael_imp` from
   `PaperLib.NumberTheory.Sieve.BrunTitchmarsh`, establishes sharp `↔` trees for
   $q^\alpha \mid \lambda(\varphi(n))$ (separating the $2^{\alpha + 2} \mid \varphi(n)$ regime at
   $q = 2, \alpha \ge 2$), the six-leaf tree `ArithmeticFunction.prime_dvd_carmichael_totient_iff`
   for all primes $q$, the four-branch `↔` trees for $q^\alpha \mid \lambda(\lambda(n))$ (both odd
   primes and the $2^{\alpha + 4}$ / $2^4$ regimes at $q = 2$), and the odd-prime discrepancy
   characterization `ArithmeticFunction.dvd_lambda_totient_not_lambda_lambda_iff`.
5. **Banks–Luca–Saidak–Stănică (BLSS) divisibility sandwich & composition identities**:
   `ArithmeticFunction.carmichael_mul_dvd_carmichael_mul_of_primeFactors_subset`,
   `ArithmeticFunction.carmichael_carmichael_dvd_carmichael_totient`,
   `ArithmeticFunction.carmichael_totient_dvd_carmichael_carmichael_mul_div`, exact quotient
   divisibility `ArithmeticFunction.carmichael_totient_div_carmichael_carmichael_dvd`, the exact
   Euler identity `ArithmeticFunction.totient_totient_eq_totient_carmichael_mul_div`
   ($\varphi(\varphi(n)) \cdot \lambda(n) = \varphi(\lambda(n)) \cdot \varphi(n)$), and the
   associated `Nat.factorization` / `padicValNat` bounds.
6. **Sharpness counterexamples & concrete witnesses** ($n = 7, 8, 15, 17, 29, 63, 91, 551$):
   demonstrating the $q = 2$ threshold at $n = 8$ and $n = 15$, the $\lambda(\varphi(n))$ vs
   $\varphi(\lambda(n))$ trichotomy at $n = 15, 17, 63$, the $p \mid \lambda(n)$ vs $p \mid n$
   distinction at $n = 7, 29$, both discrepancy leaves at $n = 63, 91$, and branch overlap at
   $n = 551$.

## Main declarations

- `Nat.factorization_totient`, `Nat.prime_dvd_totient_iff`, `Nat.sq_dvd_totient_iff`.
- `ArithmeticFunction.carmichael_pos`, `ArithmeticFunction.carmichael_ne_zero`,
  `ArithmeticFunction.carmichael_eq_zero_iff`, `ArithmeticFunction.iterate_carmichael_pos`,
  `ArithmeticFunction.carmichael_le_totient`, `ArithmeticFunction.carmichael_prime_pow_eq`,
  `ArithmeticFunction.carmichael_two_mul_of_odd`, `ArithmeticFunction.carmichael_four`,
  `ArithmeticFunction.carmichael_eight`, `ArithmeticFunction.carmichael_prod_prime_pow`,
  `ArithmeticFunction.orderOf_dvd_carmichael`,
  `ArithmeticFunction.exists_unit_orderOf_eq_carmichael`,
  `ArithmeticFunction.isGreatest_card_zpowers_carmichael`,
  `ArithmeticFunction.pow_carmichael_modEq_one`,
  `ArithmeticFunction.carmichael_dvd_iff_forall_modEq`,
  `ArithmeticFunction.isLeast_carmichael_modEq`, `ArithmeticFunction.isLeast_carmichael_intModEq`,
  `ArithmeticFunction.carmichael_eq_totient_iff_isCyclic`,
  `ArithmeticFunction.carmichael_eq_totient_iff`, `ArithmeticFunction.tfae_carmichael_eq_totient`.
- `ArithmeticFunction.factorization_carmichael_eq_sup`,
  `ArithmeticFunction.multiplicity_carmichael_eq_sup`,
  `ArithmeticFunction.padicValNat_carmichael`,
  `ArithmeticFunction.factorization_carmichael_eq_max_of_ne_two`,
  `ArithmeticFunction.factorization_carmichael_two`,
  `ArithmeticFunction.primeFactors_carmichael_eq_totient`,
  `ArithmeticFunction.carmichael_dvd_iff_forall_prime_pow`,
  `ArithmeticFunction.prime_pow_dvd_carmichael_iff_exists_prime_pow`,
  `ArithmeticFunction.prime_pow_dvd_carmichael_iff`,
  `ArithmeticFunction.prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one`,
  `ArithmeticFunction.two_pow_dvd_carmichael_iff_of_two_le`,
  `ArithmeticFunction.prime_dvd_carmichael_iff`,
  `ArithmeticFunction.prime_dvd_carmichael_iff_dvd_totient`.
- `ArithmeticFunction.prime_pow_dvd_carmichael_totient_imp`,
  `ArithmeticFunction.prime_pow_dvd_carmichael_totient_iff`,
  `ArithmeticFunction.prime_pow_dvd_carmichael_totient_iff_of_ne_two_or_eq_one`,
  `ArithmeticFunction.two_pow_dvd_carmichael_totient_iff_of_two_le`,
  `ArithmeticFunction.prime_dvd_carmichael_totient_iff`,
  `ArithmeticFunction.prime_pow_dvd_carmichael_carmichael_iff_of_odd`,
  `ArithmeticFunction.two_dvd_carmichael_carmichael_iff`,
  `ArithmeticFunction.two_pow_dvd_carmichael_carmichael_iff_of_two_le`,
  `ArithmeticFunction.prime_dvd_carmichael_carmichael_iff_of_odd`,
  `ArithmeticFunction.dvd_lambda_totient_not_lambda_lambda_iff`,
  `ArithmeticFunction.dvd_lambda_totient_not_lambda_lambda_imp`.
- `ArithmeticFunction.carmichael_mul_dvd_carmichael_mul_of_primeFactors_subset`,
  `ArithmeticFunction.carmichael_carmichael_dvd_carmichael_totient`,
  `ArithmeticFunction.carmichael_totient_dvd_carmichael_carmichael_mul_div`,
  `ArithmeticFunction.carmichael_totient_mul_carmichael_dvd`,
  `ArithmeticFunction.carmichael_totient_div_carmichael_carmichael_dvd`,
  `ArithmeticFunction.totient_totient_eq_totient_carmichael_mul_div`,
  `ArithmeticFunction.totient_totient_mul_carmichael_eq`,
  `ArithmeticFunction.factorization_totient_div_carmichael`,
  `ArithmeticFunction.factorization_carmichael_carmichael_le`,
  `ArithmeticFunction.factorization_carmichael_totient_le`,
  `ArithmeticFunction.factorization_totient_totient_eq`,
  `ArithmeticFunction.padicValNat_carmichael_totient_sub_le`,
  `ArithmeticFunction.carmichael_carmichael_le_carmichael_totient`,
  `ArithmeticFunction.carmichael_totient_div_le`.
- Sharpness witnesses: `ArithmeticFunction.not_two_dvd_carmichael_carmichael_eight`,
  `ArithmeticFunction.two_dvd_carmichael_totient_eight`,
  `ArithmeticFunction.carmichael_totient_fifteen`,
  `ArithmeticFunction.not_four_dvd_carmichael_totient_fifteen`,
  `ArithmeticFunction.not_forall_two_sq_dvd_carmichael_totient_of_cube`,
  `ArithmeticFunction.carmichael_totient_fifteen_eq_totient_carmichael`,
  `ArithmeticFunction.carmichael_totient_seventeen_lt_totient_carmichael`,
  `ArithmeticFunction.totient_carmichael_sixtyThree_lt_carmichael_totient`,
  `ArithmeticFunction.not_three_dvd_carmichael_carmichael_seven`,
  `ArithmeticFunction.three_dvd_carmichael_carmichael_twentyNine`,
  `ArithmeticFunction.three_dvd_carmichael_totient_sixtyThree_and_not_iter`,
  `ArithmeticFunction.three_dvd_carmichael_totient_ninetyOne_and_not_iter`,
  `ArithmeticFunction.nine_dvd_carmichael_551_and_seven_dvd`.
-/

public section

namespace Nat

/-! ### Factorization formulas for Euler's totient -/

private lemma factorization_prime_pow_apply {p k q : ℕ} (hp : p.Prime) :
    (p ^ k).factorization q = if p = q then k else 0 := by
  by_cases hpq : p = q
  · subst hpq; simp [hp]
  · simp [hp.factorization_pow, hpq]

/-- Exact prime-power multiplicity formula for Euler's totient: for every $n \ne 0$ and every
$q \in \mathbb{N}$,
$\nu_q(\varphi(n)) = (\nu_q(n) - 1) + \sum_{p \mid n,\, p\text{ prime}} \nu_q(p - 1)$. -/
theorem factorization_totient {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    n.totient.factorization q =
      (n.factorization q - 1) + ∑ p ∈ n.primeFactors, (p - 1).factorization q := by
  rw [Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors]
  have hne : ∀ p ∈ n.primeFactors,
      p ^ (n.factorization p - 1) * (p - 1) ≠ 0 := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (Nat.sub_ne_zero_of_lt hpp.one_lt)
  rw [Nat.factorization_prod_apply hne]
  have hsplit : ∑ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p - 1)).factorization q =
      (∑ p ∈ n.primeFactors, (p ^ (n.factorization p - 1)).factorization q) +
        ∑ p ∈ n.primeFactors, (p - 1).factorization q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) (Nat.sub_ne_zero_of_lt hpp.one_lt),
      add_apply]
  rw [hsplit]
  congr 1
  by_cases hq_mem : q ∈ n.primeFactors
  · rw [Finset.sum_eq_single q]
    · have hqp := Nat.prime_of_mem_primeFactors hq_mem
      rw [Nat.factorization_pow_self hqp]
    · intro p hp hpq
      rw [factorization_prime_pow_apply (Nat.prime_of_mem_primeFactors hp)]
      simp [hpq]
    · intro hnot; exact absurd hq_mem hnot
  · have hq0 : n.factorization q = 0 := n.factorization.notMem_support_iff.mp hq_mem
    rw [hq0, Nat.zero_sub]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpq : p ≠ q := fun heq ↦ hq_mem (heq ▸ hp)
    rw [factorization_prime_pow_apply (Nat.prime_of_mem_primeFactors hp)]
    simp [hpq]

/-- Exact prime divisibility criterion for Euler's totient: for $n \ne 0$ and prime $q$,
$q \mid \varphi(n)$ if and only if $q^2 \mid n$ or some prime factor $p \mid n$ satisfies
$q \mid p - 1$. -/
theorem prime_dvd_totient_iff {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    q ∣ n.totient ↔ q ^ 2 ∣ n ∨ ∃ p ∈ n.primeFactors, q ∣ p - 1 := by
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  rw [hq.dvd_iff_one_le_factorization hφ0, factorization_totient hn q]
  constructor
  · intro h
    by_cases hq2 : 2 ≤ n.factorization q
    · exact Or.inl ((hq.pow_dvd_iff_le_factorization hn).mpr hq2)
    · have hsum : ∑ p ∈ n.primeFactors, (p - 1).factorization q ≠ 0 := by omega
      obtain ⟨p, hp, hfp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Or.inr ⟨p, hp, (hq.dvd_iff_one_le_factorization
        (Nat.sub_ne_zero_of_lt hpp.one_lt)).mpr (Nat.one_le_iff_ne_zero.mpr hfp)⟩
  · rintro (hq2 | ⟨p, hp, hqp⟩)
    · have := (hq.pow_dvd_iff_le_factorization hn).mp hq2; omega
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hfp : 1 ≤ (p - 1).factorization q :=
        (hq.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt hpp.one_lt)).mp hqp
      have hle := Finset.single_le_sum (f := fun r ↦ (r - 1).factorization q)
        (fun _ _ ↦ Nat.zero_le _) hp
      omega

private lemma exists_ne_of_two_le_sum_of_le_one {α : Type*} {s : Finset α} {f : α → ℕ}
    (hsum : 2 ≤ ∑ x ∈ s, f x) (hle : ∀ x ∈ s, f x ≤ 1) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ 1 ≤ f x ∧ 1 ≤ f y := by
  classical
  have hne : ∑ x ∈ s, f x ≠ 0 := by omega
  obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hfx1 : f x = 1 := le_antisymm (hle x hx) (Nat.one_le_iff_ne_zero.mpr hfx)
  have hsum_er : 1 ≤ ∑ y ∈ s.erase x, f y := by
    have := Finset.add_sum_erase s f hx; omega
  obtain ⟨y, hy, hfy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by omega : ∑ y ∈ s.erase x, f y ≠ 0)
  exact ⟨x, hx, y, Finset.mem_of_mem_erase hy, (Finset.ne_of_mem_erase hy).symm,
    by omega, Nat.one_le_iff_ne_zero.mpr hfy⟩

/-- Exact prime-square divisibility criterion for Euler's totient: for $n \ne 0$ and any prime $q$,
$q^2 \mid \varphi(n)$ if and only if $q^3 \mid n$, or $n$ has two distinct prime factors
$p_1, p_2 \equiv 1 \pmod q$, or $q^2 \mid n$ with some prime factor $p \equiv 1 \pmod q$ of $n$,
or some prime factor $p \equiv 1 \pmod{q^2}$ divides $n$. -/
theorem sq_dvd_totient_iff {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    q ^ 2 ∣ n.totient ↔
      q ^ 3 ∣ n ∨
        (∃ p₁ ∈ n.primeFactors, ∃ p₂ ∈ n.primeFactors,
          p₁ ≠ p₂ ∧ q ∣ p₁ - 1 ∧ q ∣ p₂ - 1) ∨
        (q ^ 2 ∣ n ∧ ∃ p ∈ n.primeFactors, q ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) := by
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  rw [hq.pow_dvd_iff_le_factorization hφ0, factorization_totient hn q]
  constructor
  · intro hval
    by_cases hq3 : 3 ≤ n.factorization q
    · exact Or.inl ((hq.pow_dvd_iff_le_factorization hn).mpr hq3)
    by_cases hqp2 : ∃ p ∈ n.primeFactors, 2 ≤ (p - 1).factorization q
    · obtain ⟨p, hp, hp2⟩ := hqp2
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Or.inr (Or.inr (Or.inr ⟨p, hp,
        (hq.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hpp.one_lt)).mpr hp2⟩))
    push Not at hq3 hqp2
    have hle1 : ∀ p ∈ n.primeFactors, (p - 1).factorization q ≤ 1 := fun p hp ↦ by
      have := hqp2 p hp; omega
    rcases le_or_gt 2 (∑ p ∈ n.primeFactors, (p - 1).factorization q) with hsum | hsum
    · obtain ⟨p₁, hp₁, p₂, hp₂, hne, hf₁, hf₂⟩ :=
        exists_ne_of_two_le_sum_of_le_one hsum hle1
      have hpp₁ := Nat.prime_of_mem_primeFactors hp₁
      have hpp₂ := Nat.prime_of_mem_primeFactors hp₂
      exact Or.inr (Or.inl ⟨p₁, hp₁, p₂, hp₂, hne,
        (hq.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt hpp₁.one_lt)).mpr hf₁,
        (hq.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt hpp₂.one_lt)).mpr hf₂⟩)
    · have hnq2 : 2 ≤ n.factorization q := by omega
      have hsum_ne : ∑ p ∈ n.primeFactors, (p - 1).factorization q ≠ 0 := by omega
      obtain ⟨p, hp, hfp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Or.inr (Or.inr (Or.inl ⟨(hq.pow_dvd_iff_le_factorization hn).mpr hnq2, p, hp,
        (hq.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt hpp.one_lt)).mpr
          (Nat.one_le_iff_ne_zero.mpr hfp)⟩))
  · rintro (hq3 | ⟨p₁, hp₁, p₂, hp₂, hne, hqp₁, hqp₂⟩ | ⟨hq2, p, hp, hqp⟩ |
        ⟨p, hp, hqp2⟩)
    · have := (hq.pow_dvd_iff_le_factorization hn).mp hq3; omega
    · have hf₁ := (hq.dvd_iff_one_le_factorization
        (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp₁).one_lt)).mp hqp₁
      have hf₂ := (hq.dvd_iff_one_le_factorization
        (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp₂).one_lt)).mp hqp₂
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hp₁
        · exact (Finset.mem_singleton.mp hx') ▸ hp₂
      have hle := Finset.sum_le_sum_of_subset (f := fun r ↦ (r - 1).factorization q) hsub
      rw [Finset.sum_pair hne] at hle; omega
    · have hnq2 := (hq.pow_dvd_iff_le_factorization hn).mp hq2
      have hf := (hq.dvd_iff_one_le_factorization
        (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)).mp hqp
      have hle := Finset.single_le_sum (f := fun r ↦ (r - 1).factorization q)
        (fun _ _ ↦ Nat.zero_le _) hp
      omega
    · have hf := (hq.pow_dvd_iff_le_factorization
        (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)).mp hqp2
      have hle := Finset.single_le_sum (f := fun r ↦ (r - 1).factorization q)
        (fun _ _ ↦ Nat.zero_le _) hp
      omega

end Nat

namespace ArithmeticFunction

open Nat Monoid

/-! ### Basic API and exponent-of-`(ZMod n)ˣ` characterizations -/

/-- Positivity of the Carmichael function: $\lambda(n) > 0$ for every $n \ne 0$. -/
theorem carmichael_pos {n : ℕ} (hn : n ≠ 0) : 0 < carmichael n :=
  Nat.pos_of_dvd_of_pos (carmichael_dvd_totient n) (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))

/-- Non-vanishing of the Carmichael function for $n \ne 0$. -/
theorem carmichael_ne_zero {n : ℕ} (hn : n ≠ 0) : carmichael n ≠ 0 :=
  (carmichael_pos hn).ne'

/-- Zero characterization of the Carmichael function: $\lambda(n) = 0 \iff n = 0$. -/
@[simp]
theorem carmichael_eq_zero_iff {n : ℕ} : carmichael n = 0 ↔ n = 0 :=
  ⟨fun h ↦ by_contra fun hn ↦ carmichael_ne_zero hn h,
    fun h ↦ by subst h; exact ArithmeticFunction.map_zero⟩

/-- Positivity of every iterate $\lambda^{[k]}(n)$ for $n \ne 0$. -/
theorem iterate_carmichael_pos (k : ℕ) {n : ℕ} (hn : n ≠ 0) : 0 < (carmichael^[k]) n := by
  induction k with
  | zero => exact Nat.pos_of_ne_zero hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact carmichael_pos ih.ne'

/-- Upper bound $\lambda(n) \le \varphi(n)$ for every $n \in \mathbb{N}$. -/
theorem carmichael_le_totient (n : ℕ) : carmichael n ≤ n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)) (carmichael_dvd_totient n)

/-- Unified prime-power evaluation of Carmichael's function: for prime $p$ and $k \ge 1$,
$\lambda(p^k) = 2^{k - 2}$ if $p = 2$ and $k \ge 3$, and $p^{k - 1}(p - 1)$ otherwise. -/
theorem carmichael_prime_pow_eq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    carmichael (p ^ k) = if p = 2 ∧ 3 ≤ k then 2 ^ (k - 2) else p ^ (k - 1) * (p - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk3 : 3 ≤ k
    · rw [carmichael_two_pow_of_ne_two (by omega)]
      simp [hk3]
    · rw [carmichael_two_pow_of_le_two (by omega)]
      simp [hk3]
  · simp [hp2, carmichael_pow_of_prime_ne_two k hp hp2, Nat.totient_prime_pow hp hk]

/-- Odd-doubling invariance: $\lambda(2n) = \lambda(n)$ for every odd natural number $n$. -/
theorem carmichael_two_mul_of_odd {n : ℕ} (hn : Odd n) : carmichael (2 * n) = carmichael n := by
  rw [carmichael_mul (Nat.prime_two.coprime_iff_not_dvd.mpr hn.not_two_dvd_nat),
    carmichael_two, Nat.lcm_one_left]

/-- Evaluation $\lambda(4) = 2$. -/
theorem carmichael_four : carmichael 4 = 2 := by
  have h : (4 : ℕ) = 2 ^ 2 := rfl
  rw [h, carmichael_two_pow_of_le_two le_rfl]
  decide

/-- Evaluation $\lambda(8) = 2$. -/
theorem carmichael_eight : carmichael 8 = 2 := by
  have h : (8 : ℕ) = 2 ^ 3 := rfl
  rw [h, carmichael_two_pow_of_ne_two (by decide)]
  decide

/-- Indexed prime-power decomposition: for pairwise distinct primes $p_i$ over $s$,
$\lambda(\prod_{i \in s} p_i^{a_i}) = \mathrm{lcm}_{i \in s} \lambda(p_i^{a_i})$. -/
theorem carmichael_prod_prime_pow {ι : Type*} (s : Finset ι) (p a : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) :
    carmichael (∏ i ∈ s, p i ^ a i) = s.lcm fun i ↦ carmichael (p i ^ a i) := by
  refine carmichael_finsetProd (s := s) (f := fun i ↦ p i ^ a i) fun i hi j hj hij ↦ ?_
  exact Nat.Coprime.pow (a i) (a j)
    ((Nat.coprime_primes (hp i hi) (hp j hj)).mpr fun heq ↦ hij (hinj hi hj heq))

/-- Every unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ has multiplicative order dividing
$\lambda(n)$. -/
theorem orderOf_dvd_carmichael {n : ℕ} (u : (ZMod n)ˣ) : orderOf u ∣ carmichael n :=
  orderOf_dvd_iff_pow_eq_one.mpr (pow_carmichael u)

/-- For every $n \ne 0$, there exists a unit $u \in (\mathbb{Z}/n\mathbb{Z})^\times$ attaining
multiplicative order $\lambda(n)$. -/
theorem exists_unit_orderOf_eq_carmichael {n : ℕ} (hn : n ≠ 0) :
    ∃ u : (ZMod n)ˣ, orderOf u = carmichael n := by
  have : NeZero n := ⟨hn⟩
  rw [carmichael_eq_exponent hn]
  exact Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite

/-- For every $n \ne 0$, $\lambda(n)$ is the greatest cardinality of a cyclic subgroup
$\langle u \rangle \le (\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem isGreatest_card_zpowers_carmichael {n : ℕ} (hn : n ≠ 0) :
    IsGreatest {k : ℕ | ∃ u : (ZMod n)ˣ, Nat.card (Subgroup.zpowers u) = k}
      (carmichael n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_unit_orderOf_eq_carmichael hn
    exact ⟨u, (Nat.card_zpowers u).trans hu⟩
  · rintro k ⟨u, rfl⟩
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (carmichael_pos hn) (orderOf_dvd_carmichael u)

/-- Carmichael's theorem in `Nat.ModEq` form: if $\gcd(a, n) = 1$, then
$a^{\lambda(n)} \equiv 1 \pmod n$. -/
theorem pow_carmichael_modEq_one {a n : ℕ} (h : a.Coprime n) :
    a ^ carmichael n ≡ 1 [MOD n] := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.ModEq]
  have hu : ((ZMod.unitOfCoprime a h : (ZMod n)ˣ) ^ carmichael n : (ZMod n)ˣ) = 1 :=
    pow_carmichael _
  have hval := congr_arg Units.val hu
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hval
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [Nat.cast_pow] using hval)

/-- Divisibility characterization of Carmichael's exponent: for $n \ne 0$, $\lambda(n) \mid m$ if
and only if $a^m \equiv 1 \pmod n$ for all $a \in \mathbb{N}$ coprime to $n$. -/
theorem carmichael_dvd_iff_forall_modEq {n m : ℕ} (hn : n ≠ 0) :
    carmichael n ∣ m ↔ ∀ a : ℕ, a.Coprime n → a ^ m ≡ 1 [MOD n] := by
  constructor
  · rintro ⟨k, rfl⟩ a ha
    rw [pow_mul]
    simpa [one_pow] using (pow_carmichael_modEq_one ha).pow k
  · intro hmod
    have : NeZero n := ⟨hn⟩
    rw [carmichael_eq_exponent hn, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    ext
    have hcop : (u : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime u
    have hcast := (ZMod.natCast_eq_natCast_iff ((u : ZMod n).val ^ m) 1 n).mpr (hmod _ hcop)
    simpa [Units.val_pow_eq_pow_val, Nat.cast_pow, ZMod.natCast_zmod_val] using hcast

/-- For every $n \ne 0$, $\lambda(n)$ is the least positive integer $m$ satisfying
$a^m \equiv 1 \pmod n$ for all natural numbers $a$ coprime to $n$. -/
theorem isLeast_carmichael_modEq {n : ℕ} (hn : n ≠ 0) :
    IsLeast {m : ℕ | 0 < m ∧ ∀ a : ℕ, a.Coprime n → a ^ m ≡ 1 [MOD n]}
      (carmichael n) := by
  refine ⟨⟨carmichael_pos hn, fun a ha ↦ pow_carmichael_modEq_one ha⟩, ?_⟩
  rintro m ⟨hm, hmod⟩
  exact Nat.le_of_dvd hm ((carmichael_dvd_iff_forall_modEq hn).mpr hmod)

/-- For every $n \ne 0$, $\lambda(n)$ is the least positive integer $m$ satisfying
$a^m \equiv 1 \pmod n$ for all integers $a \in \mathbb{Z}$ coprime to $n$. -/
theorem isLeast_carmichael_intModEq {n : ℕ} (hn : n ≠ 0) :
    IsLeast {m : ℕ | 0 < m ∧
      ∀ a : ℤ, IsCoprime a (n : ℤ) → a ^ m ≡ 1 [ZMOD (n : ℤ)]} (carmichael n) := by
  refine ⟨⟨carmichael_pos hn, fun a ha ↦ ?_⟩, ?_⟩
  · have hcop : IsCoprime (a : ZMod n) ((n : ℤ) : ZMod n) := ha.map (Int.castRingHom (ZMod n))
    rw [Int.cast_natCast, ZMod.natCast_self] at hcop
    have hu : IsUnit (a : ZMod n) := isCoprime_zero_right.mp hcop
    have hpow := congr_arg Units.val (pow_carmichael hu.unit)
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hpow
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using hpow
  · rintro m ⟨hm, hmod⟩
    refine (isLeast_carmichael_modEq hn).2 ⟨hm, fun a ha ↦ ?_⟩
    have hz := hmod (a : ℤ) (Nat.isCoprime_iff_coprime.mpr ha)
    exact Int.natCast_modEq_iff.mp (by simpa using hz)

/-- For every $n \in \mathbb{N}$, $\lambda(n) = \varphi(n)$ if and only if
$(\mathbb{Z}/n\mathbb{Z})^\times$ is cyclic (including $n = 0$, where $\lambda(0) = \varphi(0) = 0$
and $\mathbb{Z}^\times$ is cyclic). -/
theorem carmichael_eq_totient_iff_isCyclic (n : ℕ) :
    carmichael n = n.totient ↔ IsCyclic (ZMod n)ˣ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ZMod.isCyclic_units_zero]
  · have : NeZero n := ⟨hn⟩
    rw [carmichael_eq_exponent hn, ← ZMod.card_units_eq_totient, Fintype.card_eq_nat_card,
      IsCyclic.iff_exponent_eq_card]

/-- Classification of integers satisfying $\lambda(n) = \varphi(n)$: $n \in \{0, 1, 2, 4\}$ or
$n = p^k$ or $n = 2p^k$ for an odd prime $p$ and $k \ge 1$. -/
theorem carmichael_eq_totient_iff (n : ℕ) :
    carmichael n = n.totient ↔
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k) :=
  (carmichael_eq_totient_iff_isCyclic n).trans (ZMod.isCyclic_units_iff n)

/-- For every $n \ne 0$, equivalence of $\lambda(n) = \varphi(n)$, cyclicity of
$(\mathbb{Z}/n\mathbb{Z})^\times$, and the Gauss classification
$n \in \{1, 2, 4, p^k, 2p^k\}$ ($p$ odd prime, $k \ge 1$). -/
theorem tfae_carmichael_eq_totient {n : ℕ} (hn : n ≠ 0) :
    [carmichael n = n.totient,
      IsCyclic (ZMod n)ˣ,
      n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k)].TFAE := by
  tfae_have 1 ↔ 2 := carmichael_eq_totient_iff_isCyclic n
  tfae_have 1 ↔ 3 := by
    rw [carmichael_eq_totient_iff]
    exact ⟨fun h ↦ h.resolve_left hn, Or.inr⟩
  tfae_finish

/-! ### Exact prime-factor and valuation formulas for $\lambda(n)$ -/

/-- Exact prime-power multiplicity of $\lambda(n)$ as a supremum over prime factors of $n$:
$\nu_q(\lambda(n)) = \sup_{p \mid n} \nu_q(\lambda(p^{\nu_p(n)}))$ for all $n \ne 0$ and
$q \in \mathbb{N}$. -/
theorem factorization_carmichael_eq_sup {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    (carmichael n).factorization q =
      n.primeFactors.sup fun p ↦ (carmichael (p ^ n.factorization p)).factorization q := by
  have : NeZero n := ⟨hn⟩
  rw [carmichael_factorization n]
  refine Finset.factorization_lcm (fun p hp ↦ ?_) q
  exact carmichael_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- `multiplicity` form of the valuation supremum formula for $\lambda(n)$ ($n \ne 0$,
$q$ prime). -/
theorem multiplicity_carmichael_eq_sup {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    multiplicity q (carmichael n) =
      n.primeFactors.sup fun p ↦ multiplicity q (carmichael (p ^ n.factorization p)) := by
  rw [← Nat.factorization_def _ hq, factorization_carmichael_eq_sup hn q]
  refine Finset.sup_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_def _ hq]

/-- `padicValNat` form of the valuation supremum formula for $\lambda(n)$ ($n \ne 0$,
$q$ prime). -/
theorem padicValNat_carmichael {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    padicValNat q (carmichael n) =
      n.primeFactors.sup fun p ↦ padicValNat q (carmichael (p ^ n.factorization p)) := by
  rw [Nat.padicValNat_def, multiplicity_carmichael_eq_sup hn hq]
  refine Finset.sup_congr rfl fun p _ ↦ (Nat.padicValNat_def).symm

private lemma factorization_sub_one_self_eq_zero {p : ℕ} (hp : p.Prime) :
    (p - 1).factorization p = 0 := by
  have hndvd : ¬ p ∣ p - 1 := fun hd ↦ by
    have hcop : p.Coprime (p - 1) := by
      simpa [Nat.sub_add_cancel hp.one_le] using
        (Nat.coprime_self_add_left (m := p - 1) (n := 1)).mpr (Nat.coprime_one_left _)
    have h1 : p ∣ Nat.gcd p (p - 1) := Nat.dvd_gcd dvd_rfl hd
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

private lemma factorization_carmichael_prime_pow_of_ne_two {p e q : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (carmichael (p ^ e)).factorization q = if p = q then e - 1 else (p - 1).factorization q := by
  rw [carmichael_pow_of_prime_ne_two e hp hp2, Nat.totient_prime_pow hp he,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt),
    add_apply, Nat.factorization_prime_pow_apply hp]
  by_cases hpq : p = q
  · subst hpq; simp [factorization_sub_one_self_eq_zero hp]
  · simp [hpq]

private lemma le_finset_sup_iff_of_one_le {α : Type*} (s : Finset α) (f : α → ℕ) {k : ℕ}
    (hk : 1 ≤ k) : k ≤ s.sup f ↔ ∃ a ∈ s, k ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; omega
  | insert a t hat ih =>
    rw [Finset.sup_insert, show (f a ⊔ t.sup f) = max (f a) (t.sup f) from rfl, le_max_iff, ih]
    constructor
    · rintro (ha | ⟨b, hb, hfb⟩)
      · exact ⟨a, Finset.mem_insert_self a t, ha⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩
    · rintro ⟨b, hb, hfb⟩
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · exact Or.inl hfb
      · exact Or.inr ⟨b, hbt, hfb⟩

/-- Explicit `max`/`sup` valuation formula for $\lambda(n)$ at an odd prime $q \ne 2$:
$\nu_q(\lambda(n)) = \max\bigl(\nu_q(n) - 1,\, \sup_{p \mid n} \nu_q(p - 1)\bigr)$. -/
theorem factorization_carmichael_eq_max_of_ne_two {n q : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    (carmichael n).factorization q =
      max (n.factorization q - 1) (n.primeFactors.sup fun p ↦ (p - 1).factorization q) := by
  rw [factorization_carmichael_eq_sup hn q]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_cases hp2 : p = 2
    · subst hp2
      have hval : (carmichael (2 ^ n.factorization 2)).factorization q = 0 := by
        by_cases hle : n.factorization 2 ≤ 2
        · rw [carmichael_two_pow_of_le_two hle,
            Nat.factorization_prime_pow_apply Nat.prime_two]
          simp [hq2.symm]
        · rw [carmichael_two_pow_of_ne_two (by omega),
            Nat.factorization_prime_pow_apply Nat.prime_two]
          simp [hq2.symm]
      rw [hval]; exact Nat.zero_le _
    · rw [factorization_carmichael_prime_pow_of_ne_two hpp hp2 he]
      split_ifs with hpq
      · subst hpq; exact le_max_left _ _
      · exact le_trans (Finset.le_sup (f := fun r ↦ (r - 1).factorization q) hp)
          (le_max_right _ _)
  · refine max_le ?_ (Finset.sup_le fun p hp ↦ ?_)
    · by_cases hq_mem : q ∈ n.primeFactors
      · have he := hq.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq_mem)
        have hle := Finset.le_sup
          (f := fun r ↦ (carmichael (r ^ n.factorization r)).factorization q) hq_mem
        simpa [factorization_carmichael_prime_pow_of_ne_two hq hq2 he] using hle
      · rw [n.factorization.notMem_support_iff.mp hq_mem]; exact Nat.zero_le _
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      by_cases hp2 : p = 2
      · subst hp2; simp
      · by_cases hpq : p = q
        · subst hpq; rw [factorization_sub_one_self_eq_zero hpp]; exact Nat.zero_le _
        · have hle := Finset.le_sup
            (f := fun r ↦ (carmichael (r ^ n.factorization r)).factorization q) hp
          simpa [factorization_carmichael_prime_pow_of_ne_two hpp hp2 he, hpq] using hle

/-- Explicit `max`/`sup` valuation formula for $\lambda(n)$ at $q = 2$:
$\nu_2(\lambda(n)) = \max\bigl(v_2(n),\, \sup_{p \mid n} \nu_2(p - 1)\bigr)$, where
$v_2(n) = \nu_2(n) - 1$ if $\nu_2(n) \le 2$ and $\nu_2(n) - 2$ if $\nu_2(n) \ge 3$. -/
theorem factorization_carmichael_two {n : ℕ} (hn : n ≠ 0) :
    (carmichael n).factorization 2 =
      max (if n.factorization 2 ≤ 2 then n.factorization 2 - 1 else n.factorization 2 - 2)
        (n.primeFactors.sup fun p ↦ (p - 1).factorization 2) := by
  rw [factorization_carmichael_eq_sup hn 2]
  have hv2 : (carmichael (2 ^ n.factorization 2)).factorization 2 =
      if n.factorization 2 ≤ 2 then n.factorization 2 - 1 else n.factorization 2 - 2 := by
    by_cases hle : n.factorization 2 ≤ 2
    · rw [carmichael_two_pow_of_le_two hle, Nat.factorization_pow_self Nat.prime_two]
      simp [hle]
    · rw [carmichael_two_pow_of_ne_two (by omega), Nat.factorization_pow_self Nat.prime_two]
      simp [hle]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_cases hp2 : p = 2
    · subst hp2; rw [hv2]; exact le_max_left _ _
    · rw [factorization_carmichael_prime_pow_of_ne_two hpp hp2 he]
      simp only [hp2, ↓reduceIte]
      exact le_trans (Finset.le_sup (f := fun r ↦ (r - 1).factorization 2) hp) (le_max_right _ _)
  · refine max_le ?_ (Finset.sup_le fun p hp ↦ ?_)
    · by_cases h2 : 2 ∈ n.primeFactors
      · rw [← hv2]
        exact Finset.le_sup
          (f := fun r ↦ (carmichael (r ^ n.factorization r)).factorization 2) h2
      · rw [n.factorization.notMem_support_iff.mp h2]; simp
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      by_cases hp2 : p = 2
      · subst hp2; simp
      · have hle := Finset.le_sup
          (f := fun r ↦ (carmichael (r ^ n.factorization r)).factorization 2) hp
        simpa [factorization_carmichael_prime_pow_of_ne_two hpp hp2 he, hp2] using hle

/-- Exact support identity: for every $n \in \mathbb{N}$, $\lambda(n)$ and $\varphi(n)$ have the
exact same set of prime factors. -/
theorem primeFactors_carmichael_eq_totient (n : ℕ) :
    (carmichael n).primeFactors = n.totient.primeFactors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  ext q
  simp only [← Nat.support_factorization, Finsupp.mem_support_iff]
  by_cases hq : q.Prime
  · have hsum_iff : (∑ p ∈ n.primeFactors, (p - 1).factorization q ≠ 0) ↔
        (n.primeFactors.sup fun p ↦ (p - 1).factorization q) ≠ 0 := by
      constructor
      · intro h
        obtain ⟨p, hp, hfp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have hle := Finset.le_sup (f := fun r ↦ (r - 1).factorization q) hp
        omega
      · intro h
        obtain ⟨p, hp, hfp⟩ := (le_finset_sup_iff_of_one_le _ _ le_rfl).mp
          (Nat.one_le_iff_ne_zero.mpr h)
        have hle := Finset.single_le_sum (f := fun r ↦ (r - 1).factorization q)
          (fun _ _ ↦ Nat.zero_le _) hp
        omega
    rw [Nat.factorization_totient hn q]
    by_cases hq2 : q = 2
    · subst hq2
      rw [factorization_carmichael_two hn]
      have h2_iff : (if n.factorization 2 ≤ 2 then n.factorization 2 - 1
          else n.factorization 2 - 2) ≠ 0 ↔ n.factorization 2 - 1 ≠ 0 := by
        split_ifs <;> omega
      constructor <;> intro h
      · have hne : (if n.factorization 2 ≤ 2 then n.factorization 2 - 1 else
            n.factorization 2 - 2) ≠ 0 ∨
            (n.primeFactors.sup fun p ↦ (p - 1).factorization 2) ≠ 0 := by
          by_contra hcon; push Not at hcon; rw [hcon.1, hcon.2] at h; simp at h
        rcases hne with h1 | h2
        · have := h2_iff.mp h1; omega
        · have := hsum_iff.mpr h2; omega
      · have hne : n.factorization 2 - 1 ≠ 0 ∨
            ∑ p ∈ n.primeFactors, (p - 1).factorization 2 ≠ 0 := by omega
        rcases hne with h1 | h2
        · have := h2_iff.mpr h1
          exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero this) (le_max_left _ _))
        · have := hsum_iff.mp h2
          exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero this) (le_max_right _ _))
    · rw [factorization_carmichael_eq_max_of_ne_two hn hq hq2]
      constructor <;> intro h
      · have hne : n.factorization q - 1 ≠ 0 ∨
            (n.primeFactors.sup fun p ↦ (p - 1).factorization q) ≠ 0 := by
          by_contra hcon; push Not at hcon; rw [hcon.1, hcon.2] at h; simp at h
        rcases hne with h1 | h2
        · omega
        · have := hsum_iff.mpr h2; omega
      · have hne : n.factorization q - 1 ≠ 0 ∨
            ∑ p ∈ n.primeFactors, (p - 1).factorization q ≠ 0 := by omega
        rcases hne with h1 | h2
        · exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h1) (le_max_left _ _))
        · have := hsum_iff.mp h2
          exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero this) (le_max_right _ _))
  · have h1 : (carmichael n).factorization q = 0 :=
      (carmichael n).factorization.notMem_support_iff.mp (mt Nat.prime_of_mem_primeFactors hq)
    have h2 : n.totient.factorization q = 0 :=
      n.totient.factorization.notMem_support_iff.mp (mt Nat.prime_of_mem_primeFactors hq)
    rw [h1, h2]

/-- A natural number $m$ is a multiple of $\lambda(n)$ ($n \ne 0$) if and only if it is a multiple
of $\lambda(p^{\nu_p(n)})$ for every prime factor $p \mid n$. -/
theorem carmichael_dvd_iff_forall_prime_pow {n m : ℕ} (hn : n ≠ 0) :
    carmichael n ∣ m ↔ ∀ p ∈ n.primeFactors, carmichael (p ^ n.factorization p) ∣ m := by
  have : NeZero n := ⟨hn⟩
  rw [carmichael_factorization n, Finset.lcm_dvd_iff]

/-- For $n \ne 0$, prime $q$, and $\alpha \ge 1$, $q^\alpha \mid \lambda(n)$ if and only if
$q^\alpha \mid \lambda(p^{\nu_p(n)})$ for some prime factor $p \mid n$. -/
theorem prime_pow_dvd_carmichael_iff_exists_prime_pow {n q α : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hα : 1 ≤ α) :
    q ^ α ∣ carmichael n ↔
      ∃ p ∈ n.primeFactors, q ^ α ∣ carmichael (p ^ n.factorization p) := by
  rw [hq.pow_dvd_iff_le_factorization (carmichael_ne_zero hn),
    factorization_carmichael_eq_sup hn q, le_finset_sup_iff_of_one_le _ _ hα]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  have hpc0 : carmichael (p ^ n.factorization p) ≠ 0 :=
    carmichael_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact (hq.pow_dvd_iff_le_factorization hpc0).symm

/-- Exact one-step prime-power divisibility characterization for $\lambda(n)$ across all primes $q$
and exponents $\alpha \ge 1$, distinguishing the $q = 2, \alpha \ge 2$ regime
($2^{\alpha + 2} \mid n$) from $q \ne 2$ or $\alpha = 1$ ($q^{\alpha + 1} \mid n$). -/
theorem prime_pow_dvd_carmichael_iff {n q α : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hα : 1 ≤ α) :
    q ^ α ∣ carmichael n ↔
      (if q = 2 ∧ 2 ≤ α then q ^ (α + 2) ∣ n else q ^ (α + 1) ∣ n) ∨
        ∃ p ∈ n.primeFactors, q ^ α ∣ p - 1 := by
  rw [hq.pow_dvd_iff_le_factorization (carmichael_ne_zero hn)]
  have hsup : (α ≤ n.primeFactors.sup fun p ↦ (p - 1).factorization q) ↔
      ∃ p ∈ n.primeFactors, q ^ α ∣ p - 1 := by
    rw [le_finset_sup_iff_of_one_le _ _ hα]
    refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
    exact (hq.pow_dvd_iff_le_factorization
      (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)).symm
  by_cases hq2 : q = 2
  · subst hq2
    rw [factorization_carmichael_two hn, le_max_iff, hsup]
    refine or_congr_left ?_
    by_cases hα2 : 2 ≤ α
    · simp only [true_and, hα2, ↓reduceIte, Nat.prime_two.pow_dvd_iff_le_factorization hn]
      split_ifs <;> omega
    · simp only [true_and, hα2, ↓reduceIte, Nat.prime_two.pow_dvd_iff_le_factorization hn]
      split_ifs <;> omega
  · rw [factorization_carmichael_eq_max_of_ne_two hn hq hq2, le_max_iff, hsup]
    simp only [hq2, false_and, ↓reduceIte, hq.pow_dvd_iff_le_factorization hn]
    refine or_congr_left ?_
    omega

/-- Exact one-step prime-power divisibility characterization for $\lambda(n)$ when $q \ne 2$ or
$\alpha = 1$: $q^\alpha \mid \lambda(n) \iff q^{\alpha + 1} \mid n \lor \exists p \mid n,\,
q^\alpha \mid p - 1$. -/
theorem prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one {n q α : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hqα : q ≠ 2 ∨ α = 1) (hα : 1 ≤ α) :
    q ^ α ∣ carmichael n ↔
      q ^ (α + 1) ∣ n ∨ ∃ p ∈ n.primeFactors, q ^ α ∣ p - 1 := by
  rw [prime_pow_dvd_carmichael_iff hn hq hα]
  have hneg : ¬ (q = 2 ∧ 2 ≤ α) := by rcases hqα with h | rfl <;> omega
  simp [hneg]

/-- Exact one-step $2$-power divisibility characterization for $\lambda(n)$ when $\alpha \ge 2$:
$2^\alpha \mid \lambda(n) \iff 2^{\alpha + 2} \mid n \lor \exists p \mid n,\,
2^\alpha \mid p - 1$. -/
theorem two_pow_dvd_carmichael_iff_of_two_le {n α : ℕ} (hn : n ≠ 0) (hα : 2 ≤ α) :
    2 ^ α ∣ carmichael n ↔
      2 ^ (α + 2) ∣ n ∨ ∃ p ∈ n.primeFactors, 2 ^ α ∣ p - 1 := by
  have := prime_pow_dvd_carmichael_iff hn Nat.prime_two (by omega : 1 ≤ α)
  simpa [hα] using this

/-- Exact one-step prime divisibility characterization for $\lambda(n)$ across all primes $q$
(including $q = 2$): $q \mid \lambda(n) \iff q^2 \mid n \lor \exists p \mid n,\, q \mid p - 1$. -/
theorem prime_dvd_carmichael_iff {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    q ∣ carmichael n ↔ q ^ 2 ∣ n ∨ ∃ p ∈ n.primeFactors, q ∣ p - 1 := by
  have := prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one hn hq (Or.inr rfl) le_rfl
  simpa using this

/-- Prime divisibility equivalence $q \mid \lambda(n) \iff q \mid \varphi(n)$ for all primes $q$
and all $n \in \mathbb{N}$ (including $n = 0$). -/
theorem prime_dvd_carmichael_iff_dvd_totient {n q : ℕ} (hq : q.Prime) :
    q ∣ carmichael n ↔ q ∣ n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [prime_dvd_carmichael_iff hn hq, Nat.prime_dvd_totient_iff hn hq]

/-! ### Exact two-step divisibility trees for $\lambda(\varphi(n))$ and $\lambda(\lambda(n))$ -/

private lemma exists_primeFactors_totient_iff {n d : ℕ} (hn : n ≠ 0) :
    (∃ p ∈ n.totient.primeFactors, d ∣ p - 1) ↔
      (∃ p ∈ n.primeFactors, d ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, d ∣ p - 1) := by
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  constructor
  · rintro ⟨p, hpφ, hdp⟩
    have hpp := Nat.prime_of_mem_primeFactors hpφ
    rcases (Nat.prime_dvd_totient_iff hn hpp).mp (Nat.dvd_of_mem_primeFactors hpφ) with
      hp2 | ⟨r, hrn, hpr⟩
    · exact Or.inl ⟨p, Nat.mem_primeFactors.mpr
        ⟨hpp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2, hn⟩, hdp, hp2⟩
    · have hrp := Nat.prime_of_mem_primeFactors hrn
      exact Or.inr ⟨r, hrn, p, Nat.mem_primeFactors.mpr
        ⟨hpp, hpr, Nat.sub_ne_zero_of_lt hrp.one_lt⟩, hdp⟩
  · rintro (⟨p, hpn, hdp, hp2⟩ | ⟨r, hrn, p, hpr, hdp⟩)
    · have hpp := Nat.prime_of_mem_primeFactors hpn
      exact ⟨p, Nat.mem_primeFactors.mpr
        ⟨hpp, (Nat.prime_dvd_totient_iff hn hpp).mpr (Or.inl hp2), hφ0⟩, hdp⟩
    · have hpp := Nat.prime_of_mem_primeFactors hpr
      exact ⟨p, Nat.mem_primeFactors.mpr
        ⟨hpp, (Nat.prime_dvd_totient_iff hn hpp).mpr
          (Or.inr ⟨r, hrn, Nat.dvd_of_mem_primeFactors hpr⟩), hφ0⟩, hdp⟩

/-- Three-branch necessary condition for $q^\alpha \mid \lambda(\varphi(n))$ valid for every prime
$q$, $n \ne 0$, and $\alpha \ge 1$ (reusing `ArithmeticFunction.prime_pow_dvd_carmichael_imp` from
`PaperLib.NumberTheory.Sieve.BrunTitchmarsh`). -/
theorem prime_pow_dvd_carmichael_totient_imp {n q α : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hα : 1 ≤ α) (hdvd : q ^ α ∣ carmichael n.totient) :
    q ^ (α + 1) ∣ n.totient ∨
      (∃ p ∈ n.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
      (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1) := by
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  rcases prime_pow_dvd_carmichael_imp hφ0 hq hα hdvd with h1 | h2
  · exact Or.inl h1
  · exact Or.inr ((exists_primeFactors_totient_iff hn).mp h2)

/-- Exact three-branch equivalence for $q^\alpha \mid \lambda(\varphi(n))$ across all primes $q$,
$n \ne 0$, and $\alpha \ge 1$, separating the $2^{\alpha + 2} \mid \varphi(n)$ branch at
$q = 2, \alpha \ge 2$. -/
theorem prime_pow_dvd_carmichael_totient_iff {n q α : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hα : 1 ≤ α) :
    q ^ α ∣ carmichael n.totient ↔
      (if q = 2 ∧ 2 ≤ α then q ^ (α + 2) ∣ n.totient else q ^ (α + 1) ∣ n.totient) ∨
        (∃ p ∈ n.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1) := by
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  rw [prime_pow_dvd_carmichael_iff hφ0 hq hα, exists_primeFactors_totient_iff hn]

/-- Exact three-branch equivalence for $q^\alpha \mid \lambda(\varphi(n))$ when $q \ne 2$ or
$\alpha = 1$. -/
theorem prime_pow_dvd_carmichael_totient_iff_of_ne_two_or_eq_one {n q α : ℕ} (hn : n ≠ 0)
    (hq : q.Prime) (hqα : q ≠ 2 ∨ α = 1) (hα : 1 ≤ α) :
    q ^ α ∣ carmichael n.totient ↔
      q ^ (α + 1) ∣ n.totient ∨
        (∃ p ∈ n.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1) := by
  rw [prime_pow_dvd_carmichael_totient_iff hn hq hα]
  have hneg : ¬ (q = 2 ∧ 2 ≤ α) := by rcases hqα with h | rfl <;> omega
  simp [hneg]

/-- Exact three-branch equivalence for $2^\alpha \mid \lambda(\varphi(n))$ when $\alpha \ge 2$:
the first branch requires $2^{\alpha + 2} \mid \varphi(n)$ (sharp at $n = 15, \alpha = 2$). -/
theorem two_pow_dvd_carmichael_totient_iff_of_two_le {n α : ℕ} (hn : n ≠ 0) (hα : 2 ≤ α) :
    2 ^ α ∣ carmichael n.totient ↔
      2 ^ (α + 2) ∣ n.totient ∨
        (∃ p ∈ n.primeFactors, 2 ^ α ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, 2 ^ α ∣ p - 1) := by
  have := prime_pow_dvd_carmichael_totient_iff hn Nat.prime_two (by omega : 1 ≤ α)
  simpa [hα] using this

/-- Exact six-leaf prime divisibility tree for $\lambda(\varphi(n))$, valid for every $n \ne 0$
and every prime $q$ (including $q = 2$). -/
theorem prime_dvd_carmichael_totient_iff {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    q ∣ carmichael n.totient ↔
      q ^ 3 ∣ n ∨
        (∃ p₁ ∈ n.primeFactors, ∃ p₂ ∈ n.primeFactors,
          p₁ ≠ p₂ ∧ q ∣ p₁ - 1 ∧ q ∣ p₂ - 1) ∨
        (q ^ 2 ∣ n ∧ ∃ p ∈ n.primeFactors, q ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, q ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ∣ p - 1) := by
  have h := prime_pow_dvd_carmichael_totient_iff_of_ne_two_or_eq_one hn hq (Or.inr rfl) le_rfl
  simpa [pow_one, Nat.sq_dvd_totient_iff hn hq, or_assoc] using h

/-- Exact four-branch equivalence for $q^\alpha \mid \lambda(\lambda(n))$ at an odd prime
$q \ne 2$ and $\alpha \ge 1$, sharpening
`ArithmeticFunction.prime_pow_dvd_carmichael_carmichael_imp` from
`PaperLib.NumberTheory.Sieve.BrunTitchmarsh` into a biconditional. -/
theorem prime_pow_dvd_carmichael_carmichael_iff_of_odd {n q α : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hq2 : q ≠ 2) (hα : 1 ≤ α) :
    q ^ α ∣ carmichael (carmichael n) ↔
      q ^ (α + 2) ∣ n ∨
        (∃ p ∈ n.primeFactors, q ^ (α + 1) ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, q ^ α ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ^ α ∣ p - 1) := by
  refine ⟨prime_pow_dvd_carmichael_carmichael_imp hn hq hα, ?_⟩
  have hc0 : carmichael n ≠ 0 := carmichael_ne_zero hn
  rw [prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one hc0 hq (Or.inl hq2) hα,
    prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one hn hq (Or.inl hq2) (by omega : 1 ≤ α + 1),
    primeFactors_carmichael_eq_totient n, exists_primeFactors_totient_iff hn]
  intro h
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

/-- Exact four-branch equivalence for $2 \mid \lambda(\lambda(n))$ ($n \ne 0$): note the
$2^4 \mid n$ threshold (refuted at $n = 8$ where $2^3 \mid 8$ yet $2 \nmid \lambda(\lambda(8))$). -/
theorem two_dvd_carmichael_carmichael_iff {n : ℕ} (hn : n ≠ 0) :
    2 ∣ carmichael (carmichael n) ↔
      2 ^ 4 ∣ n ∨
        (∃ p ∈ n.primeFactors, 2 ^ 2 ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, 2 ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, 2 ∣ p - 1) := by
  have hc0 : carmichael n ≠ 0 := carmichael_ne_zero hn
  rw [prime_dvd_carmichael_iff hc0 Nat.prime_two,
    two_pow_dvd_carmichael_iff_of_two_le hn (by decide : 2 ≤ 2),
    primeFactors_carmichael_eq_totient n, exists_primeFactors_totient_iff hn]
  simp only [or_assoc]

/-- Exact four-branch equivalence for $2^\alpha \mid \lambda(\lambda(n))$ when $\alpha \ge 2$:
requires $2^{\alpha + 4} \mid n$ or $2^{\alpha + 2} \mid p - 1$ in the upper branches. -/
theorem two_pow_dvd_carmichael_carmichael_iff_of_two_le {n α : ℕ} (hn : n ≠ 0)
    (hα : 2 ≤ α) :
    2 ^ α ∣ carmichael (carmichael n) ↔
      2 ^ (α + 4) ∣ n ∨
        (∃ p ∈ n.primeFactors, 2 ^ (α + 2) ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, 2 ^ α ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, 2 ^ α ∣ p - 1) := by
  have hc0 : carmichael n ≠ 0 := carmichael_ne_zero hn
  rw [two_pow_dvd_carmichael_iff_of_two_le hc0 hα,
    two_pow_dvd_carmichael_iff_of_two_le hn (by omega : 2 ≤ α + 2),
    primeFactors_carmichael_eq_totient n, exists_primeFactors_totient_iff hn]
  simp only [Nat.add_assoc, or_assoc]

/-- Exact four-leaf prime divisibility characterization for $\lambda(\lambda(n))$ at an odd prime
$q \ne 2$ and $n \ne 0$. -/
theorem prime_dvd_carmichael_carmichael_iff_of_odd {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hq2 : q ≠ 2) :
    q ∣ carmichael (carmichael n) ↔
      q ^ 3 ∣ n ∨
        (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) ∨
        (∃ p ∈ n.primeFactors, q ∣ p - 1 ∧ p ^ 2 ∣ n) ∨
        (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ∣ p - 1) := by
  have := prime_pow_dvd_carmichael_carmichael_iff_of_odd hn hq hq2 le_rfl
  simpa using this

/-- Exact discrepancy characterization for an odd prime $q \ne 2$ dividing $\lambda(\varphi(n))$
but not $\lambda(\lambda(n))$ ($n \ne 0$). -/
theorem dvd_lambda_totient_not_lambda_lambda_iff {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hq2 : q ≠ 2) :
    (q ∣ carmichael n.totient ∧ ¬ q ∣ carmichael (carmichael n)) ↔
      ((∃ p₁ ∈ n.primeFactors, ∃ p₂ ∈ n.primeFactors,
          p₁ ≠ p₂ ∧ q ∣ p₁ - 1 ∧ q ∣ p₂ - 1) ∨
        (q ^ 2 ∣ n ∧ ∃ p ∈ n.primeFactors, q ∣ p - 1)) ∧
      ¬ q ^ 3 ∣ n ∧
      ¬ (∃ p ∈ n.primeFactors, q ^ 2 ∣ p - 1) ∧
      ¬ (∃ p ∈ n.primeFactors, q ∣ p - 1 ∧ p ^ 2 ∣ n) ∧
      ¬ (∃ r ∈ n.primeFactors, ∃ p ∈ (r - 1).primeFactors, q ∣ p - 1) := by
  rw [prime_dvd_carmichael_totient_iff hn hq,
    prime_dvd_carmichael_carmichael_iff_of_odd hn hq hq2]
  constructor
  · rintro ⟨h1 | h2 | h3 | h4 | h5 | h6, hnot⟩
    · exact absurd (Or.inl h1) hnot
    · exact ⟨Or.inl h2, fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr (Or.inl h)),
        fun h ↦ hnot (Or.inr (Or.inr (Or.inl h))), fun h ↦ hnot (Or.inr (Or.inr (Or.inr h)))⟩
    · exact ⟨Or.inr h3, fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr (Or.inl h)),
        fun h ↦ hnot (Or.inr (Or.inr (Or.inl h))), fun h ↦ hnot (Or.inr (Or.inr (Or.inr h)))⟩
    · exact absurd (Or.inr (Or.inl h4)) hnot
    · exact absurd (Or.inr (Or.inr (Or.inl h5))) hnot
    · exact absurd (Or.inr (Or.inr (Or.inr h6))) hnot
  · rintro ⟨h2 | h3, hn1, hn4, hn5, hn6⟩
    · refine ⟨Or.inr (Or.inl h2), ?_⟩
      rintro (h | h | h | h) <;> contradiction
    · refine ⟨Or.inr (Or.inr (Or.inl h3)), ?_⟩
      rintro (h | h | h | h) <;> contradiction

/-- Implication form of the odd-prime discrepancy criterion: if $q \ne 2$ is prime with
$q \mid \lambda(\varphi(n))$ and $q \nmid \lambda(\lambda(n))$, then either $p_1 p_2 \mid n$ for
distinct prime factors $p_1, p_2 \equiv 1 \pmod q$, or $p q^2 \mid n$ for a prime factor
$p \equiv 1 \pmod q$. -/
theorem dvd_lambda_totient_not_lambda_lambda_imp {n q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hφ : q ∣ carmichael n.totient) (hlam : ¬ q ∣ carmichael (carmichael n)) :
    (∃ p₁ ∈ n.primeFactors, ∃ p₂ ∈ n.primeFactors,
        p₁ ≠ p₂ ∧ q ∣ p₁ - 1 ∧ q ∣ p₂ - 1 ∧ p₁ * p₂ ∣ n) ∨
      ∃ p ∈ n.primeFactors, q ∣ p - 1 ∧ p * q ^ 2 ∣ n := by
  have hn : n ≠ 0 := by rintro rfl; exact hlam (by simp)
  rcases ((dvd_lambda_totient_not_lambda_lambda_iff hn hq hq2).mp ⟨hφ, hlam⟩).1 with
    ⟨p₁, hp₁, p₂, hp₂, hne, hq1, hq2p⟩ | ⟨hq2n, p, hp, hqp⟩
  · have hmul : p₁ * p₂ ∣ n :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
        (Nat.prime_of_mem_primeFactors hp₂)).mpr hne).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp₁) (Nat.dvd_of_mem_primeFactors hp₂)
    exact Or.inl ⟨p₁, hp₁, p₂, hp₂, hne, hq1, hq2p, hmul⟩
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq : p ≠ q := by
      rintro rfl
      have h0 := factorization_sub_one_self_eq_zero hq
      have h1 := (hq.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt hq.one_lt)).mp hqp
      omega
    have hcop : p.Coprime (q ^ 2) := ((Nat.coprime_primes hpp hq).mpr hpq).pow_right 2
    exact Or.inr ⟨p, hp, hqp, hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) hq2n⟩

/-! ### BLSS divisibility sandwich and composition identities -/

/-- Prime-factor-contained multiplicative divisibility: whenever every prime factor of $b$ divides
$a$, $\lambda(a b) \mid \lambda(a) \cdot b$. -/
theorem carmichael_mul_dvd_carmichael_mul_of_primeFactors_subset {a b : ℕ}
    (h : b.primeFactors ⊆ a.primeFactors) : carmichael (a * b) ∣ carmichael a * b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  rw [carmichael_dvd_iff_forall_prime_pow hab0]
  intro p hp
  have hpa : p ∈ a.primeFactors := by
    rw [Nat.primeFactors_mul ha0 hb0, Finset.union_eq_left.mpr h] at hp; exact hp
  have hpp := Nat.prime_of_mem_primeFactors hpa
  have he : 1 ≤ a.factorization p :=
    hpp.factorization_pos_of_dvd ha0 (Nat.dvd_of_mem_primeFactors hpa)
  have hfac : (a * b).factorization p = a.factorization p + b.factorization p := by
    rw [Nat.factorization_mul ha0 hb0, add_apply]
  rw [hfac]
  have hpow : carmichael (p ^ (a.factorization p + b.factorization p)) ∣
      carmichael (p ^ a.factorization p) * p ^ b.factorization p := by
    by_cases hp2 : p = 2
    · subst hp2
      by_cases he2 : a.factorization 2 ≤ 2
      · rw [carmichael_two_pow_of_le_two he2]
        by_cases hef2 : a.factorization 2 + b.factorization 2 ≤ 2
        · rw [carmichael_two_pow_of_le_two hef2, ← pow_add]
          exact Nat.pow_dvd_pow 2 (by omega)
        · rw [carmichael_two_pow_of_ne_two (by omega), ← pow_add]
          exact Nat.pow_dvd_pow 2 (by omega)
      · rw [carmichael_two_pow_of_ne_two (by omega), carmichael_two_pow_of_ne_two (by omega),
          ← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
    · rw [carmichael_pow_of_prime_ne_two _ hpp hp2, carmichael_pow_of_prime_ne_two _ hpp hp2,
        Nat.totient_prime_pow hpp (by omega), Nat.totient_prime_pow hpp he]
      have hmul : p ^ (a.factorization p + b.factorization p - 1) * (p - 1) =
          p ^ (a.factorization p - 1) * (p - 1) * p ^ b.factorization p := by
        rw [mul_right_comm, ← pow_add]; congr 2; omega
      exact hmul ▸ dvd_rfl
  exact hpow.trans (mul_dvd_mul (carmichael_dvd (Nat.ordProj_dvd a p)) (Nat.ordProj_dvd b p))

/-- Lower bound of the BLSS divisibility sandwich: $\lambda(\lambda(n)) \mid \lambda(\varphi(n))$
for every $n \in \mathbb{N}$. -/
theorem carmichael_carmichael_dvd_carmichael_totient (n : ℕ) :
    carmichael (carmichael n) ∣ carmichael n.totient :=
  carmichael_dvd (carmichael_dvd_totient n)

/-- Upper bound of the BLSS divisibility sandwich (Banks–Luca–Saidak–Stănică 2005):
$\lambda(\varphi(n)) \mid \lambda(\lambda(n)) \cdot (\varphi(n) / \lambda(n))$ for all
$n \in \mathbb{N}$. -/
theorem carmichael_totient_dvd_carmichael_carmichael_mul_div (n : ℕ) :
    carmichael n.totient ∣ carmichael (carmichael n) * (n.totient / carmichael n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsub : (n.totient / carmichael n).primeFactors ⊆ (carmichael n).primeFactors := by
    rw [primeFactors_carmichael_eq_totient]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (carmichael_dvd_totient n))
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  have hmul : carmichael n * (n.totient / carmichael n) = n.totient :=
    Nat.mul_div_cancel' (carmichael_dvd_totient n)
  simpa only [hmul] using carmichael_mul_dvd_carmichael_mul_of_primeFactors_subset hsub

/-- Division-free form of the BLSS upper bound:
$\lambda(\varphi(n)) \cdot \lambda(n) \mid \lambda(\lambda(n)) \cdot \varphi(n)$ for all
$n \in \mathbb{N}$. -/
theorem carmichael_totient_mul_carmichael_dvd (n : ℕ) :
    carmichael n.totient * carmichael n ∣ carmichael (carmichael n) * n.totient := by
  have hd := mul_dvd_mul_right (carmichael_totient_dvd_carmichael_carmichael_mul_div n)
    (carmichael n)
  rwa [mul_assoc, Nat.div_mul_cancel (carmichael_dvd_totient n)] at hd

/-- Exact quotient divisibility from the BLSS sandwich:
$(\lambda(\varphi(n)) / \lambda(\lambda(n))) \mid (\varphi(n) / \lambda(n))$ for all
$n \in \mathbb{N}$. -/
theorem carmichael_totient_div_carmichael_carmichael_dvd (n : ℕ) :
    carmichael n.totient / carmichael (carmichael n) ∣ n.totient / carmichael n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpos : 0 < carmichael (carmichael n) := carmichael_pos (carmichael_ne_zero hn)
  have hd := carmichael_totient_dvd_carmichael_carmichael_mul_div n
  rw [← Nat.mul_div_cancel' (carmichael_carmichael_dvd_carmichael_totient n)] at hd
  exact (mul_dvd_mul_iff_left hpos.ne').mp hd

/-- Exact BLSS identity linking iterated Euler totients and $\varphi(\lambda(n))$:
$\varphi(\varphi(n)) = \varphi(\lambda(n)) \cdot (\varphi(n) / \lambda(n))$ for all
$n \in \mathbb{N}$. -/
theorem totient_totient_eq_totient_carmichael_mul_div (n : ℕ) :
    n.totient.totient = (carmichael n).totient * (n.totient / carmichael n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsub : (n.totient / carmichael n).primeFactors ⊆ (carmichael n).primeFactors := by
    rw [primeFactors_carmichael_eq_totient]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (carmichael_dvd_totient n))
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  calc n.totient.totient
      = (carmichael n * (n.totient / carmichael n)).totient := by
          rw [Nat.mul_div_cancel' (carmichael_dvd_totient n)]
    _ = (n.totient / carmichael n) * (carmichael n).totient :=
          Nat.totient_mul_of_primeFactors_subset hsub
    _ = (carmichael n).totient * (n.totient / carmichael n) :=
          mul_comm _ _

/-- Division-free BLSS identity:
$\varphi(\varphi(n)) \cdot \lambda(n) = \varphi(\lambda(n)) \cdot \varphi(n)$ for all
$n \in \mathbb{N}$. -/
theorem totient_totient_mul_carmichael_eq (n : ℕ) :
    n.totient.totient * carmichael n = (carmichael n).totient * n.totient := by
  rw [totient_totient_eq_totient_carmichael_mul_div n, mul_assoc,
    Nat.div_mul_cancel (carmichael_dvd_totient n)]

/-- Exact prime-power multiplicity of the quotient $\varphi(n) / \lambda(n)$ for $n \ne 0$:
$\nu_q(\varphi(n) / \lambda(n)) = \nu_q(\varphi(n)) - \nu_q(\lambda(n))$. -/
theorem factorization_totient_div_carmichael (n q : ℕ) :
    (n.totient / carmichael n).factorization q =
      n.totient.factorization q - (carmichael n).factorization q := by
  rw [Nat.factorization_div (carmichael_dvd_totient n), Finsupp.tsub_apply]

/-- Lower valuation bound: $\nu_q(\lambda(\lambda(n))) \le \nu_q(\lambda(\varphi(n)))$ for all
$n \ne 0$ and $q \in \mathbb{N}$. -/
theorem factorization_carmichael_carmichael_le {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    (carmichael (carmichael n)).factorization q ≤ (carmichael n.totient).factorization q :=
  Nat.factorization_le_iff_dvd (carmichael_ne_zero (carmichael_ne_zero hn))
    (carmichael_ne_zero (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne') |>.mpr
    (carmichael_carmichael_dvd_carmichael_totient n) q

/-- Upper valuation bound from the BLSS sandwich:
$\nu_q(\lambda(\varphi(n))) \le \nu_q(\lambda(\lambda(n))) + (\nu_q(\varphi(n)) -
\nu_q(\lambda(n)))$ for all $n \ne 0$ and $q \in \mathbb{N}$. -/
theorem factorization_carmichael_totient_le {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    (carmichael n.totient).factorization q ≤
      (carmichael (carmichael n)).factorization q +
        (n.totient.factorization q - (carmichael n).factorization q) := by
  have hφ0 : n.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  have hdiv0 : n.totient / carmichael n ≠ 0 :=
    (Nat.div_pos (carmichael_le_totient n) (carmichael_pos hn)).ne'
  have hle := (Nat.factorization_le_iff_dvd (carmichael_ne_zero hφ0)
    (mul_ne_zero (carmichael_ne_zero (carmichael_ne_zero hn)) hdiv0)).mpr
    (carmichael_totient_dvd_carmichael_carmichael_mul_div n) q
  rw [Nat.factorization_mul (carmichael_ne_zero (carmichael_ne_zero hn)) hdiv0,
    add_apply, factorization_totient_div_carmichael n q] at hle
  exact hle

/-- Exact valuation identity for $\varphi(\varphi(n))$ vs $\varphi(\lambda(n))$ ($n \ne 0$):
$\nu_q(\varphi(\varphi(n))) = \nu_q(\varphi(\lambda(n))) + (\nu_q(\varphi(n)) -
\nu_q(\lambda(n)))$. -/
theorem factorization_totient_totient_eq {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    n.totient.totient.factorization q =
      (carmichael n).totient.factorization q +
        (n.totient.factorization q - (carmichael n).factorization q) := by
  have hdiv0 : n.totient / carmichael n ≠ 0 :=
    (Nat.div_pos (carmichael_le_totient n) (carmichael_pos hn)).ne'
  have hφc0 : (carmichael n).totient ≠ 0 := (Nat.totient_pos.mpr (carmichael_pos hn)).ne'
  rw [totient_totient_eq_totient_carmichael_mul_div n, Nat.factorization_mul hφc0 hdiv0,
    add_apply, factorization_totient_div_carmichael n q]

/-- `padicValNat` form of the BLSS valuation sandwich:
$\nu_q(\lambda(\varphi(n))) - \nu_q(\lambda(\lambda(n))) \le
\nu_q(\varphi(n)) - \nu_q(\lambda(n))$ for every $n \ne 0$ and prime $q$. -/
theorem padicValNat_carmichael_totient_sub_le {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) :
    padicValNat q (carmichael n.totient) - padicValNat q (carmichael (carmichael n)) ≤
      padicValNat q n.totient - padicValNat q (carmichael n) := by
  simp only [Nat.padicValNat_def, ← Nat.factorization_def _ hq]
  have h := factorization_carmichael_totient_le hn q
  omega

/-- Monotonicity inequality $\lambda(\lambda(n)) \le \lambda(\varphi(n))$ for all
$n \in \mathbb{N}$. -/
theorem carmichael_carmichael_le_carmichael_totient (n : ℕ) :
    carmichael (carmichael n) ≤ carmichael n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact Nat.le_of_dvd (carmichael_pos (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne')
    (carmichael_carmichael_dvd_carmichael_totient n)

/-- Quotient inequality $\lambda(\varphi(n)) / \lambda(\lambda(n)) \le \varphi(n) / \lambda(n)$
for all $n \in \mathbb{N}$. -/
theorem carmichael_totient_div_le (n : ℕ) :
    carmichael n.totient / carmichael (carmichael n) ≤ n.totient / carmichael n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact Nat.le_of_dvd (Nat.div_pos (carmichael_le_totient n) (carmichael_pos hn))
    (carmichael_totient_div_carmichael_carmichael_dvd n)

/-! ### Sharpness counterexamples and concrete witnesses -/

private lemma carmichael_six : carmichael 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, carmichael_two_mul_of_odd (by decide)]
  exact carmichael_of_prime (by decide)

private lemma carmichael_nine : carmichael 9 = 6 := by
  rw [show (9 : ℕ) = 3 ^ 2 from rfl, carmichael_prime_pow_eq (by decide) (by decide)]
  decide

private lemma carmichael_fifteen : carmichael 15 = 4 := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, carmichael_mul (by decide),
    carmichael_of_prime (by decide), carmichael_of_prime (by decide)]
  decide

private lemma carmichael_sixteen : carmichael 16 = 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl, carmichael_two_pow_of_ne_two (by decide)]
  decide

private lemma carmichael_sixtyThree : carmichael 63 = 6 := by
  rw [show (63 : ℕ) = 9 * 7 from rfl, carmichael_mul (by decide), carmichael_nine,
    carmichael_of_prime (by decide)]
  decide

private lemma carmichael_thirtySix : carmichael 36 = 6 := by
  rw [show (36 : ℕ) = 4 * 9 from rfl, carmichael_mul (by decide), carmichael_four,
    carmichael_nine]
  decide

private lemma carmichael_seventyTwo : carmichael 72 = 6 := by
  rw [show (72 : ℕ) = 8 * 9 from rfl, carmichael_mul (by decide), carmichael_eight,
    carmichael_nine]
  decide

/-- Sharpness witness at $n = 8, q = 2$: although $2^3 \mid 8$, we have
$\lambda(\lambda(8)) = \lambda(2) = 1$, so $2 \nmid \lambda(\lambda(8))$ (showing $q \ne 2$ is
essential in `ArithmeticFunction.prime_dvd_carmichael_carmichael_iff_of_odd` and
`ArithmeticFunction.dvd_lambda_totient_not_lambda_lambda_imp`). -/
theorem not_two_dvd_carmichael_carmichael_eight : ¬ 2 ∣ carmichael (carmichael 8) := by
  rw [carmichael_eight, carmichael_two]; decide

/-- Companion witness at $n = 8$: $2 \mid \lambda(\varphi(8)) = \lambda(4) = 2$. -/
theorem two_dvd_carmichael_totient_eight : 2 ∣ carmichael (8 : ℕ).totient := by
  have hφ : (8 : ℕ).totient = 4 := by decide
  rw [hφ, carmichael_four]

/-- Evaluation $\lambda(\varphi(15)) = \lambda(8) = 2$. -/
theorem carmichael_totient_fifteen : carmichael (15 : ℕ).totient = 2 := by
  have hφ : (15 : ℕ).totient = 8 := by decide
  rw [hφ, carmichael_eight]

/-- Sharpness witness at $n = 15, q = 2, \alpha = 2$: $2^3 \mid \varphi(15) = 8$, yet
$2^2 \nmid \lambda(\varphi(15)) = 2$. -/
theorem not_four_dvd_carmichael_totient_fifteen : ¬ 2 ^ 2 ∣ carmichael (15 : ℕ).totient := by
  rw [carmichael_totient_fifteen]; decide

/-- Universal refutation showing the $2^{\alpha + 2} \mid \varphi(n)$ threshold begins at
$\alpha = 2$: $2^3 \mid \varphi(n)$ does not imply $2^2 \mid \lambda(\varphi(n))$ for all
$n \ne 0$ (witnessed at $n = 15$). -/
theorem not_forall_two_sq_dvd_carmichael_totient_of_cube :
    ¬ ∀ n : ℕ, n ≠ 0 → 2 ^ 3 ∣ n.totient → 2 ^ 2 ∣ carmichael n.totient := fun h ↦
  not_four_dvd_carmichael_totient_fifteen (h 15 (by decide) (by decide))

/-- Composite equality witness in the $\lambda(\varphi(n))$ vs $\varphi(\lambda(n))$ comparison:
at $n = 15$, $\lambda(\varphi(15)) = 2 = \varphi(\lambda(15))$. -/
theorem carmichael_totient_fifteen_eq_totient_carmichael :
    carmichael (15 : ℕ).totient = (carmichael 15).totient := by
  rw [carmichael_totient_fifteen, carmichael_fifteen]; decide

/-- Strict inequality witness $\lambda(\varphi(17)) = 4 < 8 = \varphi(\lambda(17))$. -/
theorem carmichael_totient_seventeen_lt_totient_carmichael :
    carmichael (17 : ℕ).totient < (carmichael 17).totient := by
  have hφ17 : (17 : ℕ).totient = 16 := Nat.totient_prime (by decide)
  have hlam17 : carmichael 17 = 16 := carmichael_of_prime (by decide)
  rw [hφ17, carmichael_sixteen, hlam17]; decide

/-- Opposite strict inequality witness $\varphi(\lambda(63)) = 2 < 6 = \lambda(\varphi(63))$. -/
theorem totient_carmichael_sixtyThree_lt_carmichael_totient :
    (carmichael 63).totient < carmichael (63 : ℕ).totient := by
  have hφ63 : (63 : ℕ).totient = 36 := by decide
  rw [hφ63, carmichael_thirtySix, carmichael_sixtyThree]; decide

/-- Witness at $n = 7, q = 3$: $7 \equiv 1 \pmod 3$ divides $7$, yet
$3 \nmid \lambda(\lambda(7)) = 2$ (showing the first-level branch requires $p \mid \lambda(n)$,
not $p \mid n$). -/
theorem not_three_dvd_carmichael_carmichael_seven : ¬ 3 ∣ carmichael (carmichael 7) := by
  rw [carmichael_of_prime (by decide : Nat.Prime 7), carmichael_six]; decide

/-- Witness at $n = 29, q = 3$: $3 \mid \lambda(\lambda(29)) = 6$ via $7 \mid \lambda(29) = 28$,
even though $3^2 \nmid \lambda(29)$ and no prime congruent to $1 \pmod 3$ divides $29$. -/
theorem three_dvd_carmichael_carmichael_twentyNine : 3 ∣ carmichael (carmichael 29) := by
  have h28 : carmichael 28 = 6 := by
    rw [show (28 : ℕ) = 4 * 7 from rfl, carmichael_mul (by decide), carmichael_four,
      carmichael_of_prime (by decide)]
    decide
  rw [carmichael_of_prime (by decide : Nat.Prime 29), h28]; decide

/-- Active witness at $n = 63 = 3^2 \cdot 7$ for the $p q^2 \mid n$ discrepancy branch:
$3 \mid \lambda(\varphi(63)) = 6$ and $3 \nmid \lambda(\lambda(63)) = 2$. -/
theorem three_dvd_carmichael_totient_sixtyThree_and_not_iter :
    3 ∣ carmichael (63 : ℕ).totient ∧ ¬ 3 ∣ carmichael (carmichael 63) := by
  have hφ63 : (63 : ℕ).totient = 36 := by decide
  rw [hφ63, carmichael_thirtySix, carmichael_sixtyThree, carmichael_six]
  exact ⟨by decide, by decide⟩

/-- Active witness at $n = 91 = 7 \cdot 13$ for the $p_1 p_2 \mid n$ discrepancy branch:
$3 \mid \lambda(\varphi(91)) = 6$ and $3 \nmid \lambda(\lambda(91)) = 2$. -/
theorem three_dvd_carmichael_totient_ninetyOne_and_not_iter :
    3 ∣ carmichael (91 : ℕ).totient ∧ ¬ 3 ∣ carmichael (carmichael 91) := by
  have hφ91 : (91 : ℕ).totient = 72 := by decide
  have hlam91 : carmichael 91 = 12 := by
    rw [show (91 : ℕ) = 7 * 13 from rfl, carmichael_mul (by decide),
      carmichael_of_prime (by decide), carmichael_of_prime (by decide)]
    decide
  have hlam12 : carmichael 12 = 2 := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, carmichael_mul (by decide), carmichael_four,
      carmichael_of_prime (by decide)]
    decide
  rw [hφ91, carmichael_seventyTwo, hlam91, hlam12]
  exact ⟨by decide, by decide⟩

/-- Non-exclusivity witness at $n = 551 = 19 \cdot 29$: $\lambda(551) = 252$ satisfies both
$3^2 \mid \lambda(551)$ and $7 \mid \lambda(551)$ with $7 \equiv 1 \pmod 3$. -/
theorem nine_dvd_carmichael_551_and_seven_dvd :
    3 ^ 2 ∣ carmichael 551 ∧ 7 ∣ carmichael 551 := by
  have h551 : carmichael 551 = 252 := by
    rw [show (551 : ℕ) = 19 * 29 from rfl, carmichael_mul (by decide),
      carmichael_of_prime (by decide), carmichael_of_prime (by decide)]
    decide
  rw [h551]; exact ⟨by decide, by decide⟩

end ArithmeticFunction

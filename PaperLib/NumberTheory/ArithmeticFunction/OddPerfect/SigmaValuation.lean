module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.Data.Nat.ExactDivisor
public import TauCeti.Data.ZMod.OrderOf

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import Mathlib.NumberTheory.Multiplicity

/-!
# $\ell$-Adic Valuation and Exact Divisors of Prime-Power Divisor Sums

This module develops the $q$-adic valuation, exact-divisor (`∥`), and prime-power divisibility
theory of $\sigma_1(p^c)$ for primes $p$ and $q$ (G. G. Dandapat, J. L. Hunsucker, and
C. Pomerance, *Pacific J. Math.* 57 (1975), 359–364), building on Lifting the Exponent
(`PaperLib.NumberTheory.Cyclotomic.LiftingExponent`), geometric-sum divisor identities
(`PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct`), exact divisors
(`TauCeti.Data.Nat.ExactDivisor`), and multiplicative orders modulo $q$
(`TauCeti.Data.ZMod.OrderOf`).

For natural numbers $q$ and $p$, `Nat.multOrderPadicVal q p` denotes the $q$-adic valuation
$v_q(p^d - 1)$ at the multiplicative order $d = \mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p)$
(written $a_q(p)$ in Dandapat–Hunsucker–Pomerance 1975). For an odd prime $q \ne 2$ and any prime
$p$:
* When $p \equiv 1 \pmod q$, $v_q(\sigma_1(p^c)) = v_q(c + 1)$, so $q^b \parallel \sigma_1(p^c)
  \iff q^b \parallel c + 1$ and $q^b \mid \sigma_1(p^c) \iff q^b \mid c + 1$ for all $b, c$.
* When $p \not\equiv 1 \pmod q$, $q \mid \sigma_1(p^c) \iff
  \mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$, and
  $v_q(\sigma_1(p^c)) = a_q(p) + v_q(c + 1)$ whenever
  $\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$ (and $0$ otherwise), yielding sharp
  exact-divisor and prime-power divisibility characterizations across all positive exponents $b$.

## Main declarations

- `Nat.multOrderPadicVal`, `Nat.multOrderPadicVal_def`, `Nat.multOrderPadicVal_pos`,
  `Nat.multOrderPadicVal_eq_factorization`, `Nat.isExactDivisor_pow_multOrderPadicVal`:
  $q$-adic valuation $a_q(p) = v_q(p^{\mathrm{ord}_q(p)} - 1)$ and exact-divisor property.
- `Nat.orderOf_natCast_pos_of_prime_ne`, `Nat.orderOf_natCast_dvd_sub_one_of_prime_ne`,
  `Nat.coprime_orderOf_natCast_of_prime_ne`, `Nat.orderOf_natCast_eq_one_iff_modEq_one`:
  multiplicative order properties of a prime modulo a distinct prime.
- `Nat.padicValNat_sigma_one_prime_pow_of_modEq_one`,
  `Nat.isExactDivisor_pow_sigma_one_prime_pow_of_modEq_one`,
  `Nat.pow_dvd_sigma_one_prime_pow_iff_of_modEq_one`,
  `Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one`: Dandapat–Hunsucker–Pomerance valuation,
  exact-divisor, and divisibility equivalences in the congruent case $p \equiv 1 \pmod q$.
- `Nat.dvd_sigma_one_prime_pow_iff_orderOf_dvd`,
  `Nat.padicValNat_sigma_one_prime_pow_of_not_modEq_one`,
  `Nat.isExactDivisor_pow_sigma_one_prime_pow_of_not_modEq_one`,
  `Nat.isExactDivisor_pow_sigma_one_prime_pow_iff_isExactDivisor_of_lt`,
  `Nat.isExactDivisor_pow_multOrderPadicVal_sigma_one_prime_pow_iff`,
  `Nat.pow_dvd_sigma_one_prime_pow_iff_of_not_modEq_one`: Dandapat–Hunsucker–Pomerance valuation,
  sharp exact-divisor, and divisibility characterizations when $p \not\equiv 1 \pmod q$.
- `Nat.orderOf_five_zmod_three`, `Nat.multOrderPadicVal_three_five`,
  `Nat.padicValNat_three_sigma_one_five_pow_five`,
  `Nat.padicValNat_three_sigma_one_five_pow_seventeen`,
  `Nat.padicValNat_three_sigma_one_seven_pow_eight`,
  `Nat.padicValNat_two_sigma_one_three_pow_one_ne`: concrete evaluations and dyadic sharpness
  witness.

## References

* Luis H. Gallardo, Olivier Rahavandrainy, *On odd perfect numbers of special forms*,
  arXiv:2304.04109 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

section MultOrderPadicVal

/-- For natural numbers `q` and `p`, `Nat.multOrderPadicVal q p` is the `q`-adic valuation
`padicValNat q (p ^ orderOf (p : ZMod q) - 1)` of `p ^ d - 1`, where `d = orderOf (p : ZMod q)`
is the multiplicative order of `p` modulo `q` (denoted $a_q(p)$ in Dandapat–Hunsucker–Pomerance
1975). -/
noncomputable def multOrderPadicVal (q p : ℕ) : ℕ :=
  padicValNat q (p ^ orderOf (p : ZMod q) - 1)

/-- Definitional unfolding of `Nat.multOrderPadicVal`. -/
theorem multOrderPadicVal_def (q p : ℕ) :
    multOrderPadicVal q p = padicValNat q (p ^ orderOf (p : ZMod q) - 1) := by
  rfl

@[simp, grind =]
theorem multOrderPadicVal_zero_left (p : ℕ) : multOrderPadicVal 0 p = 0 := by
  rw [multOrderPadicVal_def, padicValNat_def, multiplicity_zero_left]

@[simp, grind =]
theorem multOrderPadicVal_one_left (p : ℕ) : multOrderPadicVal 1 p = 0 := by
  rw [multOrderPadicVal_def, padicValNat_def, multiplicity_one_left]

@[simp, grind =]
theorem multOrderPadicVal_one_right (q : ℕ) : multOrderPadicVal q 1 = 0 := by
  rw [multOrderPadicVal_def, one_pow, Nat.sub_self, padicValNat_def, multiplicity_zero_right]

/-- For distinct primes $p \ne q$, the multiplicative order of $p$ in $\mathbb{Z}/q\mathbb{Z}$
divides $q - 1$. -/
theorem orderOf_natCast_dvd_sub_one_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : orderOf (p : ZMod q) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hndvd : ¬ q ∣ p := fun h ↦ hpq ((prime_dvd_prime_iff_eq hq hp).mp h).symm
  exact ZMod.orderOf_dvd_card_sub_one (mt (ZMod.natCast_eq_zero_iff p q).mp hndvd)

/-- For distinct primes $p \ne q$, the multiplicative order of $p$ in $\mathbb{Z}/q\mathbb{Z}$ is
strictly positive. -/
theorem orderOf_natCast_pos_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    0 < orderOf (p : ZMod q) :=
  pos_of_dvd_of_pos (orderOf_natCast_dvd_sub_one_of_prime_ne hp hq hpq)
    (Nat.sub_pos_of_lt hq.one_lt)

/-- For distinct primes $p \ne q$, $q$ is coprime to the multiplicative order of $p$ in
$\mathbb{Z}/q\mathbb{Z}$. -/
theorem coprime_orderOf_natCast_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : q.Coprime (orderOf (p : ZMod q)) := by
  refine hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have hle := le_of_dvd (Nat.sub_pos_of_lt hq.one_lt)
    (hdvd.trans (orderOf_natCast_dvd_sub_one_of_prime_ne hp hq hpq))
  have hlt := hq.one_lt
  omega

/-- The multiplicative order of $(p : \mathbb{Z}/q\mathbb{Z})$ equals $1$ if and only if
$p \equiv 1 \pmod q$. -/
theorem orderOf_natCast_eq_one_iff_modEq_one {p q : ℕ} :
    orderOf (p : ZMod q) = 1 ↔ p ≡ 1 [MOD q] :=
  orderOf_eq_one_iff.trans (by simpa using ZMod.natCast_eq_natCast_iff p 1 q)

/-- When $p \equiv 1 \pmod q$, `Nat.multOrderPadicVal q p` reduces to `padicValNat q (p - 1)`. -/
theorem multOrderPadicVal_eq_padicValNat_sub_one_of_modEq_one {p q : ℕ} (hmod : p ≡ 1 [MOD q]) :
    multOrderPadicVal q p = padicValNat q (p - 1) := by
  rw [multOrderPadicVal_def, orderOf_natCast_eq_one_iff_modEq_one.mpr hmod, pow_one]

/-- For distinct primes $p \ne q$, `1 ≤ Nat.multOrderPadicVal q p`. -/
theorem multOrderPadicVal_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    1 ≤ multOrderPadicVal q p := by
  have : Fact q.Prime := ⟨hq⟩
  have hd_pos := orderOf_natCast_pos_of_prime_ne hp hq hpq
  have hne : p ^ orderOf (p : ZMod q) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt hd_pos.ne')
  have hdvd : q ∣ p ^ orderOf (p : ZMod q) - 1 :=
    (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hp.pos _).mpr dvd_rfl
  rw [multOrderPadicVal_def, padicValNat_def]
  exact one_le_multiplicity_of_dvd hne hdvd

/-- For a prime $q$ and any $p \in \mathbb{N}$, `Nat.multOrderPadicVal q p` equals the multiplicity
of $q$ in the prime factorization of $p^{\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p)} - 1$. -/
theorem multOrderPadicVal_eq_factorization {q p : ℕ} (hq : q.Prime) :
    multOrderPadicVal q p = (p ^ orderOf (p : ZMod q) - 1).factorization q := by
  rw [multOrderPadicVal_def, padicValNat_def, factorization_def _ hq]

/-- For a prime $q$ and any $p \in \mathbb{N}$, $q^{a_q(p)}$ is an exact divisor of
$p^{\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p)} - 1$. -/
theorem isExactDivisor_pow_multOrderPadicVal {q p : ℕ} (hq : q.Prime) :
    q ^ multOrderPadicVal q p ∥ p ^ orderOf (p : ZMod q) - 1 := by
  rw [multOrderPadicVal_eq_factorization hq]
  exact TauCeti.Nat.isExactDivisor_primePow

end MultOrderPadicVal

section PomeranceSigmaValuation

private lemma sigma_one_prime_pow_ne_zero {p : ℕ} (hp : p.Prime) (c : ℕ) :
    σ 1 (p ^ c) ≠ 0 :=
  (ArithmeticFunction.sigma_pos 1 (p ^ c) (pow_ne_zero c hp.ne_zero)).ne'

private lemma padicValNat_mul_of_prime {q a b : ℕ} (hq : q.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat q (a * b) = padicValNat q a + padicValNat q b := by
  have : Fact q.Prime := ⟨hq⟩
  simp only [padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private lemma padicValNat_eq_zero_of_not_dvd' {q n : ℕ} (h : ¬ q ∣ n) : padicValNat q n = 0 := by
  rw [padicValNat_def, multiplicity_eq_zero_of_not_dvd h]

private lemma padicValNat_sub_one_add_sigma_one_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (c : ℕ) :
    padicValNat q (p - 1) + padicValNat q (σ 1 (p ^ c)) = padicValNat q (p ^ (c + 1) - 1) := by
  rw [← padicValNat_mul_of_prime hq (Nat.sub_ne_zero_of_lt hp.one_lt)
      (sigma_one_prime_pow_ne_zero hp c),
    mul_pred_sigma_one_prime_pow hp c]

private lemma prime_pow_dvd_iff_le_padicValNat {q b n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    q ^ b ∣ n ↔ b ≤ padicValNat q n := by
  have : Fact q.Prime := ⟨hq⟩
  rw [padicValNat_def]
  exact multiplicity_dvd_iff_le hn

private lemma isExactDivisor_prime_pow_iff_padicValNat_eq {q b n : ℕ} (hq : q.Prime)
    (hb : b ≠ 0) (hn : n ≠ 0) :
    (q ^ b ∥ n) ↔ padicValNat q n = b := by
  rw [isExactDivisor_prime_pow_iff_factorization_eq hq hb hn, factorization_def _ hq,
    ← padicValNat_def]

/-- Dandapat–Hunsucker–Pomerance valuation formula (congruent case): for a prime $p$, an odd prime
$q \ne 2$ with $p \equiv 1 \pmod q$, and any $c \in \mathbb{N}$,
$v_q(\sigma_1(p^c)) = v_q(c + 1)$. -/
theorem padicValNat_sigma_one_prime_pow_of_modEq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hmod : p ≡ 1 [MOD q]) (c : ℕ) :
    padicValNat q (σ 1 (p ^ c)) = padicValNat q (c + 1) := by
  have hdvd : lteModulus q ∣ p - 1 := by
    rw [lteModulus_of_ne_two hq2]
    exact (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
  have hlte :=
    padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hq hp.two_le (by omega : 1 ≤ c + 1) hdvd
  have hsum := padicValNat_sub_one_add_sigma_one_prime_pow hp hq c
  omega

/-- Dandapat–Hunsucker–Pomerance exact-divisor criterion (congruent case): for a prime $p$, an odd
prime $q \ne 2$ with $p \equiv 1 \pmod q$, and all $b, c \in \mathbb{N}$,
$q^b \parallel \sigma_1(p^c) \iff q^b \parallel c + 1$. -/
theorem isExactDivisor_pow_sigma_one_prime_pow_of_modEq_one {p q b c : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hq2 : q ≠ 2) (hmod : p ≡ 1 [MOD q]) :
    (q ^ b ∥ σ 1 (p ^ c)) ↔ (q ^ b ∥ c + 1) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [isExactDivisor_prime_pow_iff_padicValNat_eq hq hb (sigma_one_prime_pow_ne_zero hp c),
      isExactDivisor_prime_pow_iff_padicValNat_eq hq hb (Nat.succ_ne_zero c),
      padicValNat_sigma_one_prime_pow_of_modEq_one hp hq hq2 hmod c]

/-- Prime-power divisibility of $\sigma_1(p^c)$ in the congruent case $p \equiv 1 \pmod q$
($q \ne 2$ prime): $q^b \mid \sigma_1(p^c) \iff q^b \mid c + 1$ for all $b, c \in \mathbb{N}$. -/
theorem pow_dvd_sigma_one_prime_pow_iff_of_modEq_one {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hmod : p ≡ 1 [MOD q]) :
    q ^ b ∣ σ 1 (p ^ c) ↔ q ^ b ∣ c + 1 := by
  rw [prime_pow_dvd_iff_le_padicValNat hq (sigma_one_prime_pow_ne_zero hp c),
    prime_pow_dvd_iff_le_padicValNat hq (Nat.succ_ne_zero c),
    padicValNat_sigma_one_prime_pow_of_modEq_one hp hq hq2 hmod c]

/-- Prime divisibility of $\sigma_1(p^c)$ in the congruent case $p \equiv 1 \pmod q$ ($q \ne 2$
prime): $q \mid \sigma_1(p^c) \iff q \mid c + 1$. -/
theorem dvd_sigma_one_prime_pow_iff_of_modEq_one {p q c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hmod : p ≡ 1 [MOD q]) :
    q ∣ σ 1 (p ^ c) ↔ q ∣ c + 1 := by
  simpa using pow_dvd_sigma_one_prime_pow_iff_of_modEq_one (b := 1) (c := c) hp hq hq2 hmod

/-- Prime divisibility of $\sigma_1(p^c)$ in the non-congruent case $p \not\equiv 1 \pmod q$: for
primes $p, q$ with $p \not\equiv 1 \pmod q$, $q \mid \sigma_1(p^c)$ if and only if
$\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$. -/
theorem dvd_sigma_one_prime_pow_iff_orderOf_dvd {p q c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hmod : ¬ p ≡ 1 [MOD q]) :
    q ∣ σ 1 (p ^ c) ↔ orderOf (p : ZMod q) ∣ c + 1 := by
  have hndvd : ¬ q ∣ p - 1 := fun h ↦ hmod ((Nat.modEq_iff_dvd' hp.one_le).mpr h).symm
  have hcop : q.Coprime (p - 1) := hq.coprime_iff_not_dvd.mpr hndvd
  rw [← ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hp.pos (c + 1),
    ← mul_pred_sigma_one_prime_pow hp c]
  exact ⟨fun h ↦ dvd_mul_of_dvd_right h (p - 1), hcop.dvd_of_dvd_mul_left⟩

/-- Dandapat–Hunsucker–Pomerance valuation formula (non-congruent case): for a prime $p$, an odd
prime $q \ne 2$ with $p \not\equiv 1 \pmod q$, and any $c \in \mathbb{N}$,
$v_q(\sigma_1(p^c)) = a_q(p) + v_q(c + 1)$ if
$\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$, and $0$ otherwise. -/
theorem padicValNat_sigma_one_prime_pow_of_not_modEq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q]) (c : ℕ) :
    padicValNat q (σ 1 (p ^ c)) =
      if orderOf (p : ZMod q) ∣ c + 1 then
        multOrderPadicVal q p + padicValNat q (c + 1)
      else 0 := by
  split_ifs with hdvd
  · set d := orderOf (p : ZMod q)
    have hd_pos : 1 ≤ d := pos_of_dvd_of_pos hdvd (Nat.succ_pos c)
    have hndvd_sub : ¬ q ∣ p - 1 := fun h ↦ hmod ((Nat.modEq_iff_dvd' hp.one_le).mpr h).symm
    have hval_sub : padicValNat q (p - 1) = 0 := padicValNat_eq_zero_of_not_dvd' hndvd_sub
    have hsum := padicValNat_sub_one_add_sigma_one_prime_pow hp hq c
    rw [hval_sub, zero_add] at hsum
    have hq_pd : q ∣ p ^ d - 1 :=
      (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hp.pos d).mpr dvd_rfl
    have hlte_pd : lteModulus q ∣ p ^ d - 1 := by rwa [lteModulus_of_ne_two hq2]
    rw [hsum, padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one hq hp.two_le (Nat.succ_pos c)
      hlte_pd hdvd, ← multOrderPadicVal_def]
    have hqp : p ≠ q := fun heq ↦ by
      subst heq
      have h1 : p ∣ p ^ d - (p ^ d - 1) := Nat.dvd_sub (dvd_pow_self p (by omega)) hq_pd
      rw [Nat.sub_sub_self (one_le_pow₀ hp.one_le)] at h1
      exact hp.not_dvd_one h1
    have hndvd_d : ¬ q ∣ d :=
      hq.coprime_iff_not_dvd.mp (coprime_orderOf_natCast_of_prime_ne hp hq hqp)
    have hdiv_ne : (c + 1) / d ≠ 0 :=
      (Nat.div_pos (le_of_dvd (Nat.succ_pos c) hdvd) hd_pos).ne'
    have hval_c : padicValNat q (c + 1) = padicValNat q ((c + 1) / d) := by
      conv_lhs => rw [← Nat.div_mul_cancel hdvd]
      rw [padicValNat_mul_of_prime hq hdiv_ne (by omega),
        padicValNat_eq_zero_of_not_dvd' hndvd_d, add_zero]
    rw [hval_c]
  · exact padicValNat_eq_zero_of_not_dvd'
      (mt (dvd_sigma_one_prime_pow_iff_orderOf_dvd hp hq hmod).mp hdvd)

/-- Sharp Dandapat–Hunsucker–Pomerance exact-divisor criterion (non-congruent case): for a prime
$p$, an odd prime $q \ne 2$ with $p \not\equiv 1 \pmod q$, $b \ge 1$, and any $c \in \mathbb{N}$,
$q^b \parallel \sigma_1(p^c)$ holds iff $a_q(p) \le b$,
$\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$, and $v_q(c + 1) = b - a_q(p)$. -/
theorem isExactDivisor_pow_sigma_one_prime_pow_of_not_modEq_one {p q b c : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q]) (hb : 1 ≤ b) :
    (q ^ b ∥ σ 1 (p ^ c)) ↔
      multOrderPadicVal q p ≤ b ∧
        orderOf (p : ZMod q) ∣ c + 1 ∧
        padicValNat q (c + 1) = b - multOrderPadicVal q p := by
  rw [isExactDivisor_prime_pow_iff_padicValNat_eq hq (by omega) (sigma_one_prime_pow_ne_zero hp c),
    padicValNat_sigma_one_prime_pow_of_not_modEq_one hp hq hq2 hmod c]
  split_ifs with hdvd
  · refine ⟨fun h ↦ ⟨by omega, hdvd, by omega⟩, fun ⟨_, _, h⟩ ↦ by omega⟩
  · exact ⟨fun h ↦ absurd h (by omega), fun ⟨_, h, _⟩ ↦ absurd h hdvd⟩

/-- Exact-divisor criterion when $a_q(p) < b$: for a prime $p$, an odd prime $q \ne 2$ with
$p \not\equiv 1 \pmod q$, and $a_q(p) < b$, $q^b \parallel \sigma_1(p^c)$ holds iff
$\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$ and $q^{b - a_q(p)} \parallel c + 1$. -/
theorem isExactDivisor_pow_sigma_one_prime_pow_iff_isExactDivisor_of_lt {p q b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q])
    (hlt : multOrderPadicVal q p < b) :
    (q ^ b ∥ σ 1 (p ^ c)) ↔
      orderOf (p : ZMod q) ∣ c + 1 ∧ (q ^ (b - multOrderPadicVal q p) ∥ c + 1) := by
  rw [isExactDivisor_pow_sigma_one_prime_pow_of_not_modEq_one hp hq hq2 hmod (by omega),
    isExactDivisor_prime_pow_iff_padicValNat_eq hq (by omega) (Nat.succ_ne_zero c)]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hlt.le, h1, h2⟩⟩

/-- Boundary exact-divisor criterion at $b = a_q(p)$ for distinct primes $p \ne q$ with $q \ne 2$
and $p \not\equiv 1 \pmod q$: $q^{a_q(p)} \parallel \sigma_1(p^c)$ holds iff
$\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$ and $q \nmid c + 1$. -/
theorem isExactDivisor_pow_multOrderPadicVal_sigma_one_prime_pow_iff {p q c : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q]) :
    (q ^ multOrderPadicVal q p ∥ σ 1 (p ^ c)) ↔
      orderOf (p : ZMod q) ∣ c + 1 ∧ ¬ q ∣ c + 1 := by
  rw [isExactDivisor_pow_sigma_one_prime_pow_of_not_modEq_one (c := c) hp hq hq2 hmod
      (multOrderPadicVal_pos hp hq hpq),
    Nat.sub_self, padicValNat_def, Nat.multiplicity_eq_zero_iff]
  simp [hq.ne_one]

/-- Prime-power divisibility criterion in the non-congruent case: for a prime $p$, an odd prime
$q \ne 2$ with $p \not\equiv 1 \pmod q$, and $b \ge 1$, $q^b \mid \sigma_1(p^c)$ holds iff
$\mathrm{ord}_{\mathbb{Z}/q\mathbb{Z}}(p) \mid c + 1$ and $q^{b - a_q(p)} \mid c + 1$. -/
theorem pow_dvd_sigma_one_prime_pow_iff_of_not_modEq_one {p q b c : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q]) (hb : 1 ≤ b) :
    q ^ b ∣ σ 1 (p ^ c) ↔
      orderOf (p : ZMod q) ∣ c + 1 ∧ q ^ (b - multOrderPadicVal q p) ∣ c + 1 := by
  rw [prime_pow_dvd_iff_le_padicValNat hq (sigma_one_prime_pow_ne_zero hp c),
    prime_pow_dvd_iff_le_padicValNat hq (by omega : c + 1 ≠ 0),
    padicValNat_sigma_one_prime_pow_of_not_modEq_one hp hq hq2 hmod c]
  split_ifs with hdvd
  · exact ⟨fun h ↦ ⟨hdvd, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
  · exact ⟨fun h ↦ absurd h (by omega), fun ⟨h, _⟩ ↦ absurd h hdvd⟩

end PomeranceSigmaValuation

section ConcreteBenchmarks

private lemma padicValNat_prime_self {q : ℕ} (hq : q.Prime) : padicValNat q q = 1 := by
  rw [padicValNat_def, Nat.multiplicity_self hq.one_lt]

private lemma padicValNat_prime_pow_self {q k : ℕ} (hq : q.Prime) : padicValNat q (q ^ k) = k := by
  have : Fact q.Prime := ⟨hq⟩
  rw [padicValNat_def, Nat.multiplicity_prime_pow]

/-- The multiplicative order of $5$ in $\mathbb{Z}/3\mathbb{Z}$ is $2$. -/
theorem orderOf_five_zmod_three : orderOf (5 : ZMod 3) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- The $3$-adic valuation $a_3(5) = v_3(5^{\mathrm{ord}_3(5)} - 1) = v_3(24)$ equals $1$. -/
theorem multOrderPadicVal_three_five : multOrderPadicVal 3 5 = 1 := by
  rw [multOrderPadicVal_def, show ((5 : ℕ) : ZMod 3) = (5 : ZMod 3) from rfl,
    orderOf_five_zmod_three, show 5 ^ 2 - 1 = 3 * 8 from rfl,
    padicValNat_mul_of_prime prime_three (by decide) (by decide),
    padicValNat_prime_self prime_three, padicValNat_eq_zero_of_not_dvd' (by decide)]

/-- Concrete non-congruent valuation benchmark: $v_3(\sigma_1(5^5)) = 2$. -/
theorem padicValNat_three_sigma_one_five_pow_five : padicValNat 3 (σ 1 (5 ^ 5)) = 2 := by
  rw [padicValNat_sigma_one_prime_pow_of_not_modEq_one (by decide : Nat.Prime 5) prime_three
      (by decide) (by decide) 5,
    show ((5 : ℕ) : ZMod 3) = (5 : ZMod 3) from rfl, orderOf_five_zmod_three]
  simp only [show (2 ∣ 5 + 1) from by decide, ↓reduceIte]
  rw [multOrderPadicVal_three_five, show 5 + 1 = 3 * 2 from rfl,
    padicValNat_mul_of_prime prime_three (by decide) (by decide),
    padicValNat_prime_self prime_three, padicValNat_eq_zero_of_not_dvd' (by decide)]

/-- Concrete non-congruent valuation benchmark: $v_3(\sigma_1(5^{17})) = 3$. -/
theorem padicValNat_three_sigma_one_five_pow_seventeen : padicValNat 3 (σ 1 (5 ^ 17)) = 3 := by
  rw [padicValNat_sigma_one_prime_pow_of_not_modEq_one (by decide : Nat.Prime 5) prime_three
      (by decide) (by decide) 17,
    show ((5 : ℕ) : ZMod 3) = (5 : ZMod 3) from rfl, orderOf_five_zmod_three]
  simp only [show (2 ∣ 17 + 1) from by decide, ↓reduceIte]
  rw [multOrderPadicVal_three_five, show 17 + 1 = 3 ^ 2 * 2 from rfl,
    padicValNat_mul_of_prime prime_three (by decide) (by decide),
    padicValNat_prime_pow_self prime_three, padicValNat_eq_zero_of_not_dvd' (by decide)]

/-- Concrete congruent valuation benchmark: $v_3(\sigma_1(7^8)) = 2$. -/
theorem padicValNat_three_sigma_one_seven_pow_eight : padicValNat 3 (σ 1 (7 ^ 8)) = 2 := by
  rw [padicValNat_sigma_one_prime_pow_of_modEq_one (by decide : Nat.Prime 7) prime_three
      (by decide) (by decide) 8,
    show 8 + 1 = 3 ^ 2 from rfl, padicValNat_prime_pow_self prime_three]

/-- Dyadic sharpness witness for `Nat.padicValNat_sigma_one_prime_pow_of_modEq_one`: although
$3 \equiv 1 \pmod 2$, $v_2(\sigma_1(3^1)) = 2 \ne 1 = v_2(1 + 1)$, showing $q \ne 2$ cannot be
omitted. -/
theorem padicValNat_two_sigma_one_three_pow_one_ne :
    padicValNat 2 (σ 1 (3 ^ 1)) ≠ padicValNat 2 (1 + 1) := by
  have hsig : σ 1 (3 ^ 1) = 2 ^ 2 := by decide
  rw [hsig, padicValNat_prime_pow_self prime_two, padicValNat_prime_self prime_two]
  decide

end ConcreteBenchmarks

end Nat

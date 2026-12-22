module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.PrimitivePrimeDivisors.Order

/-!
# Repunit Divisibility, Nagell's Lemma, and Birkhoff–Vandiver Congruences

This module develops reusable arithmetic for base-$X$ repunits $(X^l - 1) / (X - 1)$ with $1 < X$
and exponential divisibility conditions over $\mathbb{N}$. We establish basic geometric-sum,
positivity, parity, congruence, and multiplicative-factorization identities for repunits;
Nagell's exact characterization of $X^m + 1 \mid X^n + 1$; Birkhoff–Vandiver lifting-the-exponent
valuations and exact prime-power divisibility for repunits under $X \equiv 1 \pmod p$; prime-divisor
congruences modulo $2l$ at odd prime exponents $l$; and the odd-index prime-power repunit theorem
showing that $(X^l - 1)/(X - 1) = p^n$ for odd $l > 1$ and odd prime $p$ forces $l$ to be prime and
$p \equiv 1 \pmod{2l}$.

## Main declarations

- `Nat.geomSum_eq_pow_sub_one_div`, `Nat.mul_pow_sub_one_div`, `Nat.pow_sub_one_div_pos`,
  `Nat.one_lt_pow_sub_one_div`, `Nat.lt_pow_sub_one_div`, `Nat.odd_pow_sub_one_div_of_odd`,
  `Nat.pow_sub_one_div_modEq_of_modEq_one`, `Nat.pow_sub_one_div_mul_eq`: basic repunit identities
  for $(X^l - 1) / (X - 1)$ with $1 < X$.
- `Nat.dvd_and_odd_div_of_pow_add_one_dvd_pow_add_one`,
  `Nat.pow_add_one_dvd_pow_add_one_iff`: Nagell's divisibility characterization for
  $X^m + 1 \mid X^n + 1$.
- `Nat.padicValNat_pow_sub_one_div_of_modEq_one`,
  `Nat.prime_pow_exactDvd_pow_sub_one_div_iff`: Birkhoff–Vandiver lifting-the-exponent valuation
  and exact prime-power divisibility for repunits.
- `Nat.modEq_one_two_mul_of_prime_dvd_pow_sub_one_div`,
  `Nat.exactDvd_pow_sub_one_div_of_modEq_one`,
  `Nat.modEq_one_two_mul_of_prime_dvd_pow_sub_one_div_div`: Birkhoff–Vandiver prime-exponent
  repunit congruences modulo $2l$.
- `Nat.prime_and_modEq_of_pow_sub_one_div_eq_prime_pow`: primality of $l$ and $p \equiv 1 \pmod{2l}$
  when an odd-index repunit equals an odd prime power.
- `Nat.repunit_three_three_witness`, `Nat.repunit_four_three_witness`,
  `Nat.padicValNat_two_repunit_sharpness`, `Nat.pow_add_one_dvd_one_base_sharpness`: concrete
  positive and hypothesis-sharpness witnesses.

## References

* Maohua Le, Gökhan Soydan, *On the Ternary Purely Exponential Diophantine Equation
  $(ak)^x+(bk)^y=((a+b)k)^z$ with Prime Powers $a$ and $b$*, arXiv:2308.12094 (2023) (source
  licensed under CC0 1.0).
-/

public section

namespace Nat

section RepunitBasic

private lemma geomSum_modEq_of_modEq_one {X d : ℕ} (hmod : X ≡ 1 [MOD d]) (l : ℕ) :
    (∑ i ∈ Finset.range l, X ^ i) ≡ l [MOD d] := by
  induction l with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : X ^ k ≡ 1 [MOD d] := by simpa using hmod.pow k
    exact ih.add hpow

/-- For $1 < X$ and $l \in \mathbb{N}$, the geometric sum $\sum_{i < l} X^i$ equals the repunit
$(X^l - 1) / (X - 1)$. -/
theorem geomSum_eq_pow_sub_one_div {X : ℕ} (hX : 1 < X) (l : ℕ) :
    ∑ i ∈ Finset.range l, X ^ i = (X ^ l - 1) / (X - 1) :=
  Nat.geomSum_eq hX l

/-- For $1 < X$ and $l \in \mathbb{N}$, $(X - 1) \cdot ((X^l - 1) / (X - 1)) = X^l - 1$. -/
theorem mul_pow_sub_one_div {X : ℕ} (hX : 1 < X) (l : ℕ) :
    (X - 1) * ((X ^ l - 1) / (X - 1)) = X ^ l - 1 := by
  rw [← geomSum_eq_pow_sub_one_div hX l, mul_comm]
  exact geom_sum_mul_of_one_le hX.le l

/-- For $1 < X$ and $0 < l$, the repunit $(X^l - 1) / (X - 1)$ is positive. -/
theorem pow_sub_one_div_pos {X : ℕ} (hX : 1 < X) {l : ℕ} (hl : 0 < l) :
    0 < (X ^ l - 1) / (X - 1) := by
  rw [← geomSum_eq_pow_sub_one_div hX l]
  exact Finset.sum_pos (fun i _ ↦ Nat.pow_pos (by omega)) (Finset.nonempty_range_iff.mpr hl.ne')

/-- For $1 < X$ and $1 < l$, the repunit $(X^l - 1) / (X - 1)$ is strictly greater than $1$. -/
theorem one_lt_pow_sub_one_div {X : ℕ} (hX : 1 < X) {l : ℕ} (hl : 1 < l) :
    1 < (X ^ l - 1) / (X - 1) := by
  rw [← geomSum_eq_pow_sub_one_div hX l]
  have hsub : Finset.range 2 ⊆ Finset.range l := Finset.range_mono hl
  have h1 : ∑ i ∈ Finset.range 2, X ^ i ≤ ∑ i ∈ Finset.range l, X ^ i :=
    Finset.sum_le_sum_of_subset hsub
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one] at h1
  omega

/-- For $1 < X$ and $1 < l$, the repunit $(X^l - 1) / (X - 1)$ is strictly greater than $l$. -/
theorem lt_pow_sub_one_div {X : ℕ} (hX : 1 < X) {l : ℕ} (hl : 1 < l) :
    l < (X ^ l - 1) / (X - 1) := by
  rw [← geomSum_eq_pow_sub_one_div hX l]
  have hlt : ∑ _i ∈ Finset.range l, 1 < ∑ i ∈ Finset.range l, X ^ i := by
    refine Finset.sum_lt_sum (fun i _ ↦ Nat.one_le_pow i X (by omega)) ?_
    exact ⟨1, Finset.mem_range.mpr hl, by simpa using hX⟩
  simpa using hlt

/-- For $1 < X$ and odd $l$, the repunit $(X^l - 1) / (X - 1)$ is odd. -/
theorem odd_pow_sub_one_div_of_odd {X : ℕ} (hX : 1 < X) {l : ℕ} (hl : Odd l) :
    Odd ((X ^ l - 1) / (X - 1)) := by
  rw [← geomSum_eq_pow_sub_one_div hX l]
  rcases Nat.even_or_odd X with hX_even | hX_odd
  · obtain ⟨k, rfl⟩ := hl
    rw [Finset.sum_range_succ', pow_zero]
    have hsum_even : Even (∑ i ∈ Finset.range (2 * k), X ^ (i + 1)) := by
      refine Finset.even_sum _ fun i _ ↦ ?_
      rw [pow_succ']
      exact hX_even.mul_right _
    obtain ⟨m, hm⟩ := hsum_even
    exact ⟨m, by omega⟩
  · have hX1 : X ≡ 1 [MOD 2] := by
      obtain ⟨m, rfl⟩ := hX_odd
      rw [Nat.ModEq]
      omega
    have hmod := geomSum_modEq_of_modEq_one hX1 l
    rw [Nat.odd_iff]
    rw [Nat.ModEq, Nat.odd_iff.mp hl] at hmod
    exact hmod

/-- For $1 < X$, if $X \equiv 1 \pmod d$, then $(X^l - 1) / (X - 1) \equiv l \pmod d$ for every
$l \in \mathbb{N}$. -/
theorem pow_sub_one_div_modEq_of_modEq_one {X : ℕ} (hX : 1 < X) {d : ℕ} (hmod : X ≡ 1 [MOD d])
    (l : ℕ) : (X ^ l - 1) / (X - 1) ≡ l [MOD d] := by
  rw [← geomSum_eq_pow_sub_one_div hX l]
  exact geomSum_modEq_of_modEq_one hmod l

/-- Multiplicative factorization of repunits: for $1 < X$, $0 < a$, and $b \in \mathbb{N}$,
$(X^{ab} - 1)/(X - 1) = ((X^a - 1)/(X - 1)) \cdot (((X^a)^b - 1)/(X^a - 1))$. -/
theorem pow_sub_one_div_mul_eq {X : ℕ} (hX : 1 < X) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    (X ^ (a * b) - 1) / (X - 1) =
      ((X ^ a - 1) / (X - 1)) * (((X ^ a) ^ b - 1) / (X ^ a - 1)) := by
  have hXa : 1 < X ^ a := Nat.one_lt_pow ha.ne' hX
  have hX1 : 0 < X - 1 := Nat.sub_pos_of_lt hX
  apply Nat.eq_of_mul_eq_mul_left hX1
  calc
    (X - 1) * ((X ^ (a * b) - 1) / (X - 1)) = X ^ (a * b) - 1 :=
      mul_pow_sub_one_div hX (a * b)
    _ = (X ^ a) ^ b - 1 := by rw [pow_mul]
    _ = (X ^ a - 1) * (((X ^ a) ^ b - 1) / (X ^ a - 1)) :=
      (mul_pow_sub_one_div hXa b).symm
    _ = (X - 1) * ((X ^ a - 1) / (X - 1)) * (((X ^ a) ^ b - 1) / (X ^ a - 1)) := by
      rw [mul_pow_sub_one_div hX a]
    _ = (X - 1) * (((X ^ a - 1) / (X - 1)) * (((X ^ a) ^ b - 1) / (X ^ a - 1))) := by
      rw [mul_assoc]

end RepunitBasic

section NagellDivisibility

/-- **Nagell's divisibility lemma** (necessity): for $1 < X$ and $0 < m$, if
$X^m + 1 \mid X^n + 1$, then $m \mid n$ and $n / m$ is odd. -/
theorem dvd_and_odd_div_of_pow_add_one_dvd_pow_add_one {X m n : ℕ} (hX : 1 < X) (hm : 0 < m)
    (hdvd : X ^ m + 1 ∣ X ^ n + 1) : m ∣ n ∧ Odd (n / m) := by
  set q := n / m
  set r := n % m
  have hdiv : n = m * q + r := (Nat.div_add_mod n m).symm
  have hr : r < m := Nat.mod_lt n hm
  have hXr_lt : X ^ r < X ^ m := Nat.pow_lt_pow_right hX hr
  have hXr_pos : 0 < X ^ r := Nat.pow_pos (by omega)
  have hcongr_int : ((X : ℤ) ^ m + 1) ∣ (X : ℤ) ^ n + 1 := by
    exact_mod_cast hdvd
  have hstep : ((X : ℤ) ^ m + 1) ∣ (X : ℤ) ^ n - (-1 : ℤ) ^ q * (X : ℤ) ^ r := by
    rw [hdiv, pow_add, pow_mul]
    have hpow : ((X : ℤ) ^ m - (-1 : ℤ)) ∣ ((X : ℤ) ^ m) ^ q - (-1 : ℤ) ^ q :=
      sub_dvd_pow_sub_pow ((X : ℤ) ^ m) (-1 : ℤ) q
    rw [sub_neg_eq_add] at hpow
    have hmul := dvd_mul_of_dvd_left hpow ((X : ℤ) ^ r)
    simpa [sub_mul] using hmul
  have hrem_int : ((X : ℤ) ^ m + 1) ∣ (-1 : ℤ) ^ q * (X : ℤ) ^ r + 1 := by
    have hsub := _root_.dvd_sub hcongr_int hstep
    have heq : ((X : ℤ) ^ n + 1) - ((X : ℤ) ^ n - (-1 : ℤ) ^ q * (X : ℤ) ^ r) =
        (-1 : ℤ) ^ q * (X : ℤ) ^ r + 1 := by ring
    simpa [heq] using hsub
  rcases Nat.even_or_odd q with hq_even | hq_odd
  · rw [hq_even.neg_one_pow, one_mul] at hrem_int
    have hrem_nat : X ^ m + 1 ∣ X ^ r + 1 := by exact_mod_cast hrem_int
    have hle : X ^ m + 1 ≤ X ^ r + 1 := Nat.le_of_dvd (by omega) hrem_nat
    omega
  · rw [hq_odd.neg_one_pow, neg_one_mul] at hrem_int
    have hneg : ((X : ℤ) ^ m + 1) ∣ (X : ℤ) ^ r - 1 := by
      simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr hrem_int
    have hnat : X ^ m + 1 ∣ X ^ r - 1 := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub hXr_pos]
      simpa using hneg
    have hXr1 : X ^ r = 1 := by
      by_contra hne
      have hsub_pos : 0 < X ^ r - 1 := by omega
      have hle : X ^ m + 1 ≤ X ^ r - 1 := Nat.le_of_dvd hsub_pos hnat
      omega
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hgt : 1 < X ^ r := Nat.one_lt_pow hr_ne hX
      omega
    exact ⟨Nat.dvd_of_mod_eq_zero hr0, hq_odd⟩

/-- **Nagell's divisibility lemma**: for $1 < X$ and $0 < m$,
$X^m + 1 \mid X^n + 1$ if and only if $m \mid n$ and $n / m$ is odd. -/
theorem pow_add_one_dvd_pow_add_one_iff {X m n : ℕ} (hX : 1 < X) (hm : 0 < m) :
    X ^ m + 1 ∣ X ^ n + 1 ↔ m ∣ n ∧ Odd (n / m) := by
  constructor
  · exact dvd_and_odd_div_of_pow_add_one_dvd_pow_add_one hX hm
  · rintro ⟨hmn, hodd⟩
    have hpow : X ^ n = (X ^ m) ^ (n / m) := by
      rw [← pow_mul, Nat.mul_div_cancel' hmn]
    rw [hpow]
    simpa using Odd.nat_add_dvd_pow_add_pow (X ^ m) 1 hodd

end NagellDivisibility

section BirkhoffVandiverLTE

/-- **Birkhoff–Vandiver LTE for repunits**: if $1 < X$, $0 < l$, $p$ is an odd prime, and
$X \equiv 1 \pmod p$, then $v_p((X^l - 1)/(X - 1)) = v_p(l)$. -/
theorem padicValNat_pow_sub_one_div_of_modEq_one {X l p : ℕ} (hX : 1 < X) (hl : 0 < l)
    (hp : p.Prime) (hp_odd : Odd p) (hmod : X ≡ 1 [MOD p]) :
    padicValNat p ((X ^ l - 1) / (X - 1)) = padicValNat p l := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
  have hlte_mod : X ≡ 1 [MOD lteModulus p] := by
    rwa [lteModulus_of_ne_two hp2]
  have hlte :=
    padicValNat_pow_sub_one_of_modEq_one_lteModulus hp (by omega) hl hlte_mod
  have hX1_ne : X - 1 ≠ 0 := by omega
  have hrep_ne : (X ^ l - 1) / (X - 1) ≠ 0 := (pow_sub_one_div_pos hX hl).ne'
  have : Fact p.Prime := ⟨hp⟩
  have hval_mul : multiplicity p (X ^ l - 1) =
      multiplicity p (X - 1) + multiplicity p ((X ^ l - 1) / (X - 1)) := by
    conv_lhs => rw [← mul_pow_sub_one_div hX l]
    exact Nat.multiplicity_mul hX1_ne hrep_ne
  simp only [padicValNat_def] at hlte ⊢
  omega

/-- Exact prime-power divisibility for repunits under $X \equiv 1 \pmod p$: for $1 < X$, $0 < l$,
odd prime $p$, and $X \equiv 1 \pmod p$, $p^m \parallel (X^l - 1)/(X - 1)$ if and only if
$p^m \parallel l$. -/
theorem prime_pow_exactDvd_pow_sub_one_div_iff {X l p m : ℕ} (hX : 1 < X) (hl : 0 < l)
    (hp : p.Prime) (hp_odd : Odd p) (hmod : X ≡ 1 [MOD p]) :
    (p ^ m ∣ (X ^ l - 1) / (X - 1) ∧ ¬ p ^ (m + 1) ∣ (X ^ l - 1) / (X - 1)) ↔
      (p ^ m ∣ l ∧ ¬ p ^ (m + 1) ∣ l) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrep_ne : (X ^ l - 1) / (X - 1) ≠ 0 := (pow_sub_one_div_pos hX hl).ne'
  have hl_ne : l ≠ 0 := hl.ne'
  have hval : multiplicity p ((X ^ l - 1) / (X - 1)) = multiplicity p l := by
    simpa [padicValNat_def] using padicValNat_pow_sub_one_div_of_modEq_one hX hl hp hp_odd hmod
  have exact_iff : ∀ {a : ℕ}, a ≠ 0 →
      ((p ^ m ∣ a ∧ ¬ p ^ (m + 1) ∣ a) ↔ multiplicity p a = m) := fun {a} ha ↦ by
    rw [multiplicity_dvd_iff_le ha, multiplicity_dvd_iff_le ha]
    omega
  rw [exact_iff hrep_ne, exact_iff hl_ne, hval]

end BirkhoffVandiverLTE

section BirkhoffVandiverPrime

private lemma orderOf_eq_prime_of_dvd_pow_sub_one_div {X l p : ℕ} (hX : 1 < X) (hl : l.Prime)
    (hp : p.Prime) (hdvd : p ∣ (X ^ l - 1) / (X - 1)) (hnot : ¬ p ∣ X - 1) :
    orderOf ((X : ZMod p) * ((1 : ℕ) : ZMod p)⁻¹) = l := by
  have hdvd_pow : p ∣ X ^ l - 1 := by
    rw [← mul_pow_sub_one_div hX l]
    exact dvd_mul_of_dvd_right hdvd (X - 1)
  have hord_dvd : orderOf ((X : ZMod p) * ((1 : ℕ) : ZMod p)⁻¹) ∣ l :=
    (hp.dvd_pow_sub_pow_iff_orderOf_dvd (by omega : 1 ≤ X) hp.not_dvd_one l).mp
      (by simpa using hdvd_pow)
  rcases hl.eq_one_or_self_of_dvd _ hord_dvd with hord1 | hordl
  · exfalso
    have h1 : p ∣ X ^ 1 - 1 ^ 1 :=
      (hp.dvd_pow_sub_pow_iff_orderOf_dvd (by omega : 1 ≤ X) hp.not_dvd_one 1).mpr
        (by rw [hord1])
    exact hnot (by simpa using h1)
  · exact hordl

private lemma modEq_one_two_mul_of_orderOf_eq_odd_prime {X l p : ℕ} (hX : 1 < X) (hl : l.Prime)
    (hl_odd : Odd l) (hp : p.Prime) (hdvd_rep : p ∣ (X ^ l - 1) / (X - 1))
    (hnot : ¬ p ∣ X - 1) : p ≡ 1 [MOD 2 * l] := by
  have hord := orderOf_eq_prime_of_dvd_pow_sub_one_div hX hl hp hdvd_rep hnot
  have hnot_pX : ¬ p ∣ X * 1 := by
    intro h
    have hpX : p ∣ X := by simpa using h
    have hdvd_pow : p ∣ X ^ l - 1 := by
      rw [← mul_pow_sub_one_div hX l]
      exact dvd_mul_of_dvd_right hdvd_rep (X - 1)
    have h1 : p ∣ X ^ l - (X ^ l - 1) := Nat.dvd_sub (dvd_pow hpX hl.ne_zero) hdvd_pow
    have hle : 1 ≤ X ^ l := Nat.one_le_pow l X (by omega)
    rw [show X ^ l - (X ^ l - 1) = 1 by omega] at h1
    exact hp.not_dvd_one h1
  have hl_dvd : l ∣ p - 1 := by
    have h := hp.orderOf_ratio_dvd_sub_one hnot_pX
    rwa [hord] at h
  have hp_odd : Odd p := by
    have hrep_odd : Odd ((X ^ l - 1) / (X - 1)) := odd_pow_sub_one_div_of_odd hX hl_odd
    exact hrep_odd.of_dvd_nat hdvd_rep
  have h2_dvd : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 l :=
    Nat.prime_two.coprime_iff_not_dvd.mpr hl_odd.not_two_dvd_nat
  have h2l_dvd : 2 * l ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hl_dvd
  exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h2l_dvd).symm

/-- **Birkhoff–Vandiver prime-exponent congruence (non-congruent base)**: if $1 < X$, $l$ is an
odd prime with $X \not\equiv 1 \pmod l$, and a prime $p$ divides $(X^l - 1)/(X - 1)$, then
$p \equiv 1 \pmod{2l}$. -/
theorem modEq_one_two_mul_of_prime_dvd_pow_sub_one_div {X l p : ℕ} (hX : 1 < X) (hl : l.Prime)
    (hl_odd : Odd l) (hnot : ¬ X ≡ 1 [MOD l]) (hp : p.Prime)
    (hdvd : p ∣ (X ^ l - 1) / (X - 1)) : p ≡ 1 [MOD 2 * l] := by
  have hnot_sub : ¬ p ∣ X - 1 := by
    intro hp_sub
    have hXp : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ X)).mpr hp_sub).symm
    have hrep_mod := pow_sub_one_div_modEq_of_modEq_one hX hXp l
    have hp_dvd_l : p ∣ l := by
      have h0 : (X ^ l - 1) / (X - 1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
      exact Nat.modEq_zero_iff_dvd.mp (hrep_mod.symm.trans h0)
    have hpl : p = l := (Nat.prime_dvd_prime_iff_eq hp hl).mp hp_dvd_l
    subst hpl
    exact hnot hXp
  exact modEq_one_two_mul_of_orderOf_eq_odd_prime hX hl hl_odd hp hdvd hnot_sub

/-- **Birkhoff–Vandiver exact prime divisibility**: if $1 < X$, $l$ is an odd prime, and
$X \equiv 1 \pmod l$, then $l \parallel (X^l - 1)/(X - 1)$, i.e., $l$ divides the repunit and
$l^2$ does not. -/
theorem exactDvd_pow_sub_one_div_of_modEq_one {X l : ℕ} (hX : 1 < X) (hl : l.Prime)
    (hl_odd : Odd l) (hmod : X ≡ 1 [MOD l]) :
    l ∣ (X ^ l - 1) / (X - 1) ∧ ¬ l ^ 2 ∣ (X ^ l - 1) / (X - 1) := by
  have hiff := prime_pow_exactDvd_pow_sub_one_div_iff (m := 1) hX hl.pos hl hl_odd hmod
  rw [pow_one] at hiff
  refine hiff.mpr ⟨dvd_refl l, ?_⟩
  intro hsq
  have hle : l ^ 2 ≤ l := Nat.le_of_dvd hl.pos hsq
  have hlt : l < l ^ 2 := by nlinarith [hl.one_lt]
  omega

/-- **Birkhoff–Vandiver prime-exponent congruence (congruent base)**: if $1 < X$, $l$ is an odd
prime with $X \equiv 1 \pmod l$, and a prime $p$ divides $(X^l - 1)/(l (X - 1))$, then
$p \equiv 1 \pmod{2l}$. -/
theorem modEq_one_two_mul_of_prime_dvd_pow_sub_one_div_div {X l p : ℕ} (hX : 1 < X) (hl : l.Prime)
    (hl_odd : Odd l) (hmod : X ≡ 1 [MOD l]) (hp : p.Prime)
    (hdvd : p ∣ (X ^ l - 1) / (l * (X - 1))) : p ≡ 1 [MOD 2 * l] := by
  have hexact := exactDvd_pow_sub_one_div_of_modEq_one hX hl hl_odd hmod
  have hdiv_eq : (X ^ l - 1) / (l * (X - 1)) = ((X ^ l - 1) / (X - 1)) / l := by
    rw [mul_comm, Nat.div_div_eq_div_mul]
  rw [hdiv_eq] at hdvd
  have hl_mul : l * (((X ^ l - 1) / (X - 1)) / l) = (X ^ l - 1) / (X - 1) :=
    Nat.mul_div_cancel' hexact.1
  have hp_dvd_rep : p ∣ (X ^ l - 1) / (X - 1) := by
    rw [← hl_mul]
    exact dvd_mul_of_dvd_right hdvd l
  have hp_ne_l : p ≠ l := by
    rintro rfl
    have hsq : p ^ 2 ∣ (X ^ p - 1) / (X - 1) := by
      rw [sq, ← hl_mul]
      exact mul_dvd_mul_left p hdvd
    exact hexact.2 hsq
  have hnot_sub : ¬ p ∣ X - 1 := by
    intro hp_sub
    have hXp : X ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ X)).mpr hp_sub).symm
    have hrep_mod := pow_sub_one_div_modEq_of_modEq_one hX hXp l
    have hp_dvd_l : p ∣ l := by
      have h0 : (X ^ l - 1) / (X - 1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hp_dvd_rep
      exact Nat.modEq_zero_iff_dvd.mp (hrep_mod.symm.trans h0)
    exact hp_ne_l ((Nat.prime_dvd_prime_iff_eq hp hl).mp hp_dvd_l)
  exact modEq_one_two_mul_of_orderOf_eq_odd_prime hX hl hl_odd hp hp_dvd_rep hnot_sub

end BirkhoffVandiverPrime

section OddPrimePowerRepunit

private lemma not_modEq_one_of_pow_sub_one_div_eq_prime_pow {X q p k : ℕ} (hX : 1 < X)
    (hq : q.Prime) (hq_odd : Odd q) (hp : p.Prime)
    (heq : (X ^ q - 1) / (X - 1) = p ^ k) : ¬ X ≡ 1 [MOD q] := by
  intro hXq1
  have hexact := exactDvd_pow_sub_one_div_of_modEq_one hX hq hq_odd hXq1
  have hq_dvd_pk : q ∣ p ^ k := heq ▸ hexact.1
  have hq_eq_p : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd_pk)
  subst hq_eq_p
  have hk_eq_one : k = 1 := by
    by_contra hk1
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hgt := one_lt_pow_sub_one_div hX hq.one_lt
      simp at heq
      omega
    · have h2le : 2 ≤ k := by omega
      have hsq : q ^ 2 ∣ (X ^ q - 1) / (X - 1) := by
        rw [heq]
        exact pow_dvd_pow q h2le
      exact hexact.2 hsq
  rw [hk_eq_one, pow_one] at heq
  have hlt := lt_pow_sub_one_div hX hq.one_lt
  omega

/-- **Odd-index prime-power repunit theorem**: if $1 < X$, $1 < l$ is odd, $p$ is an odd prime,
$0 < n$, and $(X^l - 1)/(X - 1) = p^n$, then $l$ is an odd prime and $p \equiv 1 \pmod{2l}$. -/
theorem prime_and_modEq_of_pow_sub_one_div_eq_prime_pow {X l p n : ℕ} (hX : 1 < X) (hl : 1 < l)
    (hl_odd : Odd l) (hp : p.Prime) (hp_odd : Odd p) (hn : 0 < n)
    (heq : (X ^ l - 1) / (X - 1) = p ^ n) : l.Prime ∧ Odd l ∧ p ≡ 1 [MOD 2 * l] := by
  have hprime_l : l.Prime := by
    set q := l.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hl.ne'
    have hq_dvd : q ∣ l := Nat.minFac_dvd l
    have hl_eq : l = q * (l / q) := (Nat.mul_div_cancel' hq_dvd).symm
    have hfac := pow_sub_one_div_mul_eq hX hq_prime.pos (l / q)
    rw [← hl_eq, heq] at hfac
    have hq_rep_dvd : (X ^ q - 1) / (X - 1) ∣ p ^ n := ⟨_, hfac⟩
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hq_rep_dvd
    have hq_rep_gt : 1 < (X ^ q - 1) / (X - 1) := one_lt_pow_sub_one_div hX hq_prime.one_lt
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp at hk; omega
      · exact hk_pos
    have hp_dvd_qrep : p ∣ (X ^ q - 1) / (X - 1) := by
      rw [hk]
      exact dvd_pow_self p hk_pos.ne'
    have hlq_eq_one : l / q = 1 := by
      by_contra hne
      have hlq_pos : 0 < l / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
      have hlq_gt : 1 < l / q := by omega
      have hXq : 1 < X ^ q := Nat.one_lt_pow hq_prime.ne_zero hX
      have hsecond_dvd : ((X ^ q) ^ (l / q) - 1) / (X ^ q - 1) ∣ p ^ n :=
        ⟨(X ^ q - 1) / (X - 1), by rw [mul_comm, hfac]⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hsecond_dvd
      have hXq_mod : X ^ q ≡ 1 [MOD p] := by
        have hdvd_pow : p ∣ X ^ q - 1 := by
          rw [← mul_pow_sub_one_div hX q]
          exact dvd_mul_of_dvd_right hp_dvd_qrep (X - 1)
        exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow q X (by omega))).mpr hdvd_pow).symm
      have hval := padicValNat_pow_sub_one_div_of_modEq_one hXq hlq_pos hp hp_odd hXq_mod
      rw [hj] at hval
      have : Fact p.Prime := ⟨hp⟩
      have hval_lq : j = multiplicity p (l / q) := by
        simpa [padicValNat_def, Nat.multiplicity_prime_pow] using hval
      have hp_pow_dvd : p ^ j ∣ l / q := by
        rw [hval_lq]
        exact pow_multiplicity_dvd p (l / q)
      have hle_lq : p ^ j ≤ l / q := Nat.le_of_dvd hlq_pos hp_pow_dvd
      have hlt_second : l / q < ((X ^ q) ^ (l / q) - 1) / (X ^ q - 1) :=
        lt_pow_sub_one_div hXq hlq_gt
      omega
    have hlq : l = q := by rw [hl_eq, hlq_eq_one, mul_one]
    exact hlq ▸ hq_prime
  have hp_dvd_rep : p ∣ (X ^ l - 1) / (X - 1) := by
    rw [heq]
    exact dvd_pow_self p hn.ne'
  have hnot_mod : ¬ X ≡ 1 [MOD l] :=
    not_modEq_one_of_pow_sub_one_div_eq_prime_pow hX hprime_l hl_odd hp heq
  exact ⟨hprime_l, hl_odd,
    modEq_one_two_mul_of_prime_dvd_pow_sub_one_div hX hprime_l hl_odd hnot_mod hp hp_dvd_rep⟩

end OddPrimePowerRepunit

section Witnesses

/-- Concrete positive witness for the odd-index prime-power repunit theorem at $(X, l) = (3, 3)$:
$(3^3 - 1)/(3 - 1) = 13^1$ with $13 \equiv 1 \pmod 6$. -/
theorem repunit_three_three_witness :
    (3 ^ 3 - 1) / (3 - 1) = 13 ^ 1 ∧ Nat.Prime 3 ∧ Odd 3 ∧ 13 ≡ 1 [MOD 2 * 3] := by
  have heq : (3 ^ 3 - 1) / (3 - 1) = 13 ^ 1 := by decide
  have h := prime_and_modEq_of_pow_sub_one_div_eq_prime_pow (X := 3) (l := 3) (p := 13) (n := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) heq
  exact ⟨heq, h⟩

/-- Concrete positive witness for Birkhoff–Vandiver exact divisibility and quotient congruence at
$(X, l) = (4, 3)$: $4 \equiv 1 \pmod 3$, $(4^3 - 1)/(4 - 1) = 21 = 3 \cdot 7$, so
$3 \parallel 21$ and $7 \equiv 1 \pmod 6$. -/
theorem repunit_four_three_witness :
    (4 ^ 3 - 1) / (4 - 1) = 21 ∧
      (3 ∣ (4 ^ 3 - 1) / (4 - 1) ∧ ¬ 3 ^ 2 ∣ (4 ^ 3 - 1) / (4 - 1)) ∧
      7 ≡ 1 [MOD 2 * 3] := by
  have hmod : 4 ≡ 1 [MOD 3] := by decide
  have hexact := exactDvd_pow_sub_one_div_of_modEq_one (X := 4) (l := 3)
    (by decide) (by decide) (by decide) hmod
  have hcong := modEq_one_two_mul_of_prime_dvd_pow_sub_one_div_div (X := 4) (l := 3) (p := 7)
    (by decide) (by decide) (by decide) hmod (by decide) (by decide)
  exact ⟨by decide, hexact, hcong⟩

/-- Sharpness of `Odd p` in `Nat.padicValNat_pow_sub_one_div_of_modEq_one`: at $(X, l, p) =
(3, 2, 2)$, $3 \equiv 1 \pmod 2$ yet $v_2((3^2 - 1)/(3 - 1)) = v_2(4) = 2 \ne 1 = v_2(2)$. -/
theorem padicValNat_two_repunit_sharpness :
    3 ≡ 1 [MOD 2] ∧
      padicValNat 2 ((3 ^ 2 - 1) / (3 - 1)) ≠ padicValNat 2 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by decide, ?_⟩
  rw [show (3 ^ 2 - 1) / (3 - 1) = 2 ^ 2 from rfl, padicValNat_def, padicValNat_def,
    Nat.multiplicity_prime_pow 2, Nat.multiplicity_self one_lt_two]
  decide

/-- Sharpness of `1 < X` in `Nat.pow_add_one_dvd_pow_add_one_iff`: at $(X, m, n) = (1, 2, 3)$,
$1^2 + 1 \mid 1^3 + 1$ holds even though $2 \nmid 3$. -/
theorem pow_add_one_dvd_one_base_sharpness :
    1 ^ 2 + 1 ∣ 1 ^ 3 + 1 ∧ ¬ (2 ∣ 3) := by
  decide

end Witnesses

end Nat

end

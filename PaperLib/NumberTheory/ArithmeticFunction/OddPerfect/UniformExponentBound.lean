/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor

import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.SigmaValuation
import PaperLib.NumberTheory.Cyclotomic.Zsigmondy
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Uniform-Exponent Prime-Factor Bound for Odd Perfect Numbers

This module proves Yamada's uniform-exponent upper bound on the number of distinct prime factors
of an odd perfect number completely under standard Lean axioms.

If $n$ is an odd perfect number with Euler prime $p = n.\mathrm{eulerSpecialPrime}$ and uniform
non-Euler exponent $2\beta$ (equivalently $n = p^\alpha M^{2\beta}$ with $p \nmid M$ and $M$
squarefree), we establish:
1. $\sigma_1(q^{p^e - 1}) \equiv p^e \pmod{p^{e+1}}$ for an odd prime $p$ and prime
   $q \equiv 1 \pmod{p}$;
2. $2\beta + 1 \neq p^e$ for all $\beta, e \in \mathbb{N}$;
3. $\omega(n) \le 4\beta^2 + 2\beta + 3$ for $\beta \ge 2$, in both uniform-factorization and
   squarefree-factorization forms.

## Main results

- `PaperLib.Nat.mod_pow_succ_sigma_one_prime_pow_of_modEq_one`: prime-power divisor-sum congruence
  $\sigma_1(q^{p^e - 1}) \equiv p^e \pmod{p^{e+1}}$.
- `PaperLib.Nat.not_two_mul_add_one_eq_eulerSpecialPrime_pow_of_odd_perfect`: prime-power
  exclusion $2\beta + 1 \neq p^e$.
- `PaperLib.Nat.card_primeFactors_le_of_uniform_exponent_odd_perfect`: Yamada's bound
  $\omega(n) \le 4\beta^2 + 2\beta + 3$ for $\beta \ge 2$.
- `PaperLib.Nat.card_primeFactors_le_of_eq_prime_pow_mul_squarefree_pow`: squarefree-factorization
  corollary for $n = p^\alpha M^{2\beta}$ with $p \nmid M$ and $M$ squarefree.

## References

- T. Yamada, *Odd perfect numbers of a special form*, *Colloq. Math.* **103** (2005), 303–307,
  doi:10.4064/cm103-2-13.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004),
  doi:10.1007/978-0-387-26677-0.
* Luis H. Gallardo, Olivier Rahavandrainy, *On odd perfect numbers of special forms*,
  arXiv:2304.04109 (2023) (source licensed under CC BY 4.0).

## Tags

odd perfect numbers, divisor sum, prime factors, uniform exponent, Zsigmondy
-/

public section

namespace PaperLib.Nat

open scoped ArithmeticFunction.sigma

/-! ### Part 1: Congruence $\sigma_1(q^{p^e - 1}) \equiv p^e \pmod{p^{e+1}}$ -/

private lemma modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact Finset.sum_congr rfl fun i hi ↦ (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h i hi)

private lemma modEq_prod {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) : ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact Finset.prod_congr rfl fun i hi ↦ (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h i hi)

private lemma one_add_mul_pow_modEq_sq (t p : ℕ) :
    ∀ j : ℕ, (1 + t * p) ^ j ≡ 1 + j * t * p [MOD p ^ 2]
  | 0 => by simpa using _root_.Nat.ModEq.refl (n := p ^ 2) 1
  | j + 1 => by
    have hmul := (one_add_mul_pow_modEq_sq t p j).mul_right (1 + t * p)
    rw [pow_succ, show (1 + j * t * p) * (1 + t * p) = (1 + (j + 1) * t * p) + j * t ^ 2 * p ^ 2
      by ring] at hmul
    exact hmul.trans
      (by rw [_root_.Nat.modEq_iff_dvd]; push_cast; exact ⟨-(j * t ^ 2 : ℤ), by ring⟩)

private lemma geom_sum_modEq_sq {p A : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hA : A ≡ 1 [MOD p])
    (hA1 : 1 ≤ A) : ∑ j ∈ Finset.range p, A ^ j ≡ p [MOD p ^ 2] := by
  rcases (_root_.Nat.modEq_iff_dvd' hA1).mp hA.symm with ⟨t, ht⟩
  rw [show A = 1 + t * p by rw [mul_comm] at ht; omega]
  have hsum := modEq_sum (s := Finset.range p) fun j _ ↦ one_add_mul_pow_modEq_sq t p j
  have hrhs : ∑ j ∈ Finset.range p, (1 + j * t * p) = p + (∑ j ∈ Finset.range p, j) * (t * p) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
  have hhalf : p * (p - 1) / 2 = p * k := by
    rw [show p - 1 = 2 * k by omega, show p * (2 * k) = 2 * (p * k) by ring,
      _root_.Nat.mul_div_cancel_left _ (by positivity)]
  rw [hrhs, Finset.sum_range_id, hhalf] at hsum
  exact hsum.trans (by rw [_root_.Nat.modEq_iff_dvd]; push_cast; exact ⟨-(k * t : ℤ), by ring⟩)

private lemma mul_modEq_pow_succ_succ {p e a b : ℕ} (hp : 2 ≤ p)
    (ha : a ≡ p ^ e [MOD p ^ (e + 1)]) (hb : b ≡ p [MOD p ^ 2]) :
    a * b ≡ p ^ (e + 1) [MOD p ^ (e + 2)] := by
  have hlt1 : p ^ e < p ^ (e + 1) := by
    rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (by omega) e) (by omega)
  have ha_mod : a % p ^ (e + 1) = p ^ e := by
    simpa [_root_.Nat.ModEq, _root_.Nat.mod_eq_of_lt hlt1] using ha
  have hb_mod : b % p ^ 2 = p := by
    simpa [_root_.Nat.ModEq, _root_.Nat.mod_eq_of_lt (by nlinarith : p < p ^ 2)] using hb
  have ha_eq : a = p ^ e + p ^ (e + 1) * (a / p ^ (e + 1)) := by
    have := _root_.Nat.div_add_mod a (p ^ (e + 1)); omega
  have hb_eq : b = p + p ^ 2 * (b / p ^ 2) := by
    have := _root_.Nat.div_add_mod b (p ^ 2); omega
  set u := a / p ^ (e + 1); set v := b / p ^ 2
  rw [show a * b = p ^ (e + 1) + p ^ (e + 2) * (u + v + u * v * p) by rw [ha_eq, hb_eq]; ring,
    _root_.Nat.modEq_iff_dvd]
  push_cast; exact ⟨-((u + v + u * v * p : ℕ) : ℤ), by push_cast; ring⟩

/-- For an odd prime $p$, a prime $q \equiv 1 \pmod p$, and any $e \in \mathbb{N}$,
$\sigma_1(q^{p^e - 1}) \equiv p^e \pmod{p^{e+1}}$. -/
theorem mod_pow_succ_sigma_one_prime_pow_of_modEq_one {p q e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hmod : q ≡ 1 [MOD p]) :
    σ 1 (q ^ (p ^ e - 1)) ≡ p ^ e [MOD p ^ (e + 1)] := by
  induction e with
  | zero => simpa using _root_.Nat.ModEq.refl (n := p) 1
  | succ e ih =>
    set A := q ^ (p ^ e)
    have hA1 : 1 ≤ A := _root_.Nat.one_le_pow (p ^ e) q hq.pos
    have hgeom : (A - 1) * ∑ j ∈ Finset.range p, A ^ j = A ^ p - 1 := by
      zify [hA1, _root_.Nat.one_le_pow p A (by omega)]; linarith [geom_sum_mul (A : ℤ) p]
    have hmul_lhs : (q - 1) * σ 1 (q ^ (p ^ (e + 1) - 1)) = A ^ p - 1 := by
      have h := _root_.Nat.mul_pred_sigma_one_prime_pow hq (p ^ (e + 1) - 1)
      rw [_root_.Nat.sub_add_cancel (_root_.Nat.one_le_pow (e + 1) p hp.pos)] at h
      simpa [A, pow_succ, pow_mul] using h
    have hmul_A : (q - 1) * σ 1 (q ^ (p ^ e - 1)) = A - 1 := by
      have h := _root_.Nat.mul_pred_sigma_one_prime_pow hq (p ^ e - 1)
      rwa [_root_.Nat.sub_add_cancel (_root_.Nat.one_le_pow e p hp.pos)] at h
    have hfact : σ 1 (q ^ (p ^ (e + 1) - 1)) =
        σ 1 (q ^ (p ^ e - 1)) * ∑ j ∈ Finset.range p, A ^ j := by
      apply _root_.Nat.mul_left_cancel (_root_.Nat.sub_pos_of_lt hq.one_lt)
      calc (q - 1) * σ 1 (q ^ (p ^ (e + 1) - 1)) = A ^ p - 1 := hmul_lhs
        _ = (A - 1) * ∑ j ∈ Finset.range p, A ^ j := hgeom.symm
        _ = (q - 1) * (σ 1 (q ^ (p ^ e - 1)) * ∑ j ∈ Finset.range p, A ^ j) := by
          rw [← hmul_A]; ring
    have hAmod : A ≡ 1 [MOD p] := by simpa [A, one_pow] using hmod.pow (p ^ e)
    rw [hfact]; exact mul_modEq_pow_succ_succ hp.two_le ih (geom_sum_modEq_sq hp hp2 hAmod hA1)

/-! ### Part 2: Exclusion $2\beta + 1 \ne p^e$ -/

private lemma sigma_one_prime_pow_modEq_one {p a : ℕ} (hp : p.Prime) :
    σ 1 (p ^ a) ≡ 1 [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  cases a with
  | zero => simp
  | succ k => simp [ArithmeticFunction.sigma_prime_pow_succ hp k]

private lemma not_prime_dvd_sigma_one_prime_pow {p a : ℕ} (hp : p.Prime) :
    ¬ p ∣ σ 1 (p ^ a) := fun hdvd ↦ by
  have h1 : σ 1 (p ^ a) % p = 1 % p := sigma_one_prime_pow_modEq_one hp
  rw [_root_.Nat.dvd_iff_mod_eq_zero.mp hdvd, _root_.Nat.mod_eq_of_lt hp.one_lt] at h1; omega

private lemma prod_primeFactors_split_uniform {n p β : ℕ} (hn0 : n ≠ 0)
    (hp_mem : p ∈ n.primeFactors)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ p → n.factorization q = 2 * β) :
    n = p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ (2 * β) := by
  nth_rw 1 [_root_.Nat.prod_primeFactors_pow_factorization hn0]
  rw [← Finset.mul_prod_erase n.primeFactors _ hp_mem]
  congr 1; exact Finset.prod_congr rfl fun q hq ↦ by
    rw [Finset.mem_erase] at hq; rw [hunif q hq.2 hq.1]

private lemma sigma_one_split_uniform {n p β : ℕ} (hn0 : n ≠ 0)
    (hp_mem : p ∈ n.primeFactors)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ p → n.factorization q = 2 * β) :
    σ 1 n = σ 1 (p ^ n.factorization p) * ∏ q ∈ n.primeFactors.erase p, σ 1 (q ^ (2 * β)) := by
  rw [_root_.Nat.sigma_one_eq_prod_primeFactors hn0,
    ← Finset.mul_prod_erase n.primeFactors _ hp_mem]
  congr 1; exact Finset.prod_congr rfl fun q hq ↦ by
    rw [Finset.mem_erase] at hq; rw [hunif q hq.2 hq.1]

private lemma modEq_one_pow_of_not_dvd {p q e : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) :
    q ^ (p ^ e - 1) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := fun h ↦ hq ((ZMod.natCast_eq_zero_iff q p).mp h)
  rcases (by simpa [one_pow] using _root_.Nat.sub_dvd_pow_sub_pow p 1 e : p - 1 ∣ p ^ e - 1) with
    ⟨k, hk⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hq0]

private lemma sigma_one_modEq_one_of_not_modEq_one {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (hnot : ¬ q ≡ 1 [MOD p]) : σ 1 (q ^ (p ^ e - 1)) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hflt := modEq_one_pow_of_not_dvd (e := e) hp fun h ↦
    hqp ((_root_.Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
  have hpe_pos : 1 ≤ p ^ e := _root_.Nat.one_le_pow e p hp.pos
  have hmul : (q - 1) * σ 1 (q ^ (p ^ e - 1)) = q ^ (p ^ e) - 1 := by
    have h := _root_.Nat.mul_pred_sigma_one_prime_pow hq (p ^ e - 1)
    rwa [_root_.Nat.sub_add_cancel hpe_pos] at h
  have hcast := congrArg (_root_.Nat.cast (R := ZMod p)) hmul
  rw [_root_.Nat.cast_mul, _root_.Nat.cast_sub hq.one_le,
    _root_.Nat.cast_sub (_root_.Nat.one_le_pow _ q hq.pos),
    _root_.Nat.cast_one, _root_.Nat.cast_pow] at hcast
  have hqpow : (q : ZMod p) ^ (p ^ e) = (q : ZMod p) := by
    have hflt_z : (q : ZMod p) ^ (p ^ e - 1) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hflt
    rw [← _root_.Nat.sub_add_cancel hpe_pos, pow_succ, hflt_z, one_mul]
  rw [hqpow] at hcast
  have hne : ((q : ZMod p) - 1) ≠ 0 := fun h0 ↦
    hnot ((ZMod.natCast_eq_natCast_iff q 1 p).mp (by simpa using sub_eq_zero.mp h0))
  exact (ZMod.natCast_eq_natCast_iff _ 1 p).mp
    (by simpa using mul_left_cancel₀ hne (by rw [hcast, mul_one]))

private lemma sigma_one_prime_pow_div_modEq_one {p q e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hmod : q ≡ 1 [MOD p]) :
    p ^ e ∣ σ 1 (q ^ (p ^ e - 1)) ∧ σ 1 (q ^ (p ^ e - 1)) / p ^ e ≡ 1 [MOD p] := by
  have hcong := mod_pow_succ_sigma_one_prime_pow_of_modEq_one hp hp2 hq hmod (e := e)
  have hlt : p ^ e < p ^ (e + 1) := by
    rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hp.pos e) hp.one_lt
  set m := σ 1 (q ^ (p ^ e - 1)); set k := m / p ^ (e + 1)
  have hm_mod : m % p ^ (e + 1) = p ^ e := by
    simpa [_root_.Nat.ModEq, _root_.Nat.mod_eq_of_lt hlt] using hcong
  have hm_eq : m = p ^ e * (1 + p * k) := by
    have hdiv := _root_.Nat.div_add_mod m (p ^ (e + 1))
    rw [hm_mod] at hdiv; change p ^ (e + 1) * k + p ^ e = m at hdiv; rw [← hdiv, pow_succ]; ring
  refine ⟨⟨1 + p * k, hm_eq⟩, ?_⟩
  rw [hm_eq, _root_.Nat.mul_div_cancel_left _ (pow_pos hp.pos e), _root_.Nat.modEq_iff_dvd]
  push_cast; exact ⟨-(k : ℤ), by ring⟩

/-- If $n$ is an odd perfect number whose non-Euler prime factors all appear to the same even
exponent $2\beta$, then $2\beta + 1$ cannot equal $p^e$ for the Euler prime
$p = n.\mathrm{eulerSpecialPrime}$ and any $e \in \mathbb{N}$. -/
theorem not_two_mul_add_one_eq_eulerSpecialPrime_pow_of_odd_perfect {n β e : ℕ}
    (ho : Odd n) (hp : n.Perfect)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β) :
    2 * β + 1 ≠ n.eulerSpecialPrime ^ e := by
  intro hpe
  set p := n.eulerSpecialPrime; set α := n.factorization p; set Q := n.primeFactors.erase p
  have hn0 : n ≠ 0 := hp.2.ne'
  have hp_mem : p ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
  have hp_pr : p.Prime := _root_.Nat.prime_of_mem_primeFactors hp_mem
  have h5p : 5 ≤ p := hp_pr.five_le_of_mod_four_eq_one
    (hp.prime_mod_four_eq_one_of_odd_factorization ho (hp.odd_factorization_eulerSpecialPrime ho))
  have h2β : 2 * β = p ^ e - 1 := by omega
  -- Step 1: Split `2 * n = σ 1 n` over the Euler prime `p` and partition `Q` into
  -- `S` (`≡ 1 [MOD p]`) and `T` (`≢ 1 [MOD p]`).
  have hn_split := prod_primeFactors_split_uniform hn0 hp_mem hunif
  have hsig_split := sigma_one_split_uniform hn0 hp_mem hunif
  have h2n : 2 * n = σ 1 n := hp.sigma_one_eq_two_mul.symm
  set S := Q.filter (fun q ↦ q ≡ 1 [MOD p]); set T := Q.filter (fun q ↦ ¬ q ≡ 1 [MOD p])
  have hQT : ∏ q ∈ Q, σ 1 (q ^ (2 * β)) =
      (∏ q ∈ S, σ 1 (q ^ (2 * β))) * ∏ q ∈ T, σ 1 (q ^ (2 * β)) :=
    (Finset.prod_filter_mul_prod_filter_not Q _ _).symm
  have hS_step : ∀ q ∈ S,
      p ^ e ∣ σ 1 (q ^ (2 * β)) ∧ σ 1 (q ^ (2 * β)) / p ^ e ≡ 1 [MOD p] := fun q hq ↦ by
    rw [Finset.mem_filter] at hq
    have hq_pr := _root_.Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq.1)
    rw [h2β]
    exact sigma_one_prime_pow_div_modEq_one hp_pr (by omega) hq_pr hq.2
  set RS := ∏ q ∈ S, (σ 1 (q ^ (2 * β)) / p ^ e)
  have hS_prod : ∏ q ∈ S, σ 1 (q ^ (2 * β)) = p ^ (e * S.card) * RS := by
    have h1 := Finset.prod_congr (s₁ := S) rfl fun q hq ↦
      (_root_.Nat.mul_div_cancel' (hS_step q hq).1).symm
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
  -- Step 2: Compare `p`-adic valuations in `p ^ α * L = p ^ (e * S.card) * R` to deduce `L = R`.
  set L := 2 * ∏ q ∈ Q, q ^ (2 * β)
  set R := σ 1 (p ^ α) * (∏ q ∈ T, σ 1 (q ^ (2 * β))) * RS
  have hEq : p ^ α * L = p ^ (e * S.card) * R := by
    have h1 : 2 * n = p ^ α * L := by rw [hn_split]; ring
    have h2 : σ 1 n = p ^ (e * S.card) * R := by rw [hsig_split, hQT, hS_prod]; ring
    omega
  have hL_mod : L ≡ 2 [MOD p] := by
    have hprod : ∏ q ∈ Q, q ^ (2 * β) ≡ ∏ _q ∈ Q, 1 [MOD p] := modEq_prod fun q hq ↦ by
      rw [Finset.mem_erase] at hq; rw [h2β]
      exact modEq_one_pow_of_not_dvd hp_pr fun h ↦
        hq.1 ((_root_.Nat.prime_dvd_prime_iff_eq hp_pr
          (_root_.Nat.prime_of_mem_primeFactors hq.2)).mp h).symm
    simpa [L] using (by simpa using hprod : ∏ q ∈ Q, q ^ (2 * β) ≡ 1 [MOD p]).mul_left 2
  have hR_mod : R ≡ 1 [MOD p] := by
    have hT : ∏ q ∈ T, σ 1 (q ^ (2 * β)) ≡ ∏ _q ∈ T, 1 [MOD p] := modEq_prod fun q hq ↦ by
      rw [Finset.mem_filter, Finset.mem_erase] at hq; rw [h2β]
      exact sigma_one_modEq_one_of_not_modEq_one hp_pr
        (_root_.Nat.prime_of_mem_primeFactors hq.1.2) hq.1.1 hq.2
    have hRS : RS ≡ ∏ _q ∈ S, 1 [MOD p] := modEq_prod fun q hq ↦ (hS_step q hq).2
    have hT1 : ∏ q ∈ T, σ 1 (q ^ (2 * β)) ≡ 1 [MOD p] := by simpa using hT
    have hRS1 : RS ≡ 1 [MOD p] := by simpa using hRS
    simpa [R] using ((sigma_one_prime_pow_modEq_one hp_pr (a := α)).mul hT1).mul hRS1
  have hL_ndvd : ¬ p ∣ L := fun hdvd ↦ by
    have h1 : L % p = 2 % p := hL_mod
    rw [_root_.Nat.dvd_iff_mod_eq_zero.mp hdvd, _root_.Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hR_ndvd : ¬ p ∣ R := fun hdvd ↦ by
    have h1 : R % p = 1 % p := hR_mod
    rw [_root_.Nat.dvd_iff_mod_eq_zero.mp hdvd, _root_.Nat.mod_eq_of_lt hp_pr.one_lt] at h1; omega
  have hL0 : L ≠ 0 := fun h ↦ hL_ndvd (by simp [h])
  have hR0 : R ≠ 0 := fun h ↦ hR_ndvd (by simp [h])
  have hα_eq : α = e * S.card := by
    have hfac := congrArg (fun m ↦ m.factorization p) hEq
    simp only [_root_.Nat.factorization_mul (pow_ne_zero _ hp_pr.ne_zero) hL0,
      _root_.Nat.factorization_mul (pow_ne_zero _ hp_pr.ne_zero) hR0, FunLike.coe_add,
      Pi.add_apply, hp_pr.factorization_pow, Finsupp.single_eq_same,
      _root_.Nat.factorization_eq_zero_of_not_dvd hL_ndvd,
      _root_.Nat.factorization_eq_zero_of_not_dvd hR_ndvd, add_zero] at hfac
    exact hfac
  -- Step 3: Cancel `p ^ α` and reduce modulo `p ≥ 5` to get `2 ≡ 1 [MOD p]`.
  have hLR : L = R := _root_.Nat.mul_left_cancel (pow_pos hp_pr.pos _) (hα_eq ▸ hEq)
  have hmod21 : 2 % p = 1 % p := hL_mod.symm.trans (hLR ▸ hR_mod)
  rw [_root_.Nat.mod_eq_of_lt (by omega), _root_.Nat.mod_eq_of_lt hp_pr.one_lt] at hmod21; omega

/-! ### Part 3: Yamada's Uniform-Exponent Prime-Factor Bound -/

private lemma eq_prime_pow_of_primeFactors_eq {m p : ℕ} (hm : 1 < m)
    (hall : ∀ r ∈ m.primeFactors, r = p) : ∃ a : ℕ, 1 ≤ a ∧ m = p ^ a := by
  have hm0 : m ≠ 0 := by omega
  have hne : m.primeFactors.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro hemp
    have hprod := _root_.Nat.prod_primeFactors_pow_factorization hm0
    rw [hemp, Finset.prod_empty] at hprod; omega
  have hsub : m.primeFactors = {p} := by
    ext r; simp only [Finset.mem_singleton]
    refine ⟨hall r, fun hr ↦ ?_⟩
    rcases hne with ⟨r₀, hr₀⟩; rw [hr, ← hall r₀ hr₀]; exact hr₀
  refine ⟨m.factorization p,
    _root_.Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by simp [hsub] : p ∈ m.primeFactors)),
    ?_⟩
  have hprod := _root_.Nat.prod_primeFactors_pow_factorization hm0
  rwa [hsub, Finset.prod_singleton] at hprod

private lemma exists_prime_dvd_two_mul_add_one_ne {n β : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hβ : 2 ≤ β)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ 2 * β + 1 ∧ ℓ ≠ n.eulerSpecialPrime ∧ ℓ ≠ 2 := by
  by_contra hnone; push Not at hnone
  obtain ⟨e, _, hpe⟩ := eq_prime_pow_of_primeFactors_eq (m := 2 * β + 1)
    (p := n.eulerSpecialPrime) (by omega) fun r hr ↦ by
      have hr_dvd := _root_.Nat.dvd_of_mem_primeFactors hr
      by_contra hrp
      have := hnone r (_root_.Nat.prime_of_mem_primeFactors hr) hr_dvd hrp
      rw [this] at hr_dvd; omega
  exact not_two_mul_add_one_eq_eulerSpecialPrime_pow_of_odd_perfect ho hp hunif hpe

private lemma prod_sigma_one_erase_dvd_self {n β : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β) :
    ∏ q ∈ n.primeFactors.erase n.eulerSpecialPrime, σ 1 (q ^ (2 * β)) ∣ n := by
  have hsig := sigma_one_split_uniform hp.2.ne' (hp.eulerSpecialPrime_mem_primeFactors ho) hunif
  rw [hp.sigma_one_eq_two_mul] at hsig
  have hodd_prod : Odd (∏ q ∈ n.primeFactors.erase n.eulerSpecialPrime, σ 1 (q ^ (2 * β))) :=
    _root_.Nat.odd_finset_prod fun q hq ↦ _root_.Nat.odd_sigma_one_prime_pow_of_even
      (_root_.Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
      (_root_.Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho
        (Finset.mem_of_mem_erase hq)).1
      ⟨β, by ring⟩
  have hcop : (∏ q ∈ n.primeFactors.erase n.eulerSpecialPrime, σ 1 (q ^ (2 * β))).Coprime 2 := by
    rcases hodd_prod with ⟨k, hk⟩; rw [_root_.Nat.coprime_two_right, _root_.Nat.odd_iff]; omega
  exact hcop.dvd_of_dvd_mul_left
    ⟨σ 1 (n.eulerSpecialPrime ^ n.factorization n.eulerSpecialPrime), by linarith⟩

private lemma card_filter_dvd_sigma_one_le {n β r : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β)
    (hr : r.Prime) (hrp : r ≠ n.eulerSpecialPrime) :
    ((n.primeFactors.erase n.eulerSpecialPrime).filter
      (fun q ↦ r ∣ σ 1 (q ^ (2 * β)))).card ≤ 2 * β := by
  set Q := n.primeFactors.erase n.eulerSpecialPrime
  set F := Q.filter (fun q ↦ r ∣ σ 1 (q ^ (2 * β)))
  have hpow_dvd : r ^ F.card ∣ ∏ q ∈ F, σ 1 (q ^ (2 * β)) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ (Finset.mem_filter.mp hq).2
  have hle : F.card ≤ n.factorization r := (hr.pow_dvd_iff_le_factorization hp.2.ne').mp
    ((hpow_dvd.trans (Finset.prod_dvd_prod_of_subset F Q _ (Finset.filter_subset _ Q))).trans
      (prod_sigma_one_erase_dvd_self ho hp hunif))
  by_cases hrmem : r ∈ n.primeFactors
  · rwa [hunif r hrmem hrp] at hle
  · have hndvd : ¬ r ∣ n := fun hdvd ↦
      hrmem (_root_.Nat.mem_primeFactors.mpr ⟨hr, hdvd, hp.2.ne'⟩)
    rw [_root_.Nat.factorization_eq_zero_of_not_dvd hndvd] at hle; omega

private lemma dvd_sigma_one_of_isZsigmondyPrime {q d m r : ℕ}
    (hq : q.Prime) (hd1 : 1 < d) (hdm : d ∣ m + 1) (hz : _root_.Nat.IsZsigmondyPrime q d r) :
    r ∣ σ 1 (q ^ m) := by
  have hdvd_pow : r ∣ q ^ (m + 1) - 1 :=
    hz.dvd.trans (_root_.Nat.pow_sub_one_dvd_pow_sub_one q hdm)
  rw [← _root_.Nat.mul_pred_sigma_one_prime_pow hq m] at hdvd_pow
  exact (hz.prime.dvd_mul.mp hdvd_pow).resolve_left
    (by simpa [pow_one] using hz.not_dvd_of_lt one_pos hd1)

private lemma not_dvd_sigma_one_prime_pow_of_prime_eq {q ℓ β : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hℓ_eq : ℓ = 2 * β + 1) (hnot : ¬ q ≡ 1 [MOD ℓ]) :
    ¬ ℓ ∣ σ 1 (q ^ (2 * β)) := fun hdvd ↦ by
  by_cases hqℓ : q = ℓ
  · exact not_prime_dvd_sigma_one_prime_pow hℓ (hqℓ ▸ hdvd)
  · have hord1 : orderOf (q : ZMod ℓ) ∣ ℓ := by
      have h := (_root_.Nat.dvd_sigma_one_prime_pow_iff_orderOf_dvd hq hℓ hnot).mp hdvd
      rwa [← hℓ_eq] at h
    have hord_dvd_one : orderOf (q : ZMod ℓ) ∣ 1 := by
      have hsub := _root_.Nat.dvd_sub hord1
        (_root_.Nat.orderOf_natCast_dvd_sub_one_of_prime_ne hq hℓ hqℓ)
      rwa [show ℓ - (ℓ - 1) = 1 by have := hℓ.one_lt; omega] at hsub
    exact hnot (_root_.Nat.orderOf_natCast_eq_one_iff_modEq_one.mp
      (_root_.Nat.dvd_one.mp hord_dvd_one))

private lemma prime_eq_or_modEq_one_of_dvd_sigma_one_prime_pow {q r ℓ β : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hℓ : ℓ.Prime) (hℓ_eq : ℓ = 2 * β + 1)
    (hdvd : r ∣ σ 1 (q ^ (2 * β))) : r = ℓ ∨ r ≡ 1 [MOD ℓ] := by
  have hqr : q ≠ r := fun h ↦
    not_prime_dvd_sigma_one_prime_pow hq (by rw [← h] at hdvd; exact hdvd)
  by_cases hqmodr : q ≡ 1 [MOD r]
  · left; exact (_root_.Nat.prime_dvd_prime_iff_eq hr hℓ).mp
      (hℓ_eq ▸ (_root_.Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one hq hr hr2 hqmodr).mp hdvd)
  · right
    have hord_dvd : orderOf (q : ZMod r) ∣ ℓ :=
      hℓ_eq ▸ (_root_.Nat.dvd_sigma_one_prime_pow_iff_orderOf_dvd hq hr hqmodr).mp hdvd
    have hord_eq : orderOf (q : ZMod r) = ℓ :=
      (hℓ.eq_one_or_self_of_dvd _ hord_dvd).resolve_left fun h1 ↦
        hqmodr (_root_.Nat.orderOf_natCast_eq_one_iff_modEq_one.mp h1)
    exact ((_root_.Nat.modEq_iff_dvd' hr.one_le).mpr
      (hord_eq ▸ _root_.Nat.orderOf_natCast_dvd_sub_one_of_prime_ne hq hr hqr)).symm

private lemma prod_prime_pow_dvd_of_dvd {S : Finset ℕ} {k m : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hdvd : ∀ q ∈ S, q ^ k ∣ m) : ∏ q ∈ S, q ^ k ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : _root_.Nat.Coprime (a ^ k) (∏ q ∈ s, q ^ k) :=
      (_root_.Nat.Coprime.prod_right fun q hq ↦
        ((_root_.Nat.coprime_primes (hS a (Finset.mem_insert_self a s))
          (hS q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)).pow_right k).pow_left k
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))

private lemma card_divisors_prod_prime_pow {S : Finset ℕ} {k : ℕ} (hS : ∀ q ∈ S, q.Prime) :
    σ 0 (∏ q ∈ S, q ^ k) = (k + 1) ^ S.card := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod (fun q ↦ q ^ k) S
    (fun a ha b hb hab ↦ ((_root_.Nat.coprime_primes (hS a ha) (hS b hb)).mpr hab).pow k k),
    Finset.prod_congr rfl fun q hq ↦ ArithmeticFunction.sigma_zero_apply_prime_pow (hS q hq)
      (i := k),
    Finset.prod_const]

private lemma poly_lt_two_mul_pow {β m : ℕ} (hβ : 2 ≤ β) (hm : 2 ≤ m) :
    4 * β ^ 2 + 2 * β + m + 3 < 2 * (2 * β) ^ m := by
  induction m, hm using _root_.Nat.le_induction with
  | base => rw [show 2 * (2 * β) ^ 2 = 8 * β ^ 2 by ring]; nlinarith
  | succ k hk ih => rw [show 2 * (2 * β) ^ (k + 1) = 2 * β * (2 * (2 * β) ^ k) by ring]; nlinarith

private lemma subset_sigma_one_filter_of_composite_shift {n β ℓ : ℕ}
    (ho : Odd n) (hn0 : n ≠ 0) (hβ : 2 ≤ β)
    (hQ_dvd_n : ∏ q ∈ n.primeFactors.erase n.eulerSpecialPrime, σ 1 (q ^ (2 * β)) ∣ n)
    (h3ℓ : 3 ≤ ℓ) (hℓ_dvd : ℓ ∣ 2 * β + 1) (hℓ_lt : ℓ < 2 * β + 1) :
    n.primeFactors.erase n.eulerSpecialPrime ⊆
      (n.primeFactors.erase n.eulerSpecialPrime).filter (fun q ↦
        ∃ r ∈ (n.primeFactors.erase n.eulerSpecialPrime).filter (fun r ↦ r ≡ 1 [MOD ℓ]),
          r ∣ σ 1 (q ^ (2 * β))) := by
  set p := n.eulerSpecialPrime
  set Q := n.primeFactors.erase p
  intro q hq
  rw [Finset.mem_filter]; refine ⟨hq, ?_⟩
  have hq_mem := Finset.mem_of_mem_erase hq
  have hq_pr := _root_.Nat.prime_of_mem_primeFactors hq_mem
  have h3q := (_root_.Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hq_mem).2
  rcases _root_.Nat.exists_isZsigmondyPrime_of_three_le h3q h3ℓ with ⟨r₁, hz₁⟩
  rcases _root_.Nat.exists_isZsigmondyPrime_of_three_le h3q (by omega : 3 ≤ 2 * β + 1) with
    ⟨r₂, hz₂⟩
  have hr12 : r₁ ≠ r₂ := hz₁.ne_of_ne hz₂ (ne_of_lt hℓ_lt)
  have hz_props : ∀ {d r : ℕ}, ℓ ∣ d → d ∣ 2 * β + 1 → _root_.Nat.IsZsigmondyPrime q d r →
      r ∈ n.primeFactors ∧ r ≡ 1 [MOD ℓ] ∧ r ∣ σ 1 (q ^ (2 * β)) := fun hℓd hdm hz ↦ by
    have hd1 : 1 < _ := lt_of_lt_of_le (by omega)
      (_root_.Nat.le_of_dvd (_root_.Nat.pos_of_dvd_of_pos hdm (by omega)) hℓd)
    have hrdvd := dvd_sigma_one_of_isZsigmondyPrime hq_pr hd1 hdm hz
    have hrn := (hrdvd.trans (Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ (2 * β))) hq)).trans
      hQ_dvd_n
    exact ⟨_root_.Nat.mem_primeFactors.mpr ⟨hz.prime, hrn, hn0⟩,
      ((_root_.Nat.modEq_iff_dvd' hz.prime.one_le).mpr (hℓd.trans hz.dvd_sub_one)).symm, hrdvd⟩
  obtain ⟨hr₁_mem, hr₁_mod, hr₁_dvd⟩ := hz_props (dvd_refl ℓ) hℓ_dvd hz₁
  obtain ⟨hr₂_mem, hr₂_mod, hr₂_dvd⟩ := hz_props hℓ_dvd (dvd_refl _) hz₂
  by_cases h1p : r₁ = p
  · exact ⟨r₂, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h ↦ hr12 (h1p.trans h.symm), hr₂_mem⟩, hr₂_mod⟩, hr₂_dvd⟩
  · exact ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1p, hr₁_mem⟩, hr₁_mod⟩, hr₁_dvd⟩

private lemma sigma_one_pow_eq_eulerSpecialPrime_pow_of_notMem {n β ℓ q : ℕ}
    (ho : Odd n) (hn0 : n ≠ 0) (hβ : 2 ≤ β)
    (hQ_dvd_n : ∏ q ∈ n.primeFactors.erase n.eulerSpecialPrime, σ 1 (q ^ (2 * β)) ∣ n)
    (hℓ_pr : ℓ.Prime) (hℓ_eq : ℓ = 2 * β + 1)
    (hqQ : q ∈ n.primeFactors.erase n.eulerSpecialPrime)
    (hqQ₁ : q ∉ (n.primeFactors.erase n.eulerSpecialPrime).filter (fun q ↦
      ∃ r ∈ (n.primeFactors.erase n.eulerSpecialPrime).filter (fun r ↦ r ≡ 1 [MOD ℓ]),
        r ∣ σ 1 (q ^ (2 * β))))
    (hqR : q ∉ (n.primeFactors.erase n.eulerSpecialPrime).filter (fun r ↦ r ≡ 1 [MOD ℓ])) :
    ∃ a : ℕ, 1 ≤ a ∧ σ 1 (q ^ (2 * β)) = n.eulerSpecialPrime ^ a := by
  have hq_mem := Finset.mem_of_mem_erase hqQ
  have hq_pr := _root_.Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd := (_root_.Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hq_mem).1
  have hℓ_ndvd := not_dvd_sigma_one_prime_pow_of_prime_eq hq_pr hℓ_pr hℓ_eq
    fun hm ↦ hqR (Finset.mem_filter.mpr ⟨hqQ, hm⟩)
  have hsig_odd : Odd (σ 1 (q ^ (2 * β))) :=
    _root_.Nat.odd_sigma_one_prime_pow_of_even hq_pr hq_odd ⟨β, by ring⟩
  have hsig_gt : 1 < σ 1 (q ^ (2 * β)) := by
    have hsucc := ArithmeticFunction.sigma_prime_pow_succ (j := 1) hq_pr (2 * β - 1)
    rw [show 2 * β - 1 + 1 = 2 * β by omega, pow_one] at hsucc
    have hpos := _root_.Nat.one_le_of_lt
      (ArithmeticFunction.sigma_pos 1 (q ^ (2 * β - 1)) (pow_ne_zero _ hq_pr.ne_zero))
    have := hq_pr.two_le; nlinarith
  refine eq_prime_pow_of_primeFactors_eq hsig_gt fun r hr ↦ ?_
  have hr_pr := _root_.Nat.prime_of_mem_primeFactors hr
  have hr_dvd := _root_.Nat.dvd_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := fun h2 ↦ by rw [h2] at hr_dvd; rcases hsig_odd with ⟨k, hk⟩; omega
  have hr_mem : r ∈ n.primeFactors := _root_.Nat.mem_primeFactors.mpr
    ⟨hr_pr, (hr_dvd.trans (Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ (2 * β))) hqQ)).trans
      hQ_dvd_n, hn0⟩
  rcases prime_eq_or_modEq_one_of_dvd_sigma_one_prime_pow hq_pr hr_pr hr2 hℓ_pr hℓ_eq hr_dvd
    with rfl | hrmod
  · exact absurd hr_dvd hℓ_ndvd
  · by_contra hrp
    exact hqQ₁ (Finset.mem_filter.mpr ⟨hqQ, ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hrp, hr_mem⟩, hrmod⟩, hr_dvd⟩⟩)

private lemma pow_dvd_euler_factorization_succ_of_mem_sdiff {n β ℓ q a : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hβ : 2 ≤ β) (h5p : 5 ≤ n.eulerSpecialPrime)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β)
    (hℓ_pr : ℓ.Prime) (hℓ_eq : ℓ = 2 * β + 1)
    (hqℓ : q ≠ ℓ) (hqQ : q ∈ n.primeFactors.erase n.eulerSpecialPrime)
    (hqR : q ∉ (n.primeFactors.erase n.eulerSpecialPrime).filter (fun r ↦ r ≡ 1 [MOD ℓ]))
    (ha1 : 1 ≤ a) (hsig_eq : σ 1 (q ^ (2 * β)) = n.eulerSpecialPrime ^ a) :
    q ^ (2 * β - 1) ∣ n.factorization n.eulerSpecialPrime + 1 := by
  set p := n.eulerSpecialPrime; set α := n.factorization p
  set Q := n.primeFactors.erase p
  have hn0 : n ≠ 0 := hp.2.ne'
  have hp_mem : p ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
  have hp_pr : p.Prime := _root_.Nat.prime_of_mem_primeFactors hp_mem
  have hq_mem := Finset.mem_of_mem_erase hqQ
  have hq_pr := _root_.Nat.prime_of_mem_primeFactors hq_mem
  have hq2 : q ≠ 2 := by
    rcases (_root_.Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hq_mem).1 with ⟨k, hk⟩
    omega
  have hq_ndvd_Q : ∀ r ∈ Q, ¬ q ∣ σ 1 (r ^ (2 * β)) := fun r hrQ hqdvd ↦ by
    rcases prime_eq_or_modEq_one_of_dvd_sigma_one_prime_pow
      (_root_.Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hrQ)) hq_pr hq2 hℓ_pr
      hℓ_eq hqdvd with hqeq | hqmod
    · exact hqℓ hqeq
    · exact hqR (Finset.mem_filter.mpr ⟨hqQ, hqmod⟩)
  have hqpow_dvd_sigp : q ^ (2 * β) ∣ σ 1 (p ^ α) := by
    have hcop_prod : (q ^ (2 * β)).Coprime (∏ r ∈ Q, σ 1 (r ^ (2 * β))) :=
      (_root_.Nat.Coprime.prod_right fun r hr ↦ hq_pr.coprime_iff_not_dvd.mpr
        (hq_ndvd_Q r hr)).pow_left (2 * β)
    have hqpow_dvd_n : q ^ (2 * β) ∣ n := by
      rw [← hunif q hq_mem (Finset.mem_erase.mp hqQ).1]; exact _root_.Nat.ordProj_dvd n q
    have hsig_n := sigma_one_split_uniform hn0 hp_mem hunif
    rw [hp.sigma_one_eq_two_mul] at hsig_n
    exact hcop_prod.dvd_of_dvd_mul_right (hsig_n ▸ hqpow_dvd_n.trans (dvd_mul_left n 2))
  have : Fact q.Prime := ⟨hq_pr⟩
  by_cases hpq_mod : p ≡ 1 [MOD q]
  · have h2β_dvd : q ^ (2 * β) ∣ α + 1 :=
      (_root_.Nat.pow_dvd_sigma_one_prime_pow_iff_of_modEq_one hp_pr hq_pr hq2 hpq_mod).mp
        hqpow_dvd_sigp
    exact (_root_.Nat.pow_dvd_pow q (by omega : 2 * β - 1 ≤ 2 * β)).trans h2β_dvd
  · have h_notmod :=
      (_root_.Nat.pow_dvd_sigma_one_prime_pow_iff_of_not_modEq_one hp_pr hq_pr hq2 hpq_mod
        (by omega : 1 ≤ 2 * β)).mp hqpow_dvd_sigp
    have hsub_eq : p ^ a - 1 = q * σ 1 (q ^ (2 * β - 1)) := by
      have hsucc := ArithmeticFunction.sigma_prime_pow_succ (j := 1) hq_pr (2 * β - 1)
      rw [show 2 * β - 1 + 1 = 2 * β by omega, pow_one, hsig_eq] at hsucc; omega
    have hval_pa_sub : (p ^ a - 1).factorization q = 1 := by
      have hndvd := not_prime_dvd_sigma_one_prime_pow hq_pr (a := 2 * β - 1)
      rw [hsub_eq, _root_.Nat.factorization_mul hq_pr.ne_zero (fun h ↦ hndvd (by simp [h])),
        FunLike.coe_add, Pi.add_apply, hq_pr.factorization_self,
        _root_.Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    have hord_dvd_a : orderOf (p : ZMod q) ∣ a := by
      apply orderOf_dvd_of_pow_eq_one
      have h0 : ((p ^ a - 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ q).mpr ⟨σ 1 (q ^ (2 * β - 1)), hsub_eq⟩
      rw [_root_.Nat.cast_sub (_root_.Nat.one_le_pow a p hp_pr.pos), _root_.Nat.cast_pow,
        _root_.Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hpa_sub0 : p ^ a - 1 ≠ 0 := by
      have := (_root_.Nat.pow_le_pow_left h5p 1).trans (_root_.Nat.pow_le_pow_right hp_pr.pos ha1)
      omega
    have hmult_le : _root_.Nat.multOrderPadicVal q p ≤ 1 := by
      rw [_root_.Nat.multOrderPadicVal_eq_factorization hq_pr]
      have := (hq_pr.pow_dvd_iff_le_factorization hpa_sub0).mp
        ((_root_.Nat.ordProj_dvd _ q).trans (_root_.Nat.pow_sub_one_dvd_pow_sub_one p hord_dvd_a))
      omega
    exact (_root_.Nat.pow_dvd_pow q
      (by omega : 2 * β - 1 ≤ 2 * β - _root_.Nat.multOrderPadicVal q p)).trans h_notmod.2

private lemma card_filter_three_le_divisors_le {n β : ℕ} (ho : Odd n) (hp : n.Perfect)
    (h5p : 5 ≤ n.eulerSpecialPrime)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β) :
    ((n.factorization n.eulerSpecialPrime + 1).divisors.filter (fun d ↦ 3 ≤ d)).card ≤
      (n.primeFactors.erase n.eulerSpecialPrime).card := by
  set p := n.eulerSpecialPrime; set α := n.factorization p
  have hn0 : n ≠ 0 := hp.2.ne'
  have hp_mem : p ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
  have hp_pr : p.Prime := _root_.Nat.prime_of_mem_primeFactors hp_mem
  refine Finset.card_le_card_of_injOn (fun d ↦ _root_.Nat.zsigmondyPrime p d)
    (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, _root_.Nat.mem_divisors] at hd
    have hz := _root_.Nat.isZsigmondyPrime_zsigmondyPrime
      (_root_.Nat.exists_isZsigmondyPrime_of_three_le (by omega : 3 ≤ p) hd.2)
    have hrdvd_sigp := dvd_sigma_one_of_isZsigmondyPrime hp_pr (by omega) hd.1.1 hz
    have hsig_n := sigma_one_split_uniform hn0 hp_mem hunif
    rw [hp.sigma_one_eq_two_mul] at hsig_n
    have hcop2 : (_root_.Nat.zsigmondyPrime p d).Coprime 2 :=
      (_root_.Nat.coprime_primes hz.prime _root_.Nat.prime_two).mpr (hz.ne_two_of_two_le (by omega))
    have hrdvd_n := hcop2.dvd_of_dvd_mul_left (hsig_n ▸ hrdvd_sigp.trans (dvd_mul_right _ _))
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨fun h ↦ hz.not_dvd_base (by dsimp at h; rw [h]),
        _root_.Nat.mem_primeFactors.mpr ⟨hz.prime, hrdvd_n, hn0⟩⟩)
  · by_contra hne; rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
    exact _root_.Nat.zsigmondyPrime_ne_of_ne
      (_root_.Nat.exists_isZsigmondyPrime_of_three_le (by omega) hd₁.2)
      (_root_.Nat.exists_isZsigmondyPrime_of_three_le (by omega) hd₂.2) hne heq

/-- Yamada (2005), Theorem 1: if $n$ is an odd perfect number and every non-Euler prime factor
$q \mid n$ satisfies $v_q(n) = 2\beta$ with $\beta \ge 2$, then $n$ has at most
$4\beta^2 + 2\beta + 3$ distinct prime factors. -/
theorem card_primeFactors_le_of_uniform_exponent_odd_perfect {n β : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hβ : 2 ≤ β)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β) :
    n.primeFactors.card ≤ 4 * β ^ 2 + 2 * β + 3 := by
  classical
  set p := n.eulerSpecialPrime; set α := n.factorization p; set Q := n.primeFactors.erase p
  have hn0 : n ≠ 0 := hp.2.ne'
  have hp_mem : p ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
  have hp_pr : p.Prime := _root_.Nat.prime_of_mem_primeFactors hp_mem
  have hα_odd : Odd α := hp.odd_factorization_eulerSpecialPrime ho
  have h5p : 5 ≤ p := hp_pr.five_le_of_mod_four_eq_one
    (hp.prime_mod_four_eq_one_of_odd_factorization ho hα_odd)
  have hα4 : α % 4 = 1 := hp.factorization_mod_four_eq_one_of_odd_factorization ho hα_odd
  have hcard_n : n.primeFactors.card = Q.card + 1 := (Finset.card_erase_add_one hp_mem).symm
  have hQ_dvd_n := prod_sigma_one_erase_dvd_self ho hp hunif
  -- Step 1: Pick an odd prime `ℓ ∣ 2 * β + 1` with `ℓ ≠ p` and bound `|R| ≤ 2 * β` and
  -- `|Q₁| ≤ 4 * β ^ 2`.
  rcases exists_prime_dvd_two_mul_add_one_ne ho hp hβ hunif with ⟨ℓ, hℓ_pr, hℓ_dvd, hℓp, hℓ2⟩
  have h3ℓ : 3 ≤ ℓ := by have := hℓ_pr.two_le; omega
  set R := Q.filter (fun r ↦ r ≡ 1 [MOD ℓ])
  set Q₁ := Q.filter (fun q ↦ ∃ r ∈ R, r ∣ σ 1 (q ^ (2 * β)))
  have hR_card : R.card ≤ 2 * β := by
    refine (Finset.card_le_card (t := Q.filter (fun q ↦ ℓ ∣ σ 1 (q ^ (2 * β)))) fun r hr ↦ ?_).trans
      (card_filter_dvd_sigma_one_le ho hp hunif hℓ_pr hℓp)
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, (_root_.Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one
      (_root_.Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr.1)) hℓ_pr hℓ2 hr.2).mpr
      hℓ_dvd⟩
  have hQ₁_card : Q₁.card ≤ 4 * β ^ 2 := by
    have hsub : Q₁ ⊆ R.biUnion (fun r ↦ Q.filter (fun q ↦ r ∣ σ 1 (q ^ (2 * β)))) := fun q hq ↦ by
      rw [Finset.mem_filter] at hq; rcases hq.2 with ⟨r, hrR, hrdvd⟩
      exact Finset.mem_biUnion.mpr ⟨r, hrR, Finset.mem_filter.mpr ⟨hq.1, hrdvd⟩⟩
    have hsum : ∑ r ∈ R, (Q.filter (fun q ↦ r ∣ σ 1 (q ^ (2 * β)))).card ≤ R.card * (2 * β) := by
      have hle : ∑ r ∈ R, (Q.filter (fun q ↦ r ∣ σ 1 (q ^ (2 * β)))).card ≤ ∑ _r ∈ R, (2 * β) :=
        Finset.sum_le_sum fun r hr ↦ by
          have hrQ := (Finset.mem_filter.mp hr).1
          exact card_filter_dvd_sigma_one_le ho hp hunif
            (_root_.Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hrQ))
            (Finset.mem_erase.mp hrQ).1
      simpa [Finset.sum_const, smul_eq_mul] using hle
    exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      (hsum.trans (by nlinarith))
  rcases lt_or_eq_of_le (_root_.Nat.le_of_dvd (by omega) hℓ_dvd) with hℓ_lt | hℓ_eq
  · -- Step 2A: Composite `2 * β + 1` (`ℓ < 2 * β + 1`) forces `Q ⊆ Q₁` via Zsigmondy primes.
    have hQ_sub := subset_sigma_one_filter_of_composite_shift ho hn0 hβ hQ_dvd_n h3ℓ hℓ_dvd hℓ_lt
    have hQ_card : Q.card ≤ 4 * β ^ 2 := (Finset.card_le_card hQ_sub).trans hQ₁_card
    omega
  · -- Step 2B: Prime `ℓ = 2 * β + 1`: isolate `W := Q \ (Q₁ ∪ R)` and `W' := W.erase ℓ`.
    set W := Q \ (Q₁ ∪ R); set W' := W.erase ℓ
    have hQ_upper : Q.card ≤ 4 * β ^ 2 + 2 * β + W'.card + 1 := by
      have hsub : Q ⊆ Q₁ ∪ R ∪ W := fun q hq ↦ by
        by_cases h : q ∈ Q₁ ∪ R
        · exact Finset.mem_union_left W h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, h⟩)
      have h1 : Q.card ≤ Q₁.card + R.card + W.card := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans
          (_root_.Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hW_card : W.card ≤ W'.card + 1 := by
        by_cases hℓW : ℓ ∈ W
        · exact (Finset.card_erase_add_one hℓW).ge
        · simp [W', Finset.erase_eq_of_notMem hℓW]
      omega
    -- Step 3: For each `q ∈ W'`, `q ^ (2 * β - 1) ∣ α + 1`, so
    -- `2 * ∏ q ∈ W', q ^ (2 * β - 1) ∣ α + 1`.
    have hW'_dvd : ∀ q ∈ W', q ^ (2 * β - 1) ∣ α + 1 := fun q hqW' ↦ by
      rw [Finset.mem_erase] at hqW'; rcases hqW' with ⟨hqℓ, hqW⟩
      have hqW_parts := Finset.mem_sdiff.mp hqW
      rw [Finset.mem_union, not_or] at hqW_parts
      obtain ⟨a, ha1, hsig_eq⟩ := sigma_one_pow_eq_eulerSpecialPrime_pow_of_notMem
        ho hn0 hβ hQ_dvd_n hℓ_pr hℓ_eq hqW_parts.1 hqW_parts.2.1 hqW_parts.2.2
      exact pow_dvd_euler_factorization_succ_of_mem_sdiff ho hp hβ h5p hunif hℓ_pr hℓ_eq
        hqℓ hqW_parts.1 hqW_parts.2.2 ha1 hsig_eq
    set P := ∏ q ∈ W', q ^ (2 * β - 1); set M₀ := 2 * P
    have hW'_mem : ∀ q ∈ W', q ∈ n.primeFactors := fun q hq ↦
      Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1
    have hW'_pr : ∀ q ∈ W', q.Prime := fun q hq ↦
      _root_.Nat.prime_of_mem_primeFactors (hW'_mem q hq)
    have h2_cop_P : _root_.Nat.Coprime 2 P := _root_.Nat.Coprime.prod_right fun q hq ↦ by
      rcases (_root_.Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho (hW'_mem q hq)).1 with
        ⟨k, hk⟩
      exact (by rw [_root_.Nat.coprime_two_left, _root_.Nat.odd_iff]; omega :
        _root_.Nat.Coprime 2 q).pow_right _
    have hM₀_dvd : M₀ ∣ α + 1 :=
      h2_cop_P.mul_dvd_of_dvd_of_dvd (by omega) (prod_prime_pow_dvd_of_dvd hW'_pr hW'_dvd)
    have hM₀_div_card : M₀.divisors.card = 2 * (2 * β) ^ W'.card := by
      rw [← ArithmeticFunction.sigma_zero_apply,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2_cop_P,
        card_divisors_prod_prime_pow hW'_pr, show 2 * β - 1 + 1 = 2 * β by omega,
        show σ 0 2 = 2 by simpa [pow_one] using
          ArithmeticFunction.sigma_zero_apply_prime_pow _root_.Nat.prime_two (i := 1)]
    -- Step 4: Zsigmondy injection from `{d ∣ α + 1 : 3 ≤ d}` into `Q` forces `|W'| ≤ 1`.
    set D := (α + 1).divisors.filter (fun d ↦ 3 ≤ d)
    have hD_lower : 2 * (2 * β) ^ W'.card ≤ D.card + 2 := by
      have hsub2 : (α + 1).divisors ⊆ D ∪ ({1, 2} : Finset ℕ) := fun d hd ↦ by
        by_cases h3 : 3 ≤ d
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h3⟩)
        · have hd0 := (_root_.Nat.pos_of_mem_divisors hd).ne'
          exact Finset.mem_union_right _ (by simp [show d = 1 ∨ d = 2 by omega])
      have h1 := Finset.card_le_card (_root_.Nat.divisors_subset_of_dvd (by omega : α + 1 ≠ 0)
        hM₀_dvd)
      have h2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le D {1, 2})
      simp only [Finset.card_pair (by decide : (1 : ℕ) ≠ 2)] at h2; omega
    have hD_le_Q : D.card ≤ Q.card := card_filter_three_le_divisors_le ho hp h5p hunif
    have hW'_le : W'.card ≤ 1 := by
      by_contra hgt; have := poly_lt_two_mul_pow hβ (by omega : 2 ≤ W'.card); omega
    omega

/-! ### Part 4: Squarefree-Factorization Corollary -/

/-- Squarefree-factorization form of Yamada's uniform-exponent bound: if $n = p^\alpha M^{2\beta}$
is an odd perfect number with $p$ prime, $M$ squarefree, $p \nmid M$, and $\beta \ge 2$, then
$n$ has at most $4\beta^2 + 2\beta + 3$ distinct prime factors. -/
theorem card_primeFactors_le_of_eq_prime_pow_mul_squarefree_pow {n p α β M : ℕ}
    (ho : Odd n) (hp : n.Perfect) (hpr : p.Prime) (hM : Squarefree M) (hpM : ¬ p ∣ M)
    (hβ : 2 ≤ β) (hn : n = p ^ α * M ^ (2 * β)) :
    n.primeFactors.card ≤ 4 * β ^ 2 + 2 * β + 3 := by
  have hM0 : M ≠ 0 := hM.ne_zero
  have hn_sq : n = p ^ α * (M ^ β) ^ 2 := by rw [hn, ← pow_mul, mul_comm β 2]
  have hsp : n.eulerSpecialPrime = p := by
    by_contra hne
    exact (_root_.Nat.not_even_iff_odd.mpr (hp.odd_factorization_eulerSpecialPrime ho))
      (_root_.Nat.even_factorization_of_eq_prime_pow_mul_sq hpr (pow_ne_zero β hM0) hn_sq hne)
  have hQ : n.primeFactors.erase p = M.primeFactors := by
    ext q; simp only [Finset.mem_erase, _root_.Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hqp, hq_pr, hq_dvd, _⟩
      refine ⟨hq_pr, ?_, hM0⟩
      have hndvd : ¬ q ∣ p ^ α := fun h ↦
        hqp ((_root_.Nat.prime_dvd_prime_iff_eq hq_pr hpr).mp (hq_pr.dvd_of_dvd_pow h))
      exact hq_pr.dvd_of_dvd_pow ((hq_pr.dvd_mul.mp (hn ▸ hq_dvd)).resolve_left hndvd)
    · rintro ⟨hq_pr, hq_dvd, _⟩
      exact ⟨fun h ↦ hpM (h ▸ hq_dvd), hq_pr,
        hn ▸ (hq_dvd.trans (dvd_pow_self M (by omega : 2 * β ≠ 0))).trans (dvd_mul_left _ _),
        hp.2.ne'⟩
  refine card_primeFactors_le_of_uniform_exponent_odd_perfect ho hp hβ fun q hq_mem hq_ne ↦ ?_
  rw [hsp] at hq_ne
  have hqM : q ∈ M.primeFactors := hQ ▸ Finset.mem_erase.mpr ⟨hq_ne, hq_mem⟩
  have hq_pr := _root_.Nat.prime_of_mem_primeFactors hqM
  have hM_fac : M.factorization q = 1 := by
    have hge1 : 1 ≤ M.factorization q := (hq_pr.pow_dvd_iff_le_factorization hM0).mp
      (by simpa [pow_one] using _root_.Nat.dvd_of_mem_primeFactors hqM)
    have hlt2 : ¬ 2 ≤ M.factorization q := fun h2 ↦ by
      have hsq : q * q ∣ M := by
        rw [← sq]; exact (hq_pr.pow_dvd_iff_le_factorization hM0).mpr h2
      exact hq_pr.ne_one (_root_.Nat.isUnit_iff.mp (hM q hsq))
    omega
  rw [hn, _root_.Nat.factorization_mul (pow_ne_zero α hpr.ne_zero) (pow_ne_zero (2 * β) hM0),
    FunLike.coe_add, Pi.add_apply, hpr.factorization_pow, Finsupp.single_eq_of_ne hq_ne, zero_add,
    _root_.Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hM_fac, mul_one]

end PaperLib.Nat

end

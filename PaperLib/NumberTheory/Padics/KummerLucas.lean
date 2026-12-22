/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.Data.Nat.RadixCarry

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Kummer's Carry Theorem and Lucas's Base-`p` Binomial Congruence

This module develops the classical `p`-adic arithmetic of binomial coefficients via Kummer's carry
theorem and Lucas's base-`p` product congruence. Building on `PaperLib.Data.Nat.RadixCarry` and
the single-step Lucas congruence from `Mathlib.Data.Nat.Choose.Lucas`, it establishes exact
prime-power divisibility criteria for binomial coefficients, multi-digit Lucas congruences in `ℕ`,
`ZMod p`, and arbitrary commutative rings of characteristic `p`, base-`p` digit extraction via
`N.choose (p ^ j)`, prime-power congruence and divisibility tests, modulo-`p` periodicity of
binomial coefficients, and the evaluation of `(p ^ a - 1).choose r` in characteristic `p`. All
results are proved under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.padicValNat_add_choose_eq_radixCarry`,
  `PaperLib.NumberTheory.padicValNat_choose_eq_radixCarry`: Kummer's theorem equating
  `padicValNat p ((m + n).choose m)` to `Nat.radixCarry p m n` (and likewise for `n.choose k`
  when `k ≤ n`).
* `PaperLib.NumberTheory.pow_radixCarry_dvd_add_choose`,
  `PaperLib.NumberTheory.not_pow_succ_radixCarry_dvd_add_choose`,
  `PaperLib.NumberTheory.pow_dvd_add_choose_iff_le_radixCarry`,
  `PaperLib.NumberTheory.prime_dvd_add_choose_iff_pos_radixCarry`: exact prime-power divisibility
  characterization of `(m + n).choose m` via `Nat.radixCarry p m n`.
* `PaperLib.NumberTheory.choose_modEq_prod_range_of_lt_pow`,
  `PaperLib.NumberTheory.choose_modEq_prod_range`,
  `PaperLib.NumberTheory.choose_cast_eq_prod_range_of_lt_pow`,
  `PaperLib.NumberTheory.choose_zmod_eq_prod_range_of_lt_pow`: Lucas's base-`p` product congruence
  in `ℕ`, in any commutative ring of characteristic `p`, and in `ZMod p`.
* `PaperLib.NumberTheory.choose_prime_pow_modEq_digit`,
  `PaperLib.NumberTheory.choose_prime_pow_cast_eq_digit`: base-`p` digit extraction via
  `N.choose (p ^ j)`.
* `PaperLib.NumberTheory.prime_pow_dvd_iff_forall_prime_dvd_choose`,
  `PaperLib.NumberTheory.modEq_prime_pow_iff_forall_choose_prime_pow_modEq`,
  `PaperLib.NumberTheory.choose_modEq_of_modEq_prime_pow`,
  `PaperLib.NumberTheory.choose_prime_pow_sub_one_cast`: prime-power divisibility and congruence
  tests, modulo-`p` periodicity of `M.choose r`, and `((p ^ a - 1).choose r : R) = (-1 : R) ^ r`.

## References

* Ernst Eduard Kummer, *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*,
  Journal für die reine und angewandte Mathematik **44** (1852), 93–146.
  DOI: `10.1515/crll.1852.44.93`.
* Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*,
  American Journal of Mathematics **1** (1878), no. 2, 184–196.
  DOI: `10.2307/2369308`.
* Ronald L. Graham, Donald E. Knuth, and Oren Patashnik,
  *Concrete Mathematics: A Foundation for Computer Science*, 2nd ed., Addison-Wesley, 1994.
  ISBN: `978-0-201-55802-9`.

## Tags

Kummer theorem, Lucas theorem, binomial coefficient, p-adic valuation, base-p digits, carry count
-/

public section

namespace PaperLib.NumberTheory

/-! ### Kummer's `p`-Adic Valuation Theorem for Binomial Coefficients -/

/-- **Kummer's theorem** (`padicValNat` additive form): for a prime `p` and all `m, n : ℕ`, the
`p`-adic valuation of `(m + n).choose m` equals the number of base-`p` carries
`Nat.radixCarry p m n`. -/
theorem padicValNat_add_choose_eq_radixCarry {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    padicValNat p ((m + n).choose m) = Nat.radixCarry p m n := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp,
    Nat.factorization_choose_add_eq_radixCarry hp m n]

/-- **Kummer's theorem** (`padicValNat` form): for a prime `p` and `k ≤ n`, the `p`-adic valuation
of `n.choose k` equals `Nat.radixCarry p k (n - k)`. -/
theorem padicValNat_choose_eq_radixCarry {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    padicValNat p (n.choose k) = Nat.radixCarry p k (n - k) := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp,
    Nat.factorization_choose_eq_radixCarry hp hkn]

/-- Exact prime-power divisibility of `(m + n).choose m`: for a prime `p` and all `m, n, r : ℕ`,
`p ^ r` divides `(m + n).choose m` if and only if `r ≤ Nat.radixCarry p m n`. -/
theorem pow_dvd_add_choose_iff_le_radixCarry {p : ℕ} (hp : p.Prime) (m n r : ℕ) :
    p ^ r ∣ (m + n).choose m ↔ r ≤ Nat.radixCarry p m n := by
  have hne : (m + n).choose m ≠ 0 := (Nat.choose_pos (Nat.le_add_right m n)).ne'
  rw [hp.pow_dvd_iff_le_factorization hne, Nat.factorization_choose_add_eq_radixCarry hp m n]

/-- For a prime `p` and all `m, n : ℕ`, `p ^ Nat.radixCarry p m n` divides `(m + n).choose m`. -/
theorem pow_radixCarry_dvd_add_choose {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    p ^ Nat.radixCarry p m n ∣ (m + n).choose m :=
  (pow_dvd_add_choose_iff_le_radixCarry hp m n (Nat.radixCarry p m n)).mpr le_rfl

/-- For a prime `p` and all `m, n : ℕ`, `p ^ (Nat.radixCarry p m n + 1)` does not divide
`(m + n).choose m`. -/
theorem not_pow_succ_radixCarry_dvd_add_choose {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    ¬ p ^ (Nat.radixCarry p m n + 1) ∣ (m + n).choose m := by
  rw [pow_dvd_add_choose_iff_le_radixCarry hp m n]
  exact Nat.not_succ_le_self _

/-- For a prime `p` and all `m, n : ℕ`, `p` divides `(m + n).choose m` if and only if adding `m`
and `n` in base `p` produces at least one carry. -/
theorem prime_dvd_add_choose_iff_pos_radixCarry {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    p ∣ (m + n).choose m ↔ 0 < Nat.radixCarry p m n := by
  simpa only [pow_one, Nat.succ_le_iff] using pow_dvd_add_choose_iff_le_radixCarry hp m n 1

/-! ### Lucas's Base-`p` Product Congruence -/

private lemma natCast_eq_of_modEq {R : Type*} [CommRing R] {p a b : ℕ} [CharP R p]
    (h : a ≡ b [MOD p]) : (a : R) = (b : R) := by
  have hmod : ∀ x : ℕ, (x : R) = ((x % p : ℕ) : R) := fun x ↦ by
    have hcast : (x : R) = (p : R) * (x / p : ℕ) + (x % p : ℕ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
    rw [hcast, CharP.cast_eq_zero R p, zero_mul, zero_add]
  rw [hmod a, hmod b, h]

/-- **Lucas's theorem** (fixed-length product form): for a prime `p` and any `N, k, r : ℕ` with
`k < p ^ r` (with no upper bound required on `N`), `N.choose k` is congruent modulo `p` to the
product of `(N / p ^ i % p).choose (k / p ^ i % p)` over `i ∈ Finset.range r`. -/
theorem choose_modEq_prod_range_of_lt_pow {p N k r : ℕ} (hp : p.Prime) (hk : k < p ^ r) :
    N.choose k ≡
      ∏ i ∈ Finset.range r, (N / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
  induction r generalizing N k with
  | zero =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using hk)
    subst hk0
    simp only [Nat.choose_zero_right, Finset.range_zero, Finset.prod_empty, Nat.ModEq.refl]
  | succ r ih =>
    have hk_div : k / p < p ^ r := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      simpa only [pow_succ] using hk
    have hstep : N.choose k ≡ (N % p).choose (k % p) * (N / p).choose (k / p) [MOD p] := by
      have : Fact p.Prime := ⟨hp⟩
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hih := ih (N := N / p) (k := k / p) hk_div
    have hprod : N.choose k ≡
        (N % p).choose (k % p) *
          ∏ i ∈ Finset.range r, (N / p / p ^ i % p).choose (k / p / p ^ i % p) [MOD p] :=
      hstep.trans (Nat.ModEq.mul_left _ hih)
    rw [Finset.prod_range_succ']
    have hrew :
        (∏ i ∈ Finset.range r, (N / p ^ (i + 1) % p).choose (k / p ^ (i + 1) % p)) *
            (N / p ^ 0 % p).choose (k / p ^ 0 % p) =
          (N % p).choose (k % p) *
            ∏ i ∈ Finset.range r, (N / p / p ^ i % p).choose (k / p / p ^ i % p) := by
      rw [mul_comm, pow_zero, Nat.div_one, Nat.div_one]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, pow_succ']
    simpa only [hrew] using hprod

/-- **Lucas's theorem** (logarithmic product form): for a prime `p` and all `N, k : ℕ`,
`N.choose k` is congruent modulo `p` to the product of `(N / p ^ i % p).choose (k / p ^ i % p)`
over `i ∈ Finset.range (Nat.log p k + 1)`. -/
theorem choose_modEq_prod_range {p N k : ℕ} (hp : p.Prime) :
    N.choose k ≡
      ∏ i ∈ Finset.range (Nat.log p k + 1), (N / p ^ i % p).choose (k / p ^ i % p) [MOD p] :=
  choose_modEq_prod_range_of_lt_pow hp (Nat.lt_pow_succ_log_self hp.one_lt k)

/-- **Lucas's theorem in characteristic `p`**: in any commutative ring `R` of characteristic `p`,
for prime `p` and `k < p ^ r`, `(N.choose k : R)` equals the product over `i ∈ Finset.range r`
of `(((N / p ^ i % p).choose (k / p ^ i % p) : ℕ) : R)`. -/
theorem choose_cast_eq_prod_range_of_lt_pow {R : Type*} [CommRing R] {p N k r : ℕ} [CharP R p]
    (hp : p.Prime) (hk : k < p ^ r) :
    (N.choose k : R) =
      ∏ i ∈ Finset.range r, (((N / p ^ i % p).choose (k / p ^ i % p) : ℕ) : R) := by
  rw [natCast_eq_of_modEq (choose_modEq_prod_range_of_lt_pow hp hk), Nat.cast_prod]

/-- **Lucas's theorem in `ZMod p`**: for prime `p` and `k < p ^ r`, `(N.choose k : ZMod p)` equals
the product over `i ∈ Finset.range r` of `(((N / p ^ i % p).choose (k / p ^ i % p) : ℕ) : ZMod p)`.
-/
theorem choose_zmod_eq_prod_range_of_lt_pow {p N k r : ℕ} (hp : p.Prime) (hk : k < p ^ r) :
    (N.choose k : ZMod p) =
      ∏ i ∈ Finset.range r, (((N / p ^ i % p).choose (k / p ^ i % p) : ℕ) : ZMod p) :=
  choose_cast_eq_prod_range_of_lt_pow hp hk

/-! ### Base-`p` Digit Extraction, Prime-Power Divisibility, and Periodicity -/

/-- Base-`p` digit extraction via binomial coefficients: for a prime `p` and all `N, j : ℕ`,
`N.choose (p ^ j)` is congruent modulo `p` to the `j`-th base-`p` digit `N / p ^ j % p`. -/
theorem choose_prime_pow_modEq_digit {p : ℕ} (hp : p.Prime) (N j : ℕ) :
    N.choose (p ^ j) ≡ N / p ^ j % p [MOD p] := by
  have hlt : p ^ j < p ^ (j + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)
  have h := choose_modEq_prod_range_of_lt_pow (N := N) hp hlt
  rw [Finset.prod_range_succ] at h
  have hhead :
      ∏ i ∈ Finset.range j, (N / p ^ i % p).choose (p ^ j / p ^ i % p) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    have hdiv : p ^ j / p ^ i = p ^ (j - i) := by
      rw [Nat.pow_div hij.le hp.pos]
    have hmod : p ^ j / p ^ i % p = 0 := by
      rw [hdiv]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.sub_ne_zero_of_lt hij))
    rw [hmod, Nat.choose_zero_right]
  have htail : (N / p ^ j % p).choose (p ^ j / p ^ j % p) = N / p ^ j % p := by
    rw [Nat.div_self (pow_pos hp.pos j), Nat.mod_eq_of_lt hp.one_lt, Nat.choose_one_right]
  simpa only [hhead, htail, one_mul] using h

/-- Base-`p` digit extraction in characteristic `p`: in any commutative ring `R` of characteristic
`p`, `(N.choose (p ^ j) : R) = ((N / p ^ j % p : ℕ) : R)`. -/
theorem choose_prime_pow_cast_eq_digit {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (N j : ℕ) :
    (N.choose (p ^ j) : R) = ((N / p ^ j % p : ℕ) : R) :=
  natCast_eq_of_modEq (choose_prime_pow_modEq_digit hp N j)

private lemma mod_pow_succ_eq {p a x : ℕ} (hp : 0 < p) :
    x % p ^ (a + 1) = x % p + p * (x / p % p ^ a) := by
  have h1 : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
  have h2 : x / p = p ^ a * (x / p / p ^ a) + x / p % p ^ a :=
    (Nat.div_add_mod (x / p) (p ^ a)).symm
  have hlt : x % p + p * (x / p % p ^ a) < p ^ (a + 1) := by
    have hr1 : x % p < p := Nat.mod_lt x hp
    have hr2 : x / p % p ^ a < p ^ a := Nat.mod_lt _ (pow_pos hp a)
    calc
      x % p + p * (x / p % p ^ a) < p + p * (x / p % p ^ a) := Nat.add_lt_add_right hr1 _
      _ = p * (x / p % p ^ a + 1) := by ring
      _ ≤ p * p ^ a := Nat.mul_le_mul_left p hr2
      _ = p ^ (a + 1) := by rw [pow_succ']
  have heq : x = (x % p + p * (x / p % p ^ a)) + p ^ (a + 1) * (x / p / p ^ a) := by
    calc
      x = p * (p ^ a * (x / p / p ^ a) + x / p % p ^ a) + x % p := by
        conv_lhs => rw [h1, h2]
      _ = (x % p + p * (x / p % p ^ a)) + p * p ^ a * (x / p / p ^ a) := by ring
      _ = (x % p + p * (x / p % p ^ a)) + p ^ (a + 1) * (x / p / p ^ a) := by rw [pow_succ']
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma modEq_pow_iff_forall_digit_eq {p a M N : ℕ} (hp : 0 < p) :
    M ≡ N [MOD p ^ a] ↔ ∀ j < a, M / p ^ j % p = N / p ^ j % p := by
  induction a generalizing M N with
  | zero =>
    simp only [pow_zero, Nat.modEq_one, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
  | succ a ih =>
    constructor
    · intro h j hj
      have hmod : M % p + p * (M / p % p ^ a) = N % p + p * (N / p % p ^ a) := by
        rw [← mod_pow_succ_eq hp, ← mod_pow_succ_eq hp]
        exact h
      have h0 : M % p = N % p := by
        have hm := congrArg (· % p) hmod
        simpa only [Nat.add_mul_mod_self_left, Nat.mod_mod] using hm
      have hdiv : M / p ≡ N / p [MOD p ^ a] := by
        change M / p % p ^ a = N / p % p ^ a
        have hmul : p * (M / p % p ^ a) = p * (N / p % p ^ a) := by omega
        exact Nat.eq_of_mul_eq_mul_left hp hmul
      cases j with
      | zero => simpa only [pow_zero, Nat.div_one] using h0
      | succ j =>
        have hj' : j < a := Nat.lt_of_succ_lt_succ hj
        have hrec := (ih.mp hdiv) j hj'
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hrec
    · intro h
      have h0 : M % p = N % p := by
        simpa only [pow_zero, Nat.div_one] using h 0 (Nat.zero_lt_succ a)
      have hdiv : M / p ≡ N / p [MOD p ^ a] := by
        apply ih.mpr
        intro j hj
        have hrec := h (j + 1) (Nat.succ_lt_succ hj)
        simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hrec
      change M % p ^ (a + 1) = N % p ^ (a + 1)
      rw [mod_pow_succ_eq hp, mod_pow_succ_eq hp, h0, hdiv]

/-- Prime-power congruence test via prime-power binomial coefficients: for a prime `p` and all
`a, M, N : ℕ`, `M ≡ N [MOD p ^ a]` if and only if `M.choose (p ^ j) ≡ N.choose (p ^ j) [MOD p]`
for every `j < a`. -/
theorem modEq_prime_pow_iff_forall_choose_prime_pow_modEq {p a M N : ℕ} (hp : p.Prime) :
    M ≡ N [MOD p ^ a] ↔ ∀ j < a, M.choose (p ^ j) ≡ N.choose (p ^ j) [MOD p] := by
  rw [modEq_pow_iff_forall_digit_eq hp.pos]
  constructor
  · intro h j hj
    have hM := choose_prime_pow_modEq_digit hp M j
    have hN := choose_prime_pow_modEq_digit hp N j
    rw [h j hj] at hM
    exact hM.trans hN.symm
  · intro h j hj
    have hdig : M / p ^ j % p ≡ N / p ^ j % p [MOD p] :=
      (choose_prime_pow_modEq_digit hp M j).symm.trans
        ((h j hj).trans (choose_prime_pow_modEq_digit hp N j))
    simpa only [Nat.ModEq, Nat.mod_mod] using hdig

/-- Prime-power divisibility test via prime-power binomial coefficients: for a prime `p` and all
`a, N : ℕ`, `p ^ a ∣ N` if and only if `p ∣ N.choose (p ^ j)` for every `j < a`. -/
theorem prime_pow_dvd_iff_forall_prime_dvd_choose {p a N : ℕ} (hp : p.Prime) :
    p ^ a ∣ N ↔ ∀ j < a, p ∣ N.choose (p ^ j) := by
  rw [← Nat.modEq_zero_iff_dvd, modEq_prime_pow_iff_forall_choose_prime_pow_modEq hp]
  constructor
  · intro h j hj
    have h0 : (0 : ℕ).choose (p ^ j) = 0 := Nat.choose_eq_zero_of_lt (pow_pos hp.pos j)
    have hj' := h j hj
    rw [h0] at hj'
    exact Nat.modEq_zero_iff_dvd.mp hj'
  · intro h j hj
    have h0 : (0 : ℕ).choose (p ^ j) = 0 := Nat.choose_eq_zero_of_lt (pow_pos hp.pos j)
    rw [h0]
    exact Nat.modEq_zero_iff_dvd.mpr (h j hj)

/-- Modulo-`p` periodicity of binomial coefficients: for a prime `p`, if `r < p ^ k` and
`M ≡ N [MOD p ^ k]`, then `M.choose r ≡ N.choose r [MOD p]`. -/
theorem choose_modEq_of_modEq_prime_pow {p k M N r : ℕ} (hp : p.Prime) (hr : r < p ^ k)
    (hMN : M ≡ N [MOD p ^ k]) :
    M.choose r ≡ N.choose r [MOD p] := by
  have hdig := (modEq_pow_iff_forall_digit_eq hp.pos).mp hMN
  have hM := choose_modEq_prod_range_of_lt_pow (N := M) hp hr
  have hN := choose_modEq_prod_range_of_lt_pow (N := N) hp hr
  have heq :
      ∏ i ∈ Finset.range k, (M / p ^ i % p).choose (r / p ^ i % p) =
        ∏ i ∈ Finset.range k, (N / p ^ i % p).choose (r / p ^ i % p) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hdig i (Finset.mem_range.mp hi)]
  rw [heq] at hM
  exact hM.trans hN.symm

private lemma digit_pow_sub_one {p a i : ℕ} (hp : 0 < p) (hi : i < a) :
    (p ^ a - 1) / p ^ i % p = p - 1 := by
  have hpi : 0 < p ^ i := pow_pos hp i
  have hpai : 1 ≤ p ^ (a - i) := Nat.one_le_pow _ _ hp
  have hdiv_eq : p ^ a - 1 = (p ^ i - 1) + p ^ i * (p ^ (a - i) - 1) := by
    have hmul : p ^ i * p ^ (a - i) = p ^ a := by rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hle : p ^ i ≤ p ^ a := by
      calc
        p ^ i = p ^ i * 1 := (mul_one _).symm
        _ ≤ p ^ i * p ^ (a - i) := Nat.mul_le_mul_left _ hpai
        _ = p ^ a := hmul
    zify [Nat.one_le_pow a p hp, hpi, hpai]
    have hmulz : (p : ℤ) ^ i * (p : ℤ) ^ (a - i) = (p : ℤ) ^ a := by exact_mod_cast hmul
    linarith
  have hq : (p ^ a - 1) / p ^ i = p ^ (a - i) - 1 := by
    rw [hdiv_eq, Nat.add_mul_div_left _ _ hpi, Nat.div_eq_of_lt (Nat.sub_lt hpi Nat.zero_lt_one),
      zero_add]
  rw [hq]
  have hsub_pos : 1 ≤ a - i := Nat.sub_pos_of_lt hi
  have hpc : 1 ≤ p ^ (a - i - 1) := Nat.one_le_pow _ _ hp
  have hmod_eq : p ^ (a - i) - 1 = (p - 1) + p * (p ^ (a - i - 1) - 1) := by
    have hmul : p * p ^ (a - i - 1) = p ^ (a - i) := by
      rw [← pow_succ', Nat.sub_add_cancel hsub_pos]
    zify [hp, hpai, hpc]
    have hmulz : (p : ℤ) * (p : ℤ) ^ (a - i - 1) = (p : ℤ) ^ (a - i) := by exact_mod_cast hmul
    linarith
  rw [hmod_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.sub_lt hp Nat.zero_lt_one)]

private lemma choose_prime_sub_one_cast {R : Type*} [CommRing R] {p d : ℕ} [CharP R p]
    (hp : p.Prime) (hd : d < p) :
    (((p - 1).choose d : ℕ) : R) = (-1 : R) ^ d := by
  induction d with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero]
  | succ d ih =>
    have hd' : d < p := Nat.lt_of_succ_lt hd
    have hpascal : p.choose (d + 1) = (p - 1).choose d + (p - 1).choose (d + 1) := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      conv_lhs => rw [← hp1]
      exact Nat.choose_succ_succ (p - 1) d
    have hdvd : p ∣ p.choose (d + 1) := hp.dvd_choose_self (Nat.succ_ne_zero d) hd
    have hzero : ((p.choose (d + 1) : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdvd
    have hsum : (((p - 1).choose d : ℕ) : R) + (((p - 1).choose (d + 1) : ℕ) : R) = 0 := by
      simpa only [hpascal, Nat.cast_add] using hzero
    have hih := ih hd'
    rw [hih] at hsum
    have hgoal : (((p - 1).choose (d + 1) : ℕ) : R) = -(-1 : R) ^ d :=
      eq_neg_of_add_eq_zero_right hsum
    rw [hgoal, pow_succ, mul_neg_one]

private lemma mod_pow_eq_sum_digits_range {p a r : ℕ} (hp : 0 < p) :
    r % p ^ a = ∑ i ∈ Finset.range a, (r / p ^ i % p) * p ^ i := by
  induction a generalizing r with
  | zero =>
    simp only [pow_zero, Nat.mod_one, Finset.range_zero, Finset.sum_empty]
  | succ a ih =>
    rw [mod_pow_succ_eq hp, ih (r := r / p), Finset.sum_range_succ', Finset.mul_sum]
    rw [add_comm, pow_zero, Nat.div_one, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, pow_succ']
    ring

/-- Evaluation of `((p ^ a - 1).choose r : R)` in characteristic `p`: for a prime `p`, any
commutative ring `R` of characteristic `p`, and `r < p ^ a`,
`((p ^ a - 1).choose r : R) = (-1 : R) ^ r`. -/
theorem choose_prime_pow_sub_one_cast {R : Type*} [CommRing R] {p a r : ℕ} [CharP R p]
    (hp : p.Prime) (hr : r < p ^ a) :
    ((p ^ a - 1).choose r : R) = (-1 : R) ^ r := by
  rw [choose_cast_eq_prod_range_of_lt_pow hp hr]
  have hprod :
      ∏ i ∈ Finset.range a, ((((p ^ a - 1) / p ^ i % p).choose (r / p ^ i % p) : ℕ) : R) =
        ∏ i ∈ Finset.range a, (-1 : R) ^ (r / p ^ i % p) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [digit_pow_sub_one hp.pos (Finset.mem_range.mp hi)]
    exact choose_prime_sub_one_cast hp (Nat.mod_lt _ hp.pos)
  rw [hprod]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hneg : (-1 : R) = 1 := by
      have h2 : (1 : R) + 1 = 0 := by
        rw [one_add_one_eq_two]
        simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero R 2)
      exact (eq_neg_of_add_eq_zero_left h2).symm
    simp only [hneg, one_pow, Finset.prod_const_one]
  · have hrew :
        ∏ i ∈ Finset.range a, (-1 : R) ^ (r / p ^ i % p) =
          ∏ i ∈ Finset.range a, (-1 : R) ^ ((r / p ^ i % p) * p ^ i) := by
      apply Finset.prod_congr rfl
      intro i _
      have hi_odd : Odd (p ^ i) := hodd.pow
      rw [mul_comm, pow_mul, hi_odd.neg_one_pow]
    rw [hrew, Finset.prod_pow_eq_pow_sum, ← mod_pow_eq_sum_digits_range hp.pos, Nat.mod_eq_of_lt hr]

/-! ### Concrete Non-Degenerate Examples -/

example : padicValNat 2 ((3 + 5).choose 3) = 3 ∧ Nat.radixCarry 2 3 5 = 3 := by
  have h := padicValNat_add_choose_eq_radixCarry Nat.prime_two 3 5
  have hle : 3 ≤ Nat.radixCarry 2 3 5 :=
    (pow_dvd_add_choose_iff_le_radixCarry Nat.prime_two 3 5 3).mp (by decide)
  have hlt : ¬ 4 ≤ Nat.radixCarry 2 3 5 := fun h4 ↦
    absurd ((pow_dvd_add_choose_iff_le_radixCarry Nat.prime_two 3 5 4).mpr h4) (by decide)
  have hc : Nat.radixCarry 2 3 5 = 3 := by omega
  exact ⟨h.trans hc, hc⟩

example : padicValNat 3 ((5 + 7).choose 5) = 2 ∧ Nat.radixCarry 3 5 7 = 2 := by
  have h := padicValNat_add_choose_eq_radixCarry Nat.prime_three 5 7
  have hle : 2 ≤ Nat.radixCarry 3 5 7 :=
    (pow_dvd_add_choose_iff_le_radixCarry Nat.prime_three 5 7 2).mp (by decide)
  have hlt : ¬ 3 ≤ Nat.radixCarry 3 5 7 := fun h3 ↦
    absurd ((pow_dvd_add_choose_iff_le_radixCarry Nat.prime_three 5 7 3).mpr h3) (by decide)
  have hc : Nat.radixCarry 3 5 7 = 2 := by omega
  exact ⟨h.trans hc, hc⟩

example :
    (14 : ℕ).choose 5 ≡
      ∏ i ∈ Finset.range 3, (14 / 3 ^ i % 3).choose (5 / 3 ^ i % 3) [MOD 3] :=
  choose_modEq_prod_range_of_lt_pow Nat.prime_three (by decide : 5 < 3 ^ 3)

example : ((3 ^ 2 - 1).choose 5 : ZMod 3) = (-1 : ZMod 3) ^ 5 :=
  choose_prime_pow_sub_one_cast Nat.prime_three (by decide : 5 < 3 ^ 2)

end PaperLib.NumberTheory

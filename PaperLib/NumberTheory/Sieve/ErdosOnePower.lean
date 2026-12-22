module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Moebius

/-!
# The One-Power Erdős Conjecture and Squarefree Divisor Machinery

This module formalizes the canonical open conjectures of Erdős (1950; Erdős–Graham 1980;
Erdős 1997; Bloom Problem #11) asserting that every odd integer $n > 1$ (and in particular every
prime $p$) can be written as $n = 2^a + m$ with $a \ge 0$ and $m$ a squarefree positive integer,
together with reusable squarefree Möbius divisor-sum and tuple-LCM fiber-counting machinery.

## Main declarations

- `Nat.IsOnePowerSquarefree`, `Nat.isOnePowerSquarefree_def`, `Nat.isOnePowerSquarefree_iff`,
  `Nat.isOnePowerSquarefree_iff_sub`, `Nat.isOnePowerSquarefree_iff_int`,
  `Nat.isOnePowerSquarefree_of_squarefree_sub`, `Nat.isOnePowerSquarefree_of_pos_of_squarefree`:
  one-power plus squarefree representation $n = 2^a + m$ ($a \ge 0$, $m > 0$ squarefree) and its
  subtraction and integer characterizations.
- `Nat.ErdosOnePowerOddConjecture`, `Nat.erdosOnePowerOddConjecture_def`,
  `Nat.erdosOnePowerOddConjecture_iff`, `Nat.ErdosOnePowerPrimeConjecture`,
  `Nat.erdosOnePowerPrimeConjecture_def`, `Nat.erdosOnePowerPrimeConjecture_iff`,
  `Nat.ErdosOnePowerOddConjecture.primeConjecture`: canonical open conjectures for odd integers
  $n > 1$ and primes $p$, and the implication from the odd-integer conjecture to the prime
  conjecture.
- Concrete witnesses and boundary sharpness: `Nat.isOnePowerSquarefree_two`,
  `Nat.isOnePowerSquarefree_three`, `Nat.isOnePowerSquarefree_seven`,
  `Nat.not_isOnePowerSquarefree_zero`, `Nat.not_isOnePowerSquarefree_one`.
- Reusable squarefree Möbius indicator and tuple-LCM fiber counting:
  `Nat.sum_moebius_divisors_eq_ite`, `Nat.sum_moebius_sq_dvd_eq_ite`,
  `Nat.squarefree_lcm_univ_of_squarefree`, `Nat.dvd_sq_iff_lcm_sq_dvd_of_squarefree`,
  `Nat.card_tuple_lcm_eq_of_squarefree`.

## References

* Shen Harman, Dana Paquin, *The One-Power Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$*,
  arXiv:2610.07214 (2026) (source licensed under CC BY 4.0).
-/

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Nat

/-! ### 1. One-Power Squarefree Representations and Canonical Open Conjectures -/

/-- A natural number `n` admits a *one-power squarefree representation* if `n = 2 ^ a + m` for
some exponent `a : ℕ` and some positive squarefree integer `m : ℕ`. -/
@[expose] public def IsOnePowerSquarefree (n : ℕ) : Prop :=
  ∃ a m : ℕ, 0 < m ∧ Squarefree m ∧ n = 2 ^ a + m

/-- Definitional equality for `Nat.IsOnePowerSquarefree`. -/
public theorem isOnePowerSquarefree_def (n : ℕ) :
    IsOnePowerSquarefree n =
      (∃ a m : ℕ, 0 < m ∧ Squarefree m ∧ n = 2 ^ a + m) :=
  rfl

/-- Unfolding equivalence for `Nat.IsOnePowerSquarefree`. -/
public theorem isOnePowerSquarefree_iff {n : ℕ} :
    IsOnePowerSquarefree n ↔ ∃ a m : ℕ, 0 < m ∧ Squarefree m ∧ n = 2 ^ a + m :=
  Iff.rfl

/-- Subtraction characterization of `Nat.IsOnePowerSquarefree`: `n = 2 ^ a + m` with `m > 0`
squarefree if and only if there exists `a : ℕ` with `2 ^ a < n` and `Squarefree (n - 2 ^ a)`. -/
public theorem isOnePowerSquarefree_iff_sub {n : ℕ} :
    IsOnePowerSquarefree n ↔ ∃ a : ℕ, 2 ^ a < n ∧ Squarefree (n - 2 ^ a) := by
  constructor
  · rintro ⟨a, m, hm_pos, hm_sq, rfl⟩
    refine ⟨a, by omega, ?_⟩
    simpa [Nat.add_sub_cancel_left] using hm_sq
  · rintro ⟨a, ha_lt, hsq⟩
    exact ⟨a, n - 2 ^ a, Nat.sub_pos_of_lt ha_lt, hsq, (Nat.add_sub_of_le ha_lt.le).symm⟩

/-- Integer characterization of `Nat.IsOnePowerSquarefree`: `n` is a sum of a power of two and a
positive squarefree integer in `ℕ` if and only if the same holds in `ℤ`. -/
public theorem isOnePowerSquarefree_iff_int {n : ℕ} :
    IsOnePowerSquarefree n ↔
      ∃ a : ℕ, ∃ m : ℤ, 0 < m ∧ Squarefree m ∧ (n : ℤ) = 2 ^ a + m := by
  rw [isOnePowerSquarefree_iff_sub]
  constructor
  · rintro ⟨a, ha_lt, hsq⟩
    refine ⟨a, ((n - 2 ^ a : ℕ) : ℤ), by omega, (Int.squarefree_natCast).mpr hsq, ?_⟩
    have hle : 2 ^ a ≤ n := ha_lt.le
    exact_mod_cast (Nat.add_sub_of_le hle).symm
  · rintro ⟨a, m, hm_pos, hm_sq, h_eq⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
    have hk_sq : Squarefree k := (Int.squarefree_natCast).mp hm_sq
    have h_nat : n = 2 ^ a + k := by exact_mod_cast h_eq
    refine ⟨a, by omega, ?_⟩
    simpa [h_nat, Nat.add_sub_cancel_left] using hk_sq

/-- Constructs `Nat.IsOnePowerSquarefree n` from `2 ^ a < n` and `Squarefree (n - 2 ^ a)`. -/
public theorem isOnePowerSquarefree_of_squarefree_sub {n a : ℕ} (ha : 2 ^ a < n)
    (hsq : Squarefree (n - 2 ^ a)) : IsOnePowerSquarefree n :=
  isOnePowerSquarefree_iff_sub.mpr ⟨a, ha, hsq⟩

/-- Constructs `Nat.IsOnePowerSquarefree (2 ^ a + m)` from `0 < m` and `Squarefree m`. -/
public theorem isOnePowerSquarefree_of_pos_of_squarefree {a m : ℕ} (hm : 0 < m)
    (hsq : Squarefree m) : IsOnePowerSquarefree (2 ^ a + m) :=
  ⟨a, m, hm, hsq, rfl⟩

/-- The *one-power Erdős conjecture for odd integers* (Erdős 1950; Erdős–Graham 1980; Erdős 1997;
Bloom Problem #11): every odd integer `n > 1` can be written as `n = 2 ^ a + m` with `a : ℕ` and
`m` a positive squarefree integer. -/
@[expose] public def ErdosOnePowerOddConjecture : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → IsOnePowerSquarefree n

/-- Definitional equality for `Nat.ErdosOnePowerOddConjecture`. -/
public theorem erdosOnePowerOddConjecture_def :
    ErdosOnePowerOddConjecture =
      (∀ n : ℕ, 1 < n → Odd n → IsOnePowerSquarefree n) :=
  rfl

/-- Unfolding equivalence for `Nat.ErdosOnePowerOddConjecture`. -/
public theorem erdosOnePowerOddConjecture_iff :
    ErdosOnePowerOddConjecture ↔
      ∀ n : ℕ, 1 < n → Odd n → IsOnePowerSquarefree n :=
  Iff.rfl

/-- The *one-power Erdős conjecture for primes*: every prime `p` can be written as `p = 2 ^ a + m`
with `a : ℕ` and `m` a positive squarefree integer. -/
@[expose] public def ErdosOnePowerPrimeConjecture : Prop :=
  ∀ p : ℕ, p.Prime → IsOnePowerSquarefree p

/-- Definitional equality for `Nat.ErdosOnePowerPrimeConjecture`. -/
public theorem erdosOnePowerPrimeConjecture_def :
    ErdosOnePowerPrimeConjecture = (∀ p : ℕ, p.Prime → IsOnePowerSquarefree p) :=
  rfl

/-- Unfolding equivalence for `Nat.ErdosOnePowerPrimeConjecture`. -/
public theorem erdosOnePowerPrimeConjecture_iff :
    ErdosOnePowerPrimeConjecture ↔ ∀ p : ℕ, p.Prime → IsOnePowerSquarefree p :=
  Iff.rfl

/-- Concrete witness: `2 = 2 ^ 0 + 1` is a one-power squarefree representation. -/
public theorem isOnePowerSquarefree_two : IsOnePowerSquarefree 2 :=
  ⟨0, 1, Nat.one_pos, squarefree_one, by norm_num⟩

/-- Concrete witness: `3 = 2 ^ 0 + 2` is a one-power squarefree representation. -/
public theorem isOnePowerSquarefree_three : IsOnePowerSquarefree 3 :=
  ⟨0, 2, by norm_num, Nat.prime_two.squarefree, by norm_num⟩

/-- Concrete witness: `7 = 2 ^ 0 + 6` is a one-power squarefree representation. -/
public theorem isOnePowerSquarefree_seven : IsOnePowerSquarefree 7 :=
  ⟨0, 6, by norm_num,
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩,
    by norm_num⟩

/-- Boundary sharpness: `0` admits no one-power squarefree representation. -/
public theorem not_isOnePowerSquarefree_zero : ¬ IsOnePowerSquarefree 0 := by
  rintro ⟨a, m, hm_pos, _, h_eq⟩
  have h2 : 0 < 2 ^ a := Nat.pow_pos two_pos
  omega

/-- Boundary sharpness: `1` admits no one-power squarefree representation, showing `1 < n` in
`Nat.ErdosOnePowerOddConjecture` is sharp. -/
public theorem not_isOnePowerSquarefree_one : ¬ IsOnePowerSquarefree 1 := by
  rintro ⟨a, m, hm_pos, _, h_eq⟩
  have h2 : 0 < 2 ^ a := Nat.pow_pos two_pos
  omega

/-- The odd-integer one-power Erdős conjecture implies the prime one-power Erdős conjecture. -/
public theorem ErdosOnePowerOddConjecture.primeConjecture
    (hodd : ErdosOnePowerOddConjecture) : ErdosOnePowerPrimeConjecture := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact isOnePowerSquarefree_two
  · exact hodd p hp.one_lt hp_odd

/-! ### 2. Reusable Squarefree Möbius Indicator and Tuple-LCM Fiber Counting -/

/-- Divisor sum of the Möbius function: for `n > 0`, `∑ d ∈ n.divisors, μ d` equals `1` if
`n = 1` and `0` otherwise. -/
public theorem sum_moebius_divisors_eq_ite {n : ℕ} (_hn : 0 < n) :
    (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
  have hconv := DFunLike.congr_fun
    (ArithmeticFunction.moebius_mul_coe_zeta : (μ * ζ : ArithmeticFunction ℤ) = 1) n
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hconv
  simpa only [smul_eq_mul, mul_one] using hconv

/-- Square-divisor Möbius indicator identity: for `m > 0` and any finite set `s` containing all
`d` with `d ^ 2 ∣ m`, `∑ d ∈ s with d ^ 2 ∣ m, μ d` equals `1` if `Squarefree m` and `0`
otherwise. -/
public theorem sum_moebius_sq_dvd_eq_ite {m : ℕ} (hm : 0 < m) {s : Finset ℕ}
    (hs : ∀ d : ℕ, d ^ 2 ∣ m → d ∈ s) :
    (∑ d ∈ s with d ^ 2 ∣ m, (μ d : ℤ)) = if Squarefree m then 1 else 0 := by
  have hfilter : s.filter (fun d ↦ d ^ 2 ∣ m) = m.divisors.filter (fun d ↦ d ^ 2 ∣ m) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hd, hm.ne'⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hs d hd, hd⟩
  rw [hfilter]
  have h := ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius (R := ℤ) m
  simp only [Int.cast_id] at h
  rw [h]
  split_ifs with hsq
  · exact ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

/-- The least common multiple of a finite family of squarefree natural numbers is squarefree. -/
public theorem squarefree_lcm_univ_of_squarefree {t : ℕ} {d : Fin t → ℕ}
    (hd : ∀ i : Fin t, Squarefree (d i)) : Squarefree (Finset.univ.lcm d) := by
  let R : ℕ := ∏ p ∈ (∏ i : Fin t, d i).primeFactors, p
  have hR_sq : Squarefree R := Nat.squarefree_prod_primeFactors _
  have hprod_ne : (∏ i : Fin t, d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne_zero
  refine hR_sq.squarefree_of_dvd (Finset.lcm_dvd fun i _ ↦ ?_)
  have hi_dvd : d i ∣ ∏ j : Fin t, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  calc d i = ∏ p ∈ (d i).primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hd i)).symm
    _ ∣ ∏ p ∈ (∏ j : Fin t, d j).primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hi_dvd hprod_ne)

/-- For a finite family of squarefree natural numbers `d : Fin t → ℕ`, every `d i ^ 2` divides `m`
if and only if `(Finset.univ.lcm d) ^ 2` divides `m`. -/
public theorem dvd_sq_iff_lcm_sq_dvd_of_squarefree {t m : ℕ} {d : Fin t → ℕ}
    (hd : ∀ i : Fin t, Squarefree (d i)) :
    (∀ i : Fin t, d i ^ 2 ∣ m) ↔ (Finset.univ.lcm d) ^ 2 ∣ m := by
  constructor
  · intro h
    rcases eq_or_ne m 0 with rfl | hm0
    · exact dvd_zero _
    set L : ℕ := Finset.univ.lcm d
    have hL_sq : Squarefree L := squarefree_lcm_univ_of_squarefree hd
    have hL_eq : L ^ 2 = ∏ p ∈ L.primeFactors, p ^ 2 := by
      calc L ^ 2 = (∏ p ∈ L.primeFactors, p) ^ 2 := by
            rw [Nat.prod_primeFactors_of_squarefree hL_sq]
        _ = ∏ p ∈ L.primeFactors, p ^ 2 := (Finset.prod_pow L.primeFactors 2 id).symm
    rw [hL_eq]
    have hL_dvd_prod : L ∣ ∏ i : Fin t, d i :=
      Finset.lcm_dvd fun i _ ↦ Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    refine Finset.prod_dvd_of_isRelPrime ?_ fun p hp ↦ ?_
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow 2 2)
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_prod : p ∣ ∏ i : Fin t, d i :=
        (Nat.dvd_of_mem_primeFactors hp).trans hL_dvd_prod
      obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff d).mp hp_dvd_prod
      exact (pow_dvd_pow_of_dvd hi 2).trans (h i)
  · intro hL i
    exact (pow_dvd_pow_of_dvd (Finset.dvd_lcm (Finset.mem_univ i)) 2).trans hL

private def lcmTupleToAssign {t L : ℕ} (d : Fin t → ℕ) (p : L.primeFactors) :
    Finset (Fin t) :=
  Finset.univ.filter fun i ↦ p.val ∣ d i

private def assignToLcmTuple {t L : ℕ} (f : L.primeFactors → Finset (Fin t)) (i : Fin t) :
    ℕ :=
  ∏ p ∈ L.primeFactors.attach with i ∈ f p, p.val

private lemma lcm_eq_of_dvd_iff {t L : ℕ} (hL_sq : Squarefree L)
    {d : Fin t → ℕ} (hd_dvd : ∀ i, d i ∣ L) :
    Finset.univ.lcm d = L ↔ ∀ p ∈ L.primeFactors, ∃ i : Fin t, p ∣ d i := by
  have hL_lcm_dvd : Finset.univ.lcm d ∣ L := Finset.lcm_dvd fun i _ ↦ hd_dvd i
  constructor
  · intro h_eq p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_lcm : p ∣ Finset.univ.lcm d := h_eq ▸ Nat.dvd_of_mem_primeFactors hp
    have hlcm_dvd_prod : Finset.univ.lcm d ∣ ∏ i : Fin t, d i :=
      Finset.lcm_dvd fun i _ ↦ Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff d).mp
      (hp_dvd_lcm.trans hlcm_dvd_prod)
    exact ⟨i, hi⟩
  · intro hex
    have hL_dvd_lcm : L ∣ Finset.univ.lcm d := by
      calc L = ∏ p ∈ L.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hL_sq).symm
        _ ∣ Finset.univ.lcm d := by
          refine Finset.prod_dvd_of_isRelPrime ?_ fun p hp ↦ ?_
          · intro p hp q hq hpq
            exact Nat.coprime_iff_isRelPrime.mp
              ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
                (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
          · obtain ⟨i, hi⟩ := hex p hp
            exact hi.trans (Finset.dvd_lcm (Finset.mem_univ i))
    exact Nat.dvd_antisymm hL_lcm_dvd hL_dvd_lcm

private lemma dvd_assignToLcmTuple_iff {t L : ℕ} (f : L.primeFactors → Finset (Fin t))
    (i : Fin t) (p : L.primeFactors) :
    p.val ∣ assignToLcmTuple f i ↔ i ∈ f p := by
  classical
  have hp_prime : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  rw [assignToLcmTuple, hp_prime.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hq_prime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
    have h_eq : q = p := Subtype.ext ((hq_prime.dvd_iff_eq hp_prime.ne_one).mp hpq)
    exact h_eq ▸ (Finset.mem_filter.mp hq).2
  · intro hi
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hi⟩, dvd_rfl⟩

private lemma assignToLcmTuple_dvd {t L : ℕ} (hL_sq : Squarefree L)
    (f : L.primeFactors → Finset (Fin t)) (i : Fin t) :
    assignToLcmTuple f i ∣ L := by
  classical
  calc assignToLcmTuple f i
      = ∏ p ∈ L.primeFactors.attach with i ∈ f p, p.val := rfl
    _ ∣ ∏ p ∈ L.primeFactors.attach, p.val :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = ∏ p ∈ L.primeFactors, p := Finset.prod_attach L.primeFactors (fun p ↦ p)
    _ = L := Nat.prod_primeFactors_of_squarefree hL_sq

private lemma assignToLcmTuple_lcmToAssign {t L : ℕ} (hL_ne : L ≠ 0) {d : Fin t → ℕ}
    (hd_sq : ∀ i, Squarefree (d i)) (hd_dvd : ∀ i, d i ∣ L) :
    assignToLcmTuple (L := L) (lcmTupleToAssign (L := L) d) = d := by
  classical
  ext i
  have h1 : assignToLcmTuple (L := L) (lcmTupleToAssign (L := L) d) i ∣ d i := by
    refine Finset.prod_dvd_of_isRelPrime ?_ fun p hp ↦ ?_
    · intro p _ q _ hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
          (Nat.prime_of_mem_primeFactors q.property)).mpr (Subtype.coe_ne_coe.mpr hpq))
    · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).2)).2
  have h2 : d i ∣ assignToLcmTuple (L := L) (lcmTupleToAssign (L := L) d) i := by
    calc d i = ∏ p ∈ (d i).primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hd_sq i)).symm
      _ ∣ assignToLcmTuple (L := L) (lcmTupleToAssign (L := L) d) i := by
        refine Finset.prod_dvd_of_isRelPrime ?_ fun p hp ↦ ?_
        · intro p hp q hq hpq
          exact Nat.coprime_iff_isRelPrime.mp
            ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
              (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
        · have hpL : p ∈ L.primeFactors := Nat.primeFactors_mono (hd_dvd i) hL_ne hp
          exact (dvd_assignToLcmTuple_iff (lcmTupleToAssign (L := L) d) i ⟨p, hpL⟩).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.dvd_of_mem_primeFactors hp⟩)
  exact Nat.dvd_antisymm h1 h2

/-- Fiber cardinality for squarefree tuples with prescribed least common multiple: for any `t : ℕ`
and any squarefree positive integer `L`, the number of `t`-tuples $(d_1, \dots, d_t)$ of
squarefree positive integers with $\mathrm{lcm}(d_1, \dots, d_t) = L$ equals
`(2 ^ t - 1) ^ L.primeFactors.card`. -/
public theorem card_tuple_lcm_eq_of_squarefree (t : ℕ) {L : ℕ} (hL_pos : 0 < L)
    (hL_sq : Squarefree L) :
    ((Fintype.piFinset fun _ : Fin t ↦ L.divisors).filter
      (fun d ↦ Finset.univ.lcm d = L)).card = (2 ^ t - 1) ^ L.primeFactors.card := by
  classical
  let S := (Fintype.piFinset fun _ : Fin t ↦ L.divisors).filter
    (fun d ↦ Finset.univ.lcm d = L)
  let T := L.primeFactors → {A : Finset (Fin t) // A.Nonempty}
  have h_equiv : {d : Fin t → ℕ // d ∈ S} ≃ T :=
    { toFun := fun ⟨d, hd⟩ p ↦
        ⟨lcmTupleToAssign (L := L) d p, by
          have hd_mem := Finset.mem_filter.mp hd
          have hd_dvd : ∀ i, d i ∣ L := fun i ↦
            (Nat.mem_divisors.mp ((Fintype.mem_piFinset.mp hd_mem.1) i)).1
          obtain ⟨i, hi⟩ := (lcm_eq_of_dvd_iff hL_sq hd_dvd).mp hd_mem.2 p.val p.property
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
      invFun := fun f ↦
        ⟨assignToLcmTuple (L := L) (fun p ↦ (f p).val), by
          have hd_dvd : ∀ i, assignToLcmTuple (L := L) (fun p ↦ (f p).val) i ∣ L :=
            fun i ↦ assignToLcmTuple_dvd hL_sq (fun p ↦ (f p).val) i
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
            Nat.mem_divisors.mpr ⟨hd_dvd i, hL_pos.ne'⟩,
            (lcm_eq_of_dvd_iff hL_sq hd_dvd).mpr fun p hp ↦ ?_⟩
          obtain ⟨i, hi⟩ := (f ⟨p, hp⟩).property
          exact ⟨i, (dvd_assignToLcmTuple_iff (fun q ↦ (f q).val) i ⟨p, hp⟩).mpr hi⟩⟩
      left_inv := fun ⟨d, hd⟩ ↦ by
        have hd_mem := Finset.mem_filter.mp hd
        have hd_dvd : ∀ i, d i ∣ L := fun i ↦
          (Nat.mem_divisors.mp ((Fintype.mem_piFinset.mp hd_mem.1) i)).1
        exact Subtype.ext (assignToLcmTuple_lcmToAssign hL_pos.ne'
          (fun i ↦ hL_sq.squarefree_of_dvd (hd_dvd i)) hd_dvd)
      right_inv := fun f ↦ by
        ext p i
        simpa [lcmTupleToAssign] using dvd_assignToLcmTuple_iff (fun q ↦ (f q).val) i p }
  rw [← Fintype.card_coe S, Fintype.card_congr h_equiv, Fintype.card_fun, Fintype.card_coe]
  congr 1
  have h_sub : ({A : Finset (Fin t) // A.Nonempty} : Type) ≃
      {A : Finset (Fin t) // A ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅} :=
    { toFun := fun ⟨A, hA⟩ ↦
        ⟨A, Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr hA, Finset.mem_univ A⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        ⟨A, Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hA).1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr h_sub, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

end Nat

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Factorization.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Power-Free Integers, Exact Prime-Power Divisibility, and Power-Free Parts

For an exponent `q : ℕ`, an integer `a : ℤ` is *`q`-free* (`PaperLib.Int.IsPowerFree q a`) if no
prime `p` satisfies `(p : ℤ) ^ q ∣ a`. Given `p ν : ℕ`, *exact prime-power divisibility*
`PaperLib.Int.ExactPrimePowDvd p ν a` expresses `(p : ℤ) ^ ν ∣ a ∧ ¬ ((p : ℤ) ^ (ν + 1) ∣ a)`.
Reducing each prime exponent of a nonzero integer `b` modulo `q` while retaining its sign defines
the unsigned `q`-free part `PaperLib.Nat.powerFreePart q n` and signed `q`-free part
`PaperLib.Int.powerFreePart q b`.

This module develops (under standard Lean axioms) the arithmetic and local modular API for
`q`-free integers, exact prime-power divisibility, and `q`-free parts:
1. Basic properties of `PaperLib.Int.IsPowerFree`, equivalence with `Squarefree` at `q = 2`, and
   the prime valuation characterization `a.natAbs.factorization p < q`.
2. Prime valuation characterizations and uniqueness of `PaperLib.Int.ExactPrimePowDvd`.
3. Multiplicative decomposition `b = PaperLib.Int.powerFreePart q b * (r : ℤ) ^ q` with coprime
   cofactor control, `q`-freeness and idempotence of `PaperLib.Int.powerFreePart`, and prime
   valuations of `(PaperLib.Int.powerFreePart q b).natAbs`.
4. Characterization of non-`q`-th powers for odd exponents via
   `1 < PaperLib.Int.powerFreePart q |b|` and
   `PaperLib.Int.powerFreePart q b ∉ ({-1, 0, 1} : Set ℤ)`, together with the even-exponent
   sharpness witness `(q, b) = (2, -1)` and explicit cube-free benchmark reductions.
5. Local modular `q`-th power adjustments modulo coprime primes `p`, coprime-exponent invariance of
   `x ^ q ≡ a` vs `x ^ q ≡ PaperLib.Int.powerFreePart q (a ^ c)` modulo `p` and modulo `q ^ q`,
   and the prime-power valuation obstruction modulo `p ^ (ν + 1)` and `p ^ q`.

## Main definitions

* `PaperLib.Nat.powerFreePart`, `PaperLib.Nat.powerFreePart_def`: unsigned `q`-free part of a
  natural number.
* `PaperLib.Int.IsPowerFree`, `PaperLib.Int.isPowerFree_def`: `q`-free integers.
* `PaperLib.Int.ExactPrimePowDvd`, `PaperLib.Int.exactPrimePowDvd_def`: exact prime-power
  divisibility `p ^ ν ∥ a`.
* `PaperLib.Int.powerFreePart`, `PaperLib.Int.powerFreePart_def`: signed `q`-free part of an
  integer.

## Main results

* `PaperLib.Int.not_isPowerFree_zero`, `PaperLib.Int.IsPowerFree.ne_zero`,
  `PaperLib.Int.IsPowerFree.one_le`, `PaperLib.Int.isPowerFree_one_iff`,
  `PaperLib.Int.isPowerFree_one`, `PaperLib.Int.isPowerFree_neg_iff`,
  `PaperLib.Int.isPowerFree_neg_one`, `PaperLib.Int.isPowerFree_abs_iff`,
  `PaperLib.Int.isPowerFree_natAbs_iff`, `PaperLib.Int.isPowerFree_two_iff_squarefree`,
  `PaperLib.Int.isPowerFree_iff_factorization_lt`: `q`-free integers and valuation
  characterizations.
* `PaperLib.Int.ExactPrimePowDvd.dvd`, `PaperLib.Int.ExactPrimePowDvd.not_pow_succ_dvd`,
  `PaperLib.Int.ExactPrimePowDvd.ne_zero`, `PaperLib.Int.exactPrimePowDvd_neg_iff`,
  `PaperLib.Int.exactPrimePowDvd_abs_iff`, `PaperLib.Int.exactPrimePowDvd_natAbs_iff`,
  `PaperLib.Int.exactPrimePowDvd_iff_factorization_eq`,
  `PaperLib.Int.exactPrimePowDvd_factorization`, `PaperLib.Int.ExactPrimePowDvd.unique`: exact
  prime-power divisibility `p ^ ν ∥ a`.
* `PaperLib.Nat.powerFreePart_zero`, `PaperLib.Nat.powerFreePart_one`,
  `PaperLib.Nat.powerFreePart_ne_zero`, `PaperLib.Nat.powerFreePart_pos`,
  `PaperLib.Nat.factorization_powerFreePart`, `PaperLib.Int.powerFreePart_zero`,
  `PaperLib.Int.powerFreePart_one`, `PaperLib.Int.powerFreePart_neg`,
  `PaperLib.Int.powerFreePart_neg_one`, `PaperLib.Int.powerFreePart_natCast`,
  `PaperLib.Int.natAbs_powerFreePart`, `PaperLib.Int.powerFreePart_abs`,
  `PaperLib.Int.powerFreePart_eq_zero_iff`, `PaperLib.Int.exists_eq_powerFreePart_mul_pow`,
  `PaperLib.Int.powerFreePart_dvd`, `PaperLib.Int.factorization_natAbs_powerFreePart`,
  `PaperLib.Int.dvd_powerFreePart_iff`, `PaperLib.Int.isPowerFree_powerFreePart`,
  `PaperLib.Int.powerFreePart_eq_self_of_isPowerFree`: unsigned and signed `q`-free parts and
  multiplicative decomposition.
* `PaperLib.Int.one_lt_powerFreePart_abs_iff_not_exists_pow`,
  `PaperLib.Int.powerFreePart_not_mem_iff_not_exists_pow`,
  `PaperLib.Int.powerFreePart_two_abs_neg_one_and_not_exists_sq`,
  `PaperLib.Int.powerFreePart_three_benchmarks`: odd-exponent non-`q`-th-power criteria,
  even-exponent sharpness witness, and cube-free reduction benchmarks.
* `PaperLib.Int.exists_pow_sub_dvd_iff_abs`, `PaperLib.Int.exists_pow_sub_dvd_iff_powerFreePart`,
  `PaperLib.Int.exists_pow_sub_dvd_iff_powerFreePart_abs`,
  `PaperLib.Int.exists_sq_sub_dvd_abs_and_not_exists_sq_sub_dvd_three`,
  `PaperLib.Int.exists_pow_sub_dvd_iff_powerFreePart_pow`,
  `PaperLib.Int.exists_pow_sub_prime_pow_dvd_iff_powerFreePart_pow`,
  `PaperLib.Int.not_exists_pow_sub_dvd_of_exactPrimePowDvd`,
  `PaperLib.Int.not_exists_pow_sub_pow_dvd_of_exactPrimePowDvd`,
  `PaperLib.Int.not_exists_pow_sub_pow_dvd_of_isPowerFree_of_dvd`,
  `PaperLib.Int.exists_pow_sub_prime_pow_dvd_iff_powerFreePart_pow_of_isPowerFree`: local
  modular `q`-th power equivalences, coprime-exponent invariance, and prime-power valuation
  obstructions.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008 (`DOI:10.1093/oso/9780199219858.001.0001`).
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Springer,
  1990 (`DOI:10.1007/978-1-4757-2103-4`).
* C. Hooley, *On the power free values of polynomials*, Mathematika **14** (1967), 21--26
  (`DOI:10.1112/s002557930000797x`).
* S. W. Golomb, *Powerful numbers*, Amer. Math. Monthly **77** (1970), 848--855
  (`DOI:10.1080/00029890.1970.11992598`).
* Bhawesh Mishra, *Polynomials with factors of the form $(x^q-a)$ with roots modulo every
  integer*, arXiv:2408.05872 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Nat

/-- The unsigned `q`-free part of `n : ℕ`: `0` when `n = 0`, and otherwise the product over all
prime factors `p` of `n` of `p ^ (n.factorization p % q)`. -/
def powerFreePart (q n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p % q)

/-- Definitional unfolding of `PaperLib.Nat.powerFreePart`. -/
theorem powerFreePart_def (q n : ℕ) :
    PaperLib.Nat.powerFreePart q n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p % q) := by
  rfl

/-- The unsigned `q`-free part of `0` is `0`. -/
@[simp, grind =]
theorem powerFreePart_zero (q : ℕ) : PaperLib.Nat.powerFreePart q 0 = 0 := by
  simp [powerFreePart_def]

/-- The unsigned `q`-free part of `1` is `1`. -/
@[simp, grind =]
theorem powerFreePart_one (q : ℕ) : PaperLib.Nat.powerFreePart q 1 = 1 := by
  simp [powerFreePart_def]

/-- For every nonzero natural number `n`, `PaperLib.Nat.powerFreePart q n` is nonzero. -/
theorem powerFreePart_ne_zero {q n : ℕ} (hn : n ≠ 0) : PaperLib.Nat.powerFreePart q n ≠ 0 := by
  rw [powerFreePart_def, ite_eq_right (fun h ↦ absurd h hn), Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- For every nonzero natural number `n`, `PaperLib.Nat.powerFreePart q n` is strictly positive. -/
theorem powerFreePart_pos {q n : ℕ} (hn : n ≠ 0) : 0 < PaperLib.Nat.powerFreePart q n :=
  Nat.pos_of_ne_zero (powerFreePart_ne_zero hn)

/-- Prime factorization valuations of `PaperLib.Nat.powerFreePart q n` reduce those of `n` modulo
`q`. -/
@[simp, grind =]
theorem factorization_powerFreePart {q n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (PaperLib.Nat.powerFreePart q n).factorization p = n.factorization p % q := by
  rw [powerFreePart_def, ite_eq_right (fun h ↦ absurd h hn)]
  have hprod : ∀ r ∈ n.primeFactors, r ^ (n.factorization r % q) ≠ 0 := fun r hr ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero
  have hfac_prod : ∀ s : Finset ℕ, (∀ r ∈ s, r ^ (n.factorization r % q) ≠ 0) →
      (∏ r ∈ s, r ^ (n.factorization r % q)).factorization p =
        ∑ r ∈ s, (r ^ (n.factorization r % q)).factorization p := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Nat.factorization_mul (hs a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)),
        add_apply, ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))]
  rw [hfac_prod _ hprod]
  by_cases hp : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]
    · intro r hr hrp
      rw [(Nat.prime_of_mem_primeFactors hr).factorization_pow, Finsupp.single_eq_of_ne hrp.symm]
    · intro hp'
      exact absurd hp hp'
  · rw [Finset.sum_eq_zero]
    · have hzero : n.factorization p = 0 := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
      rw [hzero, Nat.zero_mod]
    · intro r hr
      have hrp : r ≠ p := fun h ↦ hp (h ▸ hr)
      rw [(Nat.prime_of_mem_primeFactors hr).factorization_pow, Finsupp.single_eq_of_ne hrp.symm]

end Nat

namespace Int

/-- An integer `a : ℤ` is *`q`-free* if no prime `p` satisfies `(p : ℤ) ^ q ∣ a`. -/
def IsPowerFree (q : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ q ∣ a)

/-- Exact prime-power divisibility `p ^ ν ∥ a` in `ℤ`: `(p : ℤ) ^ ν ∣ a` and
`¬ ((p : ℤ) ^ (ν + 1) ∣ a)`. -/
def ExactPrimePowDvd (p ν : ℕ) (a : ℤ) : Prop :=
  (p : ℤ) ^ ν ∣ a ∧ ¬ ((p : ℤ) ^ (ν + 1) ∣ a)

/-- The signed `q`-free part of an integer `b : ℤ`, equal to
`b.sign * PaperLib.Nat.powerFreePart q b.natAbs` (so `0` maps to `0` and `±1` map to `±1`). -/
def powerFreePart (q : ℕ) (b : ℤ) : ℤ :=
  b.sign * (PaperLib.Nat.powerFreePart q b.natAbs : ℤ)

/-- Definitional unfolding of `PaperLib.Int.IsPowerFree`. -/
theorem isPowerFree_def (q : ℕ) (a : ℤ) :
    PaperLib.Int.IsPowerFree q a ↔ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ q ∣ a) :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.Int.ExactPrimePowDvd`. -/
theorem exactPrimePowDvd_def (p ν : ℕ) (a : ℤ) :
    PaperLib.Int.ExactPrimePowDvd p ν a ↔ (p : ℤ) ^ ν ∣ a ∧ ¬ ((p : ℤ) ^ (ν + 1) ∣ a) :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.Int.powerFreePart`. -/
theorem powerFreePart_def (q : ℕ) (b : ℤ) :
    PaperLib.Int.powerFreePart q b = b.sign * (PaperLib.Nat.powerFreePart q b.natAbs : ℤ) := by
  rfl

/-! ### Basic properties of `PaperLib.Int.IsPowerFree` -/

/-- The integer `0` is never `q`-free. -/
@[simp]
theorem not_isPowerFree_zero (q : ℕ) : ¬ Int.IsPowerFree q 0 := fun h ↦
  h 2 Nat.prime_two (dvd_zero _)

/-- Every `q`-free integer is nonzero. -/
theorem IsPowerFree.ne_zero {q : ℕ} {a : ℤ} (ha : Int.IsPowerFree q a) : a ≠ 0 := by
  rintro rfl
  exact not_isPowerFree_zero q ha

/-- Every `q`-free integer forces `1 ≤ q`. -/
theorem IsPowerFree.one_le {q : ℕ} {a : ℤ} (ha : Int.IsPowerFree q a) : 1 ≤ q := by
  by_contra hq
  have hq0 : q = 0 := by omega
  subst hq0
  exact ha 2 Nat.prime_two (by simp)

/-- The integer `1` is `q`-free if and only if `1 ≤ q`. -/
@[simp, grind =]
theorem isPowerFree_one_iff {q : ℕ} : Int.IsPowerFree q 1 ↔ 1 ≤ q := by
  constructor
  · exact IsPowerFree.one_le
  · intro hq p hp hdvd
    have hdvd' : p ^ q ∣ 1 := by exact_mod_cast hdvd
    have hgt : 1 < p ^ q := one_lt_pow₀ hp.one_lt (by omega)
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd') (by omega)

/-- For `1 ≤ q`, the integer `1` is `q`-free. -/
theorem isPowerFree_one {q : ℕ} (hq : 1 ≤ q) : Int.IsPowerFree q 1 :=
  isPowerFree_one_iff.mpr hq

/-- Negation preserves `q`-freeness. -/
@[simp, grind =]
theorem isPowerFree_neg_iff {q : ℕ} {a : ℤ} :
    Int.IsPowerFree q (-a) ↔ Int.IsPowerFree q a := by
  simp_rw [isPowerFree_def, dvd_neg]

/-- For `1 ≤ q`, the integer `-1` is `q`-free. -/
theorem isPowerFree_neg_one {q : ℕ} (hq : 1 ≤ q) : Int.IsPowerFree q (-1) :=
  isPowerFree_neg_iff.mpr (isPowerFree_one hq)

/-- Taking absolute value preserves `q`-freeness. -/
@[simp, grind =]
theorem isPowerFree_abs_iff {q : ℕ} {a : ℤ} :
    Int.IsPowerFree q |a| ↔ Int.IsPowerFree q a := by
  simp_rw [isPowerFree_def, ← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_abs]

/-- Passing to `(a.natAbs : ℤ)` preserves `q`-freeness. -/
theorem isPowerFree_natAbs_iff {q : ℕ} {a : ℤ} :
    Int.IsPowerFree q (a.natAbs : ℤ) ↔ Int.IsPowerFree q a := by
  rw [Int.natCast_natAbs, isPowerFree_abs_iff]

/-- An integer is `2`-free if and only if it is `Squarefree`. -/
theorem isPowerFree_two_iff_squarefree {a : ℤ} :
    Int.IsPowerFree 2 a ↔ Squarefree a := by
  rw [← isPowerFree_natAbs_iff, ← Int.squarefree_natAbs, isPowerFree_def]
  constructor
  · intro h x hx
    have hna : a.natAbs ≠ 0 := fun h0 ↦ h 2 Nat.prime_two (by simp [h0])
    have hx0 : x ≠ 0 := fun h0 ↦ hna (by simpa [h0] using hx)
    rw [Nat.isUnit_iff]
    by_contra hx1
    have hp : x.minFac.Prime := Nat.minFac_prime hx1
    apply h x.minFac hp
    have hsq : x.minFac ^ 2 ∣ x * x := by
      rw [sq]
      exact mul_dvd_mul (Nat.minFac_dvd x) (Nat.minFac_dvd x)
    exact_mod_cast dvd_trans hsq hx
  · intro hs p hp hdvd
    have hdvd' : p * p ∣ a.natAbs := by
      rw [← sq]
      exact_mod_cast hdvd
    exact hp.not_isUnit (hs p hdvd')

/-- Prime-factorization characterization of `q`-free integers: `a` is `q`-free if and only if
`a ≠ 0` and every prime `p` has multiplicity strictly less than `q` in `a.natAbs`. -/
theorem isPowerFree_iff_factorization_lt {q : ℕ} {a : ℤ} :
    Int.IsPowerFree q a ↔ a ≠ 0 ∧ ∀ p : ℕ, p.Prime → a.natAbs.factorization p < q := by
  constructor
  · intro ha
    refine ⟨ha.ne_zero, fun p hp ↦ ?_⟩
    have hndvd : ¬ p ^ q ∣ a.natAbs := by
      intro hdvd
      apply ha p hp
      rw [← Nat.cast_pow, Int.natCast_dvd]
      exact hdvd
    rw [hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha.ne_zero)] at hndvd
    omega
  · rintro ⟨ha, hlt⟩ p hp hdvd
    have hdvd' : p ^ q ∣ a.natAbs := by
      rw [← Nat.cast_pow, Int.natCast_dvd] at hdvd
      exact hdvd
    rw [hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)] at hdvd'
    exact absurd (hlt p hp) (by omega)

/-! ### Exact prime-power divisibility `PaperLib.Int.ExactPrimePowDvd` -/

/-- Exact prime-power divisibility `p ^ ν ∥ a` implies `(p : ℤ) ^ ν ∣ a`. -/
theorem ExactPrimePowDvd.dvd {p ν : ℕ} {a : ℤ} (h : Int.ExactPrimePowDvd p ν a) :
    (p : ℤ) ^ ν ∣ a :=
  h.1

/-- Exact prime-power divisibility `p ^ ν ∥ a` implies `¬ ((p : ℤ) ^ (ν + 1) ∣ a)`. -/
theorem ExactPrimePowDvd.not_pow_succ_dvd {p ν : ℕ} {a : ℤ} (h : Int.ExactPrimePowDvd p ν a) :
    ¬ ((p : ℤ) ^ (ν + 1) ∣ a) :=
  h.2

/-- Any integer admitting an exact power divisor must be nonzero. -/
theorem ExactPrimePowDvd.ne_zero {p ν : ℕ} {a : ℤ} (h : Int.ExactPrimePowDvd p ν a) :
    a ≠ 0 := by
  rintro rfl
  exact h.2 (dvd_zero _)

/-- Negation preserves exact prime-power divisibility. -/
@[simp, grind =]
theorem exactPrimePowDvd_neg_iff {p ν : ℕ} {a : ℤ} :
    Int.ExactPrimePowDvd p ν (-a) ↔ Int.ExactPrimePowDvd p ν a := by
  simp_rw [exactPrimePowDvd_def, dvd_neg]

/-- Absolute value preserves exact prime-power divisibility. -/
@[simp, grind =]
theorem exactPrimePowDvd_abs_iff {p ν : ℕ} {a : ℤ} :
    Int.ExactPrimePowDvd p ν |a| ↔ Int.ExactPrimePowDvd p ν a := by
  simp_rw [exactPrimePowDvd_def, ← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_abs]

/-- Passing to `(a.natAbs : ℤ)` preserves exact prime-power divisibility. -/
theorem exactPrimePowDvd_natAbs_iff {p ν : ℕ} {a : ℤ} :
    Int.ExactPrimePowDvd p ν (a.natAbs : ℤ) ↔ Int.ExactPrimePowDvd p ν a := by
  rw [Int.natCast_natAbs, exactPrimePowDvd_abs_iff]

/-- For a prime `p` and a nonzero integer `a`, `p ^ ν ∥ a` holds if and only if
`a.natAbs.factorization p = ν`. -/
theorem exactPrimePowDvd_iff_factorization_eq {p ν : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    Int.ExactPrimePowDvd p ν a ↔ a.natAbs.factorization p = ν := by
  have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  rw [← exactPrimePowDvd_natAbs_iff, exactPrimePowDvd_def]
  have h1 : ((p : ℤ) ^ ν ∣ (a.natAbs : ℤ)) ↔ ν ≤ a.natAbs.factorization p := by
    rw [← Nat.cast_pow, Int.ofNat_dvd, hp.pow_dvd_iff_le_factorization hna]
  have h2 : ((p : ℤ) ^ (ν + 1) ∣ (a.natAbs : ℤ)) ↔ ν + 1 ≤ a.natAbs.factorization p := by
    rw [← Nat.cast_pow, Int.ofNat_dvd, hp.pow_dvd_iff_le_factorization hna]
  rw [h1, h2]
  omega

/-- For every prime `p` and nonzero integer `a`, `p ^ (a.natAbs.factorization p) ∥ a`. -/
theorem exactPrimePowDvd_factorization {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    Int.ExactPrimePowDvd p (a.natAbs.factorization p) a :=
  (exactPrimePowDvd_iff_factorization_eq hp ha).mpr rfl

/-- Uniqueness of the exact prime-power valuation `ν` satisfying `p ^ ν ∥ a`. -/
theorem ExactPrimePowDvd.unique {p ν₁ ν₂ : ℕ} (hp : p.Prime) {a : ℤ}
    (h₁ : Int.ExactPrimePowDvd p ν₁ a) (h₂ : Int.ExactPrimePowDvd p ν₂ a) :
    ν₁ = ν₂ := by
  have ha : a ≠ 0 := h₁.ne_zero
  rw [← (exactPrimePowDvd_iff_factorization_eq hp ha).mp h₁,
    (exactPrimePowDvd_iff_factorization_eq hp ha).mp h₂]

/-! ### Properties of `PaperLib.Int.powerFreePart` and multiplicative decomposition -/

/-- The signed `q`-free part of `0` is `0`. -/
@[simp, grind =]
theorem powerFreePart_zero (q : ℕ) : Int.powerFreePart q 0 = 0 := by
  simp [powerFreePart_def]

/-- The signed `q`-free part of `1` is `1`. -/
@[simp, grind =]
theorem powerFreePart_one (q : ℕ) : Int.powerFreePart q 1 = 1 := by
  simp [powerFreePart_def]

/-- `PaperLib.Int.powerFreePart` commutes with negation. -/
@[simp, grind =]
theorem powerFreePart_neg (q : ℕ) (b : ℤ) :
    Int.powerFreePart q (-b) = -Int.powerFreePart q b := by
  simp [powerFreePart_def, Int.sign_neg, neg_mul]

/-- The signed `q`-free part of `-1` is `-1`. -/
theorem powerFreePart_neg_one (q : ℕ) : Int.powerFreePart q (-1) = -1 := by
  rw [powerFreePart_neg, powerFreePart_one]

/-- On natural-number casts, `PaperLib.Int.powerFreePart` agrees with
`PaperLib.Nat.powerFreePart`. -/
@[simp, grind =]
theorem powerFreePart_natCast (q n : ℕ) :
    Int.powerFreePart q (n : ℤ) = (Nat.powerFreePart q n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp [powerFreePart_def, Int.sign_eq_one_of_pos hpos]

/-- Taking `natAbs` of `PaperLib.Int.powerFreePart q b` recovers
`PaperLib.Nat.powerFreePart q b.natAbs`. -/
@[simp, grind =]
theorem natAbs_powerFreePart (q : ℕ) (b : ℤ) :
    (Int.powerFreePart q b).natAbs = Nat.powerFreePart q b.natAbs := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hsign_na : b.sign.natAbs = 1 := by
      rcases Int.sign_trichotomy b with h | h | h
      · rw [h]; rfl
      · exact absurd (Int.sign_eq_zero_iff_zero.mp h) hb
      · rw [h]; rfl
    rw [powerFreePart_def, Int.natAbs_mul, hsign_na, one_mul, Int.natAbs_natCast]

/-- `PaperLib.Int.powerFreePart` commutes with absolute value. -/
@[simp, grind =]
theorem powerFreePart_abs (q : ℕ) (b : ℤ) :
    Int.powerFreePart q |b| = |Int.powerFreePart q b| := by
  rw [← Int.natCast_natAbs b, powerFreePart_natCast, ← natAbs_powerFreePart, Int.natCast_natAbs]

/-- `PaperLib.Int.powerFreePart q b` vanishes if and only if `b = 0`. -/
@[simp, grind =]
theorem powerFreePart_eq_zero_iff {q : ℕ} {b : ℤ} :
    Int.powerFreePart q b = 0 ↔ b = 0 := by
  rw [← Int.natAbs_eq_zero, natAbs_powerFreePart]
  constructor
  · intro h
    by_contra hb
    exact Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr hb) h
  · rintro rfl
    simp

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rcases ih h with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- Canonical multiplicative decomposition `b = PaperLib.Int.powerFreePart q b * (r : ℤ) ^ q`
with a natural cofactor `r` divisible only by primes that already divide `b`. -/
theorem exists_eq_powerFreePart_mul_pow (q : ℕ) (b : ℤ) :
    ∃ r : ℕ, b = Int.powerFreePart q b * (r : ℤ) ^ q ∧
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ b → ¬ (p : ℤ) ∣ (r : ℤ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨1, by simp, fun p hp _ hdvd ↦ ?_⟩
    have hdvd' : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    exact hp.not_dvd_one hdvd'
  · have hna : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
    let r : ℕ := ∏ p ∈ b.natAbs.primeFactors, p ^ (b.natAbs.factorization p / q)
    refine ⟨r, ?_, ?_⟩
    · have hmul : Nat.powerFreePart q b.natAbs * r ^ q = b.natAbs := by
        rw [Nat.powerFreePart_def, ite_eq_right (fun h ↦ absurd h hna), ← Finset.prod_pow,
          ← Finset.prod_mul_distrib]
        calc
          ∏ p ∈ b.natAbs.primeFactors,
              (p ^ (b.natAbs.factorization p % q) * (p ^ (b.natAbs.factorization p / q)) ^ q)
            = ∏ p ∈ b.natAbs.primeFactors,
                p ^ (b.natAbs.factorization p % q + q * (b.natAbs.factorization p / q)) := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              rw [← pow_mul, mul_comm _ q, ← pow_add]
          _ = ∏ p ∈ b.natAbs.primeFactors, p ^ b.natAbs.factorization p := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              rw [Nat.mod_add_div]
          _ = b.natAbs := Nat.prod_factorization_pow_eq_self hna
      calc
        b = b.sign * (b.natAbs : ℤ) := (Int.sign_mul_natAbs b).symm
        _ = b.sign * ((Nat.powerFreePart q b.natAbs * r ^ q : ℕ) : ℤ) := by rw [hmul]
        _ = Int.powerFreePart q b * (r : ℤ) ^ q := by
            rw [powerFreePart_def, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    · intro p hp hpb hdvd
      have hdvd' : p ∣ r := Int.ofNat_dvd.mp hdvd
      rcases prime_dvd_finset_prod hp _ _ hdvd' with ⟨p₀, hp₀, hp_pow⟩
      have hp_p₀ : p ∣ p₀ := hp.dvd_of_dvd_pow hp_pow
      have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
      have hpeq : p = p₀ := (hp₀_prime.eq_one_or_self_of_dvd p hp_p₀).resolve_left hp.ne_one
      subst hpeq
      apply hpb
      rw [Int.natCast_dvd]
      exact Nat.dvd_of_mem_primeFactors hp₀

/-- `PaperLib.Int.powerFreePart q b` always divides `b`. -/
theorem powerFreePart_dvd (q : ℕ) (b : ℤ) : Int.powerFreePart q b ∣ b := by
  rcases exists_eq_powerFreePart_mul_pow q b with ⟨r, hr, _⟩
  exact ⟨(r : ℤ) ^ q, hr⟩

/-- Prime factorization valuations of `(PaperLib.Int.powerFreePart q b).natAbs` equal those of
`b.natAbs` modulo `q`. -/
theorem factorization_natAbs_powerFreePart {q : ℕ} {b : ℤ} (hb : b ≠ 0) (p : ℕ) :
    (Int.powerFreePart q b).natAbs.factorization p = b.natAbs.factorization p % q := by
  rw [natAbs_powerFreePart, Nat.factorization_powerFreePart (Int.natAbs_ne_zero.mpr hb)]

/-- A prime `p` divides `PaperLib.Int.powerFreePart q b` (for `b ≠ 0`) if and only if `q` does
not divide the valuation `b.natAbs.factorization p`. -/
theorem dvd_powerFreePart_iff {q p : ℕ} (hp : p.Prime) {b : ℤ} (hb : b ≠ 0) :
    (p : ℤ) ∣ Int.powerFreePart q b ↔ ¬ q ∣ b.natAbs.factorization p := by
  have hna : (Int.powerFreePart q b).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (powerFreePart_eq_zero_iff.not.mpr hb)
  have hdvd : ((p : ℤ) ∣ Int.powerFreePart q b) ↔ p ^ 1 ∣ (Int.powerFreePart q b).natAbs := by
    rw [pow_one, Int.natCast_dvd]
  rw [hdvd, hp.pow_dvd_iff_le_factorization hna, factorization_natAbs_powerFreePart hb,
    Nat.dvd_iff_mod_eq_zero]
  omega

/-- For `1 ≤ q` and `b ≠ 0`, `PaperLib.Int.powerFreePart q b` is `q`-free. -/
theorem isPowerFree_powerFreePart {q : ℕ} (hq : 1 ≤ q) {b : ℤ} (hb : b ≠ 0) :
    Int.IsPowerFree q (Int.powerFreePart q b) := by
  rw [isPowerFree_iff_factorization_lt]
  refine ⟨powerFreePart_eq_zero_iff.not.mpr hb, fun p _ ↦ ?_⟩
  rw [factorization_natAbs_powerFreePart hb]
  exact Nat.mod_lt _ (by omega)

/-- The `q`-free part operator fixes every `q`-free integer. -/
theorem powerFreePart_eq_self_of_isPowerFree {q : ℕ} {a : ℤ} (ha : Int.IsPowerFree q a) :
    Int.powerFreePart q a = a := by
  obtain ⟨hane, hlt⟩ := isPowerFree_iff_factorization_lt.mp ha
  have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hane
  have hnat : Nat.powerFreePart q a.natAbs = a.natAbs := by
    rw [Nat.powerFreePart_def, ite_eq_right (fun h ↦ absurd h hna)]
    calc
      ∏ p ∈ a.natAbs.primeFactors, p ^ (a.natAbs.factorization p % q)
        = ∏ p ∈ a.natAbs.primeFactors, p ^ a.natAbs.factorization p := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [Nat.mod_eq_of_lt (hlt p (Nat.prime_of_mem_primeFactors hp))]
      _ = a.natAbs := Nat.prod_factorization_pow_eq_self hna
  rw [powerFreePart_def, hnat, Int.sign_mul_natAbs]

/-! ### Characterization of non-`q`-th powers for odd exponents -/

/-- For an odd exponent `q`, an integer `b` is not a perfect `q`-th power in `ℤ` if and only if
`1 < PaperLib.Int.powerFreePart q |b|`. -/
theorem one_lt_powerFreePart_abs_iff_not_exists_pow {q : ℕ} (hq : Odd q) {b : ℤ} :
    1 < Int.powerFreePart q |b| ↔ ¬ ∃ y : ℤ, y ^ q = b := by
  have hq0 : q ≠ 0 := hq.pos.ne'
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [abs_zero, powerFreePart_zero, not_exists]
    constructor
    · intro h
      omega
    · intro h
      exact absurd (zero_pow hq0) (h 0)
  · have hna : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
    have hpos : 1 ≤ Nat.powerFreePart q b.natAbs := Nat.powerFreePart_pos hna
    have habs : Int.powerFreePart q |b| = (Nat.powerFreePart q b.natAbs : ℤ) := by
      rw [← Int.natCast_natAbs, powerFreePart_natCast]
    rw [habs]
    constructor
    · rintro hlt ⟨y, rfl⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact hb (zero_pow hq0)
      have hyna : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
      have hfac : (Nat.powerFreePart q (y ^ q).natAbs).factorization = (1 : ℕ).factorization := by
        ext p
        rw [Nat.factorization_powerFreePart hna, Int.natAbs_pow, Nat.factorization_pow,
          smul_apply, smul_eq_mul, Nat.mul_mod_right, Nat.factorization_one,
          zero_apply]
      have heq1 : Nat.powerFreePart q (y ^ q).natAbs = 1 :=
        Nat.eq_of_factorization_eq (Nat.powerFreePart_ne_zero hna) one_ne_zero (fun p ↦ by
          simpa using DFunLike.congr_fun hfac p)
      exact absurd heq1 (by omega)
    · intro hnot
      by_contra hle
      have heq1 : Nat.powerFreePart q b.natAbs = 1 := by omega
      rcases exists_eq_powerFreePart_mul_pow q b with ⟨r, hr, _⟩
      apply hnot
      refine ⟨b.sign * (r : ℤ), ?_⟩
      have hsign : b.sign ^ q = b.sign := by
        rcases Int.sign_trichotomy b with h | h | h
        · rw [h, one_pow]
        · exfalso
          exact hb (Int.sign_eq_zero_iff_zero.mp h)
        · rw [h, hq.neg_one_pow]
      conv_rhs => rw [hr, powerFreePart_def, heq1, Nat.cast_one, mul_one]
      rw [mul_pow, hsign]

/-- For an odd exponent `q`, an integer `b` is not a perfect `q`-th power in `ℤ` if and only if
`PaperLib.Int.powerFreePart q b ∉ ({-1, 0, 1} : Set ℤ)`. -/
theorem powerFreePart_not_mem_iff_not_exists_pow {q : ℕ} (hq : Odd q) {b : ℤ} :
    Int.powerFreePart q b ∉ ({-1, 0, 1} : Set ℤ) ↔ ¬ ∃ y : ℤ, y ^ q = b := by
  rw [← one_lt_powerFreePart_abs_iff_not_exists_pow hq, powerFreePart_abs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases abs_cases (Int.powerFreePart q b) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega

/-- Sharpness of the oddness hypothesis in
`PaperLib.Int.one_lt_powerFreePart_abs_iff_not_exists_pow`: at `q = 2` and `b = -1`,
`PaperLib.Int.powerFreePart 2 |-1| = 1`, yet `-1` is not a square in `ℤ`. -/
theorem powerFreePart_two_abs_neg_one_and_not_exists_sq :
    Int.powerFreePart 2 |-1| = 1 ∧ ¬ ∃ y : ℤ, y ^ 2 = -1 := by
  refine ⟨by simp, ?_⟩
  rintro ⟨y, hy⟩
  have hnn : 0 ≤ y ^ 2 := sq_nonneg y
  omega

/-- Explicit cube-free part benchmark reductions at `q = 3`:
`24 = 2^3 * 3 ↦ 3`, `|-104| = 2^3 * 13 ↦ 13`, and `54 = 3^3 * 2 ↦ 2`. -/
theorem powerFreePart_three_benchmarks :
    Int.powerFreePart 3 24 = 3 ∧
      Int.powerFreePart 3 |-104| = 13 ∧
      Int.powerFreePart 3 54 = 2 := by
  have h24 : Int.IsPowerFree 3 3 := by
    rw [isPowerFree_iff_factorization_lt]
    refine ⟨by omega, fun p hp ↦ ?_⟩
    have hna : (3 : ℤ).natAbs = 3 := rfl
    rw [hna]
    rcases eq_or_ne p 3 with rfl | hp3
    · simp [Nat.Prime.factorization_self Nat.prime_three]
    · simp [Nat.factorization_eq_zero_of_not_dvd
        (fun h ↦ hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))]
  have h104 : Int.IsPowerFree 3 13 := by
    have hp13 : Nat.Prime 13 := by decide
    rw [isPowerFree_iff_factorization_lt]
    refine ⟨by omega, fun p hp ↦ ?_⟩
    have hna : (13 : ℤ).natAbs = 13 := rfl
    rw [hna]
    rcases eq_or_ne p 13 with rfl | hp'
    · simp [Nat.Prime.factorization_self hp13]
    · simp [Nat.factorization_eq_zero_of_not_dvd
        (fun h ↦ hp' ((hp13.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))]
  have h54 : Int.IsPowerFree 3 2 := by
    rw [isPowerFree_iff_factorization_lt]
    refine ⟨by omega, fun p hp ↦ ?_⟩
    have hna : (2 : ℤ).natAbs = 2 := rfl
    rw [hna]
    rcases eq_or_ne p 2 with rfl | hp2
    · simp [Nat.Prime.factorization_self Nat.prime_two]
    · simp [Nat.factorization_eq_zero_of_not_dvd
        (fun h ↦ hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))]
  have eq_of_mul_cube : ∀ {a r : ℤ}, Int.IsPowerFree 3 a → 0 < a → 0 < r →
      Int.powerFreePart 3 (a * r ^ 3) = a := by
    intro a r ha ha0 hr0
    have hpos : 0 < a * r ^ 3 := mul_pos ha0 (pow_pos hr0 3)
    have hne : a * r ^ 3 ≠ 0 := hpos.ne'
    have hfac :
        (Int.powerFreePart 3 (a * r ^ 3)).natAbs.factorization = a.natAbs.factorization := by
      ext p
      rw [factorization_natAbs_powerFreePart hne, Int.natAbs_mul, Int.natAbs_pow,
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha.ne_zero)
          (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hr0.ne')),
        Nat.factorization_pow, add_apply, smul_apply, smul_eq_mul,
        Nat.add_mul_mod_self_left]
      by_cases hp : p.Prime
      · exact Nat.mod_eq_of_lt ((isPowerFree_iff_factorization_lt.mp ha).2 p hp)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hnat : Nat.powerFreePart 3 (a * r ^ 3).natAbs = a.natAbs := by
      rw [← natAbs_powerFreePart]
      exact Nat.eq_of_factorization_eq
        (Int.natAbs_ne_zero.mpr (powerFreePart_eq_zero_iff.not.mpr hne))
        (Int.natAbs_ne_zero.mpr ha.ne_zero)
        (fun p ↦ DFunLike.congr_fun hfac p)
    rw [powerFreePart_def, hnat, Int.sign_eq_one_of_pos hpos, one_mul,
      Int.natCast_natAbs, abs_of_pos ha0]
  refine ⟨?_, ?_, ?_⟩
  · simpa using eq_of_mul_cube (r := 2) h24 (by omega) (by omega)
  · have h104_abs : (|-104| : ℤ) = 13 * 2 ^ 3 := by norm_num
    rw [h104_abs]
    exact eq_of_mul_cube h104 (by omega) (by omega)
  · simpa using eq_of_mul_cube (r := 3) h54 (by omega) (by omega)

/-! ### Modular `q`-th power adjustment, coprime-exponent invariance, and valuation obstruction -/

private lemma isCoprime_of_prime_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    IsCoprime a (p : ℤ) := by
  have hndvd : ¬ p ∣ a.natAbs := by
    intro h
    apply hpa
    rw [Int.natCast_dvd]
    exact h
  have hcop : IsCoprime (a.natAbs : ℤ) (p : ℤ) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.isCoprime
  rcases Int.natAbs_eq a with h | h
  · rwa [h]
  · rw [h]
    exact hcop.neg_left

private lemma exists_pow_sub_dvd_mul_pow_iff {q : ℕ} {m c u : ℤ} (hu : IsCoprime u m) :
    (∃ x : ℤ, m ∣ x ^ q - c * u ^ q) ↔ (∃ z : ℤ, m ∣ z ^ q - c) := by
  constructor
  · rintro ⟨x, hx⟩
    rcases hu with ⟨s, t, hst⟩
    refine ⟨x * s, ?_⟩
    have hus : m ∣ u * s - 1 := ⟨-t, by
      calc
        u * s - 1 = s * u + t * m - 1 + m * (-t) := by ring
        _ = 1 - 1 + m * (-t) := by rw [hst]
        _ = m * (-t) := by ring⟩
    have hus_pow : m ∣ (u * s) ^ q - 1 := by
      simpa using dvd_trans hus (sub_dvd_pow_sub_pow (u * s) 1 q)
    have hid : (x * s) ^ q - c = (x ^ q - c * u ^ q) * s ^ q + c * ((u * s) ^ q - 1) := by
      rw [mul_pow, mul_pow]
      ring
    rw [hid]
    exact dvd_add (hx.mul_right (s ^ q)) (hus_pow.mul_left c)
  · rintro ⟨z, hz⟩
    refine ⟨z * u, ?_⟩
    have hid : (z * u) ^ q - c * u ^ q = (z ^ q - c) * u ^ q := by
      rw [mul_pow]
      ring
    rw [hid]
    exact hz.mul_right (u ^ q)

private lemma exists_mul_eq_one_add_mul_of_coprime {c q : ℕ} (hq : 2 ≤ q) (hc : Nat.Coprime c q) :
    ∃ u v : ℕ, c * u = 1 + q * v := by
  have hcop : IsCoprime (c : ℤ) (q : ℤ) := hc.isCoprime
  rcases hcop with ⟨α, β, hαβ⟩
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  let u : ℕ := (α % (q : ℤ)).toNat
  have hu_cast : (u : ℤ) = α % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg α hq_pos.ne')
  have hdiv : α = (q : ℤ) * (α / (q : ℤ)) + (u : ℤ) := by
    rw [hu_cast]
    exact (Int.mul_ediv_add_emod α (q : ℤ)).symm
  let k : ℤ := -((c : ℤ) * (α / (q : ℤ)) + β)
  have hk_eq : (c : ℤ) * (u : ℤ) - 1 = (q : ℤ) * k := by
    calc
      (c : ℤ) * (u : ℤ) - 1
        = ((q : ℤ) * (α / (q : ℤ)) + (u : ℤ)) * (c : ℤ) + β * (q : ℤ) - 1 + (q : ℤ) * k := by
            dsimp [k]; ring
      _ = α * (c : ℤ) + β * (q : ℤ) - 1 + (q : ℤ) * k := by rw [← hdiv]
      _ = 1 - 1 + (q : ℤ) * k := by rw [hαβ]
      _ = (q : ℤ) * k := by ring
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have h0 : c = 0 := by omega
    subst h0
    simp only [Nat.coprime_zero_left] at hc
    omega
  have hu_pos : 1 ≤ u := by
    by_contra hu0
    have h0 : u = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero, zero_sub] at hk_eq
    have hqdvd : (q : ℤ) ∣ -1 := ⟨k, hk_eq⟩
    have hdvd1 : q ∣ 1 := Int.ofNat_dvd.mp (dvd_neg.mp hqdvd)
    have hqle : q ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
    omega
  have hk_nonneg : 0 ≤ k := by
    have hcu : 0 ≤ (c : ℤ) * (u : ℤ) - 1 := by
      have h1 : 1 ≤ c * u := Nat.mul_le_mul hc_pos hu_pos
      have h1' : (1 : ℤ) ≤ (c : ℤ) * (u : ℤ) := by exact_mod_cast h1
      linarith
    rw [hk_eq] at hcu
    exact nonneg_of_mul_nonneg_right hcu hq_pos
  refine ⟨u, k.toNat, ?_⟩
  have hv_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hlin : ((c * u : ℕ) : ℤ) = ((1 + q * k.toNat : ℕ) : ℤ) := by
    push_cast
    rw [hv_cast]
    linarith [hk_eq]
  exact Int.ofNat.inj hlin

private lemma exists_pow_sub_dvd_pow_iff {c q : ℕ} (hq : 2 ≤ q) (hc : Nat.Coprime c q)
    {m a : ℤ} (ham : IsCoprime a m) :
    (∃ x : ℤ, m ∣ x ^ q - a) ↔ (∃ y : ℤ, m ∣ y ^ q - a ^ c) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ^ c, ?_⟩
    rw [← pow_mul, mul_comm c q, pow_mul]
    exact dvd_trans hx (sub_dvd_pow_sub_pow (x ^ q) a c)
  · rintro ⟨y, hy⟩
    rcases exists_mul_eq_one_add_mul_of_coprime hq hc with ⟨u, v, huv⟩
    rcases ham with ⟨w, t, hwt⟩
    refine ⟨y ^ u * w ^ v, ?_⟩
    have haw : m ∣ a * w - 1 := ⟨-t, by
      calc
        a * w - 1 = w * a + t * m - 1 + m * (-t) := by ring
        _ = 1 - 1 + m * (-t) := by rw [hwt]
        _ = m * (-t) := by ring⟩
    have haw_pow : m ∣ ((a * w) ^ v) ^ q - 1 := by
      rw [← pow_mul]
      simpa using dvd_trans haw (sub_dvd_pow_sub_pow (a * w) 1 (v * q))
    have hy_pow : m ∣ (y ^ q) ^ u - (a ^ c) ^ u :=
      dvd_trans hy (sub_dvd_pow_sub_pow (y ^ q) (a ^ c) u)
    have hac : (a ^ c) ^ u * (w ^ v) ^ q = a * (((a * w) ^ v) ^ q) := by
      calc
        (a ^ c) ^ u * (w ^ v) ^ q = a ^ (c * u) * (w ^ v) ^ q := by rw [← pow_mul]
        _ = a ^ (1 + q * v) * (w ^ v) ^ q := by rw [huv]
        _ = a * ((a ^ q) ^ v * (w ^ v) ^ q) := by
            rw [pow_add, pow_one, mul_assoc, pow_mul]
        _ = a * ((a ^ q * w ^ q) ^ v) := by
            rw [← pow_mul w v q, mul_comm v q, pow_mul w q v, ← mul_pow]
        _ = a * (((a * w) ^ v) ^ q) := by
            rw [← mul_pow, ← pow_mul, mul_comm q v, pow_mul]
    have hyw : (y ^ u * w ^ v) ^ q = (y ^ q) ^ u * (w ^ v) ^ q := by
      rw [mul_pow, ← pow_mul, mul_comm u q, pow_mul, ← pow_mul]
    have hid :
        (y ^ u * w ^ v) ^ q - a =
          ((y ^ q) ^ u - (a ^ c) ^ u) * (w ^ v) ^ q + a * (((a * w) ^ v) ^ q - 1) := by
      calc
        (y ^ u * w ^ v) ^ q - a
          = (y ^ q) ^ u * (w ^ v) ^ q - a := by rw [hyw]
        _ = ((y ^ q) ^ u - (a ^ c) ^ u) * (w ^ v) ^ q +
              ((a ^ c) ^ u * (w ^ v) ^ q - a) := by ring
        _ = ((y ^ q) ^ u - (a ^ c) ^ u) * (w ^ v) ^ q +
              a * (((a * w) ^ v) ^ q - 1) := by rw [hac]; ring
    rw [hid]
    exact dvd_add (hy_pow.mul_right ((w ^ v) ^ q)) (haw_pow.mul_left a)

/-- For an odd exponent `q` and any modulus `m : ℤ`, `b` is a `q`-th power modulo `m` if and only
if `|b|` is a `q`-th power modulo `m`. -/
theorem exists_pow_sub_dvd_iff_abs {q : ℕ} (hq : Odd q) {m b : ℤ} :
    (∃ x : ℤ, m ∣ x ^ q - b) ↔ (∃ x : ℤ, m ∣ x ^ q - |b|) := by
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb]
  · rw [abs_of_neg hb]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩
    · rw [hq.neg_pow]
      have hid : -x ^ q - -b = -(x ^ q - b) := by ring
      rw [hid, dvd_neg]
      exact hx
    · rw [hq.neg_pow]
      have hid : -x ^ q - b = -(x ^ q - -b) := by ring
      rw [hid, dvd_neg]
      exact hx

/-- Modulo a prime `p` not dividing `b`, `b` is a `q`-th power modulo `p` if and only if
`PaperLib.Int.powerFreePart q b` is a `q`-th power modulo `p`. -/
theorem exists_pow_sub_dvd_iff_powerFreePart {q p : ℕ} (hp : p.Prime) {b : ℤ}
    (hpb : ¬ (p : ℤ) ∣ b) :
    (∃ x : ℤ, (p : ℤ) ∣ x ^ q - b) ↔ (∃ x : ℤ, (p : ℤ) ∣ x ^ q - Int.powerFreePart q b) := by
  rcases exists_eq_powerFreePart_mul_pow q b with ⟨r, hr_eq, hr_ndvd⟩
  have hcop : IsCoprime (r : ℤ) (p : ℤ) := isCoprime_of_prime_not_dvd hp (hr_ndvd p hp hpb)
  conv_lhs => rw [hr_eq]
  exact exists_pow_sub_dvd_mul_pow_iff hcop

/-- For an odd exponent `q` and a prime `p` not dividing `b`, `b` is a `q`-th power modulo `p` if
and only if `PaperLib.Int.powerFreePart q |b|` is a `q`-th power modulo `p`. -/
theorem exists_pow_sub_dvd_iff_powerFreePart_abs {q p : ℕ} (hq : Odd q) (hp : p.Prime) {b : ℤ}
    (hpb : ¬ (p : ℤ) ∣ b) :
    (∃ x : ℤ, (p : ℤ) ∣ x ^ q - b) ↔ (∃ x : ℤ, (p : ℤ) ∣ x ^ q - Int.powerFreePart q |b|) := by
  have hp_abs : ¬ (p : ℤ) ∣ |b| := by
    rwa [Int.natCast_dvd, Int.natAbs_abs, ← Int.natCast_dvd]
  rw [exists_pow_sub_dvd_iff_abs hq, exists_pow_sub_dvd_iff_powerFreePart hp hp_abs]

/-- Sharpness witness for `Odd q` in `PaperLib.Int.exists_pow_sub_dvd_iff_abs`: at `q = 2`,
`p = 3`, and `b = -1`, `3 ∤ -1` and `|-1| = 1` is a square modulo `3`, whereas `-1` is not a
square modulo `3`. -/
theorem exists_sq_sub_dvd_abs_and_not_exists_sq_sub_dvd_three :
    ¬ ((3 : ℤ) ∣ -1) ∧
      (∃ x : ℤ, (3 : ℤ) ∣ x ^ 2 - |-1|) ∧
      ¬ ∃ x : ℤ, (3 : ℤ) ∣ x ^ 2 - (-1) := by
  refine ⟨by omega, ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hrem : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hdiv : x = 3 * (x / 3) + x % 3 := (Int.mul_ediv_add_emod x 3).symm
  rcases hx with ⟨k, hk⟩
  rcases hrem with hr | hr | hr <;>
  · rw [hdiv, hr] at hk
    have hmod : (3 * (x / 3) + _ ) ^ 2 - -1 = 3 * k := hk
    ring_nf at hmod
    omega

/-- Coprime-exponent invariance modulo a prime `p`: for a prime `q`, `Nat.Coprime c q`, and a
prime `p` not dividing `a`, `a` is a `q`-th power modulo `p` if and only if
`PaperLib.Int.powerFreePart q (a ^ c)` is a `q`-th power modulo `p`. -/
theorem exists_pow_sub_dvd_iff_powerFreePart_pow {q p c : ℕ} (hq : q.Prime) (hp : p.Prime)
    {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) (hc : Nat.Coprime c q) :
    (∃ x : ℤ, (p : ℤ) ∣ x ^ q - a) ↔
      (∃ x : ℤ, (p : ℤ) ∣ x ^ q - Int.powerFreePart q (a ^ c)) := by
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hpac : ¬ (p : ℤ) ∣ a ^ c := fun h ↦ hpa (hp_int.dvd_of_dvd_pow h)
  rw [exists_pow_sub_dvd_pow_iff hq.two_le hc (isCoprime_of_prime_not_dvd hp hpa),
    exists_pow_sub_dvd_iff_powerFreePart hp hpac]

/-- Coprime-exponent invariance modulo `q ^ q` for `q ∤ a`: for a prime `q`, `Nat.Coprime c q`,
and `a : ℤ` not divisible by `q`, `a` is a `q`-th power modulo `q ^ q` if and only if
`PaperLib.Int.powerFreePart q (a ^ c)` is a `q`-th power modulo `q ^ q`. -/
theorem exists_pow_sub_prime_pow_dvd_iff_powerFreePart_pow {q c : ℕ} (hq : q.Prime)
    {a : ℤ} (hqa : ¬ (q : ℤ) ∣ a) (hc : Nat.Coprime c q) :
    (∃ x : ℤ, (q : ℤ) ^ q ∣ x ^ q - a) ↔
      (∃ x : ℤ, (q : ℤ) ^ q ∣ x ^ q - Int.powerFreePart q (a ^ c)) := by
  have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  have hqac : ¬ (q : ℤ) ∣ a ^ c := fun h ↦ hqa (hq_int.dvd_of_dvd_pow h)
  have hcop_a : IsCoprime a ((q : ℤ) ^ q) := (isCoprime_of_prime_not_dvd hq hqa).pow_right
  rcases exists_eq_powerFreePart_mul_pow q (a ^ c) with ⟨r, hr_eq, hr_ndvd⟩
  have hcop_r : IsCoprime (r : ℤ) ((q : ℤ) ^ q) :=
    (isCoprime_of_prime_not_dvd hq (hr_ndvd q hq hqac)).pow_right
  rw [exists_pow_sub_dvd_pow_iff hq.two_le hc hcop_a]
  conv_lhs => rw [hr_eq]
  exact exists_pow_sub_dvd_mul_pow_iff hcop_r

/-- Prime-power valuation obstruction: if `p` is prime, `1 ≤ ν ≤ q - 1`, and `p ^ ν ∥ a`, then
`a` is not a `q`-th power modulo `p ^ (ν + 1)`. -/
theorem not_exists_pow_sub_dvd_of_exactPrimePowDvd {p q ν : ℕ} (hp : p.Prime)
    (hν₁ : 1 ≤ ν) (hνq : ν ≤ q - 1) {a : ℤ} (ha : Int.ExactPrimePowDvd p ν a) :
    ¬ ∃ x : ℤ, (p : ℤ) ^ (ν + 1) ∣ x ^ q - a := by
  rintro ⟨x, hx⟩
  have hνq' : ν + 1 ≤ q := by omega
  have hp_a : (p : ℤ) ∣ a := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) ha.dvd
  have hp_sub : (p : ℤ) ∣ x ^ q - a := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hx
  have hp_xq : (p : ℤ) ∣ x ^ q := by
    simpa using dvd_add hp_sub hp_a
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_x : (p : ℤ) ∣ x := hp_int.dvd_of_dvd_pow hp_xq
  have hpq_xq : (p : ℤ) ^ (ν + 1) ∣ x ^ q :=
    dvd_trans (pow_dvd_pow (p : ℤ) hνq') (pow_dvd_pow_of_dvd hp_x q)
  have hp_succ_a : (p : ℤ) ^ (ν + 1) ∣ a := by
    simpa using dvd_sub hpq_xq hx
  exact ha.not_pow_succ_dvd hp_succ_a

/-- Prime-power valuation obstruction modulo `p ^ q`: if `p` is prime, `1 ≤ ν ≤ q - 1`, and
`p ^ ν ∥ a`, then `a` is not a `q`-th power modulo `p ^ q`. -/
theorem not_exists_pow_sub_pow_dvd_of_exactPrimePowDvd {p q ν : ℕ} (hp : p.Prime)
    (hν₁ : 1 ≤ ν) (hνq : ν ≤ q - 1) {a : ℤ} (ha : Int.ExactPrimePowDvd p ν a) :
    ¬ ∃ x : ℤ, (p : ℤ) ^ q ∣ x ^ q - a := by
  rintro ⟨x, hx⟩
  have hνq' : ν + 1 ≤ q := by omega
  exact not_exists_pow_sub_dvd_of_exactPrimePowDvd hp hν₁ hνq ha
    ⟨x, dvd_trans (pow_dvd_pow (p : ℤ) hνq') hx⟩

/-- Every `q`-free integer divisible by a prime `p` fails to be a `q`-th power modulo `p ^ q`. -/
theorem not_exists_pow_sub_pow_dvd_of_isPowerFree_of_dvd {p q : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : Int.IsPowerFree q a) (hpa : (p : ℤ) ∣ a) :
    ¬ ∃ x : ℤ, (p : ℤ) ^ q ∣ x ^ q - a := by
  obtain ⟨hane, hlt⟩ := isPowerFree_iff_factorization_lt.mp ha
  have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hane
  have hdvd : p ^ 1 ∣ a.natAbs := by
    rw [pow_one, ← Int.natCast_dvd]
    exact hpa
  have hν₁ : 1 ≤ a.natAbs.factorization p := (hp.pow_dvd_iff_le_factorization hna).mp hdvd
  have hνq : a.natAbs.factorization p ≤ q - 1 := by
    have := hlt p hp
    omega
  exact not_exists_pow_sub_pow_dvd_of_exactPrimePowDvd hp hν₁ hνq
    (exactPrimePowDvd_factorization hp hane)

/-- Coprime-exponent invariance modulo `q ^ q` for arbitrary `q`-free integers (covering both
`q ∤ a` and `q ∣ a`): for a prime `q`, `Nat.Coprime c q`, and a `q`-free integer `a`, `a` is a
`q`-th power modulo `q ^ q` if and only if `PaperLib.Int.powerFreePart q (a ^ c)` is a `q`-th
power modulo `q ^ q`. -/
theorem exists_pow_sub_prime_pow_dvd_iff_powerFreePart_pow_of_isPowerFree {q c : ℕ}
    (hq : q.Prime) {a : ℤ} (ha : Int.IsPowerFree q a) (hc : Nat.Coprime c q) :
    (∃ x : ℤ, (q : ℤ) ^ q ∣ x ^ q - a) ↔
      (∃ x : ℤ, (q : ℤ) ^ q ∣ x ^ q - Int.powerFreePart q (a ^ c)) := by
  by_cases hqa : (q : ℤ) ∣ a
  · have hnot_lhs : ¬ ∃ x : ℤ, (q : ℤ) ^ q ∣ x ^ q - a :=
      not_exists_pow_sub_pow_dvd_of_isPowerFree_of_dvd hq ha hqa
    have hac_ne : a ^ c ≠ 0 := pow_ne_zero c ha.ne_zero
    have hpf_pf : Int.IsPowerFree q (Int.powerFreePart q (a ^ c)) :=
      isPowerFree_powerFreePart hq.one_le hac_ne
    have hq_dvd_pf : (q : ℤ) ∣ Int.powerFreePart q (a ^ c) := by
      rw [dvd_powerFreePart_iff hq hac_ne, Int.natAbs_pow, Nat.factorization_pow,
        smul_apply, smul_eq_mul]
      intro hqdvd
      rcases hq.dvd_mul.mp hqdvd with hqc | hqν
      · exact hq.not_dvd_one (hc ▸ Nat.dvd_gcd hqc (dvd_refl q))
      · obtain ⟨hane, hlt⟩ := isPowerFree_iff_factorization_lt.mp ha
        have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hane
        have hdvd1 : q ^ 1 ∣ a.natAbs := by
          rw [pow_one, ← Int.natCast_dvd]
          exact hqa
        have h1 : 1 ≤ a.natAbs.factorization q := (hq.pow_dvd_iff_le_factorization hna).mp hdvd1
        have h2 : a.natAbs.factorization q < q := hlt q hq
        have hle := Nat.le_of_dvd (by omega) hqν
        omega
    have hnot_rhs : ¬ ∃ x : ℤ, (q : ℤ) ^ q ∣ x ^ q - Int.powerFreePart q (a ^ c) :=
      not_exists_pow_sub_pow_dvd_of_isPowerFree_of_dvd hq hpf_pf hq_dvd_pf
    exact iff_of_false hnot_lhs hnot_rhs
  · exact exists_pow_sub_prime_pow_dvd_iff_powerFreePart_pow hq hqa hc

end Int

end PaperLib

end

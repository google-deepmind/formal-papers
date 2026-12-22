module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.IntervalCases

/-!
# Prime Divisor Sums and Prime-Part Integer Partitions

This module develops the Alladi–Erdős prime divisor sum $B(n) = \sum_{p \mid n} v_p(n)\,p$ and
Hall's distinct prime divisor sum $\beta(n) = \sum_{p \mid n} p$ on `ArithmeticFunction ℕ`,
together with the prime-part integer partition counting function $\kappa(m)$:

1. **Unshifted prime divisor sums**: `ArithmeticFunction.sumPrimeFactors` ($B$) and
   `ArithmeticFunction.sumDistinctPrimeFactors` ($\beta$), complete additivity of $B$ and
   additivity of $\beta$, size bounds $B(n) \le n$, fixed-point characterization
   $B(n) = n \iff n \text{ prime or } n = 4$, composite upper bound $2 B(n) \le n + 4$, and
   prime-multiplicity bound $B(n) \le \Omega(n) P^+(n)$.
2. **Prime-part partitions and recurrence**: `ArithmeticFunction.primePartitionCount` ($\kappa(m)$),
   the canonical equivalence `ArithmeticFunction.equivPrimePartition` between
   $\{n \ge 1 : B(n) = m\}$ and partitions of $m$ into prime parts, and the exact recurrence
   $m\,\kappa(m) = \beta(m) + \sum_{i = 1}^{m - 1} \kappa(m - i)\,\beta(i)$ for $m \ge 1$.

## Main declarations

* `ArithmeticFunction.sumPrimeFactors`, `ArithmeticFunction.sumPrimeFactors_def`,
  `ArithmeticFunction.sumPrimeFactors_apply`, `ArithmeticFunction.sumPrimeFactors_mul`,
  `ArithmeticFunction.isCompletelyAdditive_sumPrimeFactors`,
  `ArithmeticFunction.sumPrimeFactors_pow`,
  `ArithmeticFunction.sumPrimeFactors_eq_sum_primeFactorsList`.
* `ArithmeticFunction.sumDistinctPrimeFactors`, `ArithmeticFunction.sumDistinctPrimeFactors_def`,
  `ArithmeticFunction.sumDistinctPrimeFactors_apply`,
  `ArithmeticFunction.sumDistinctPrimeFactors_mul_of_coprime`,
  `ArithmeticFunction.isAdditive_sumDistinctPrimeFactors`,
  `ArithmeticFunction.sumDistinctPrimeFactors_le_sumPrimeFactors`.
* `ArithmeticFunction.sumPrimeFactors_le_self`, `ArithmeticFunction.sumPrimeFactors_eq_self_iff`,
  `ArithmeticFunction.sumPrimeFactors_lt_self_of_composite`,
  `ArithmeticFunction.two_mul_sumPrimeFactors_le_add_four`,
  `ArithmeticFunction.sumPrimeFactors_le_cardFactors_mul_maxPrimeFac`.
* `ArithmeticFunction.primePartitionCount`, `ArithmeticFunction.equivPrimePartition`,
  `ArithmeticFunction.card_filter_sumPrimeFactors_eq_primePartitionCount`,
  `ArithmeticFunction.mul_primePartitionCount_eq_sum`.

## References

* Snehal Shekatkar, Tian An Wong, *Shifts of the prime divisor function of Alladi and
  Erd\H{o}s*, arXiv:1710.10875 (2017) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace ArithmeticFunction

open scoped Omega

/-! ### Unshifted Prime Divisor Sums $B(n)$ and $\beta(n)$ -/

section Unshifted

/-- The Alladi–Erdős prime divisor sum $B(n) = \sum_{p \mid n} v_p(n)\,p$ (vanishing at $0$ and
$1$). -/
@[expose] def sumPrimeFactors : ArithmeticFunction ℕ where
  toFun n := ∑ p ∈ n.primeFactors, n.factorization p * p
  map_zero' := by simp

/-- Definitional unfolding of `ArithmeticFunction.sumPrimeFactors`. -/
theorem sumPrimeFactors_def :
    sumPrimeFactors = ⟨fun n ↦ ∑ p ∈ n.primeFactors, n.factorization p * p, by simp⟩ := rfl

/-- Pointwise evaluation of `ArithmeticFunction.sumPrimeFactors`. -/
theorem sumPrimeFactors_apply (n : ℕ) :
    sumPrimeFactors n = ∑ p ∈ n.primeFactors, n.factorization p * p := rfl

/-- `sumPrimeFactors` vanishes at `0`. -/
@[grind =] theorem sumPrimeFactors_zero : sumPrimeFactors 0 = 0 := by simp

/-- `sumPrimeFactors` vanishes at `1`. -/
@[simp, grind =] theorem sumPrimeFactors_one : sumPrimeFactors 1 = 0 := by
  simp [sumPrimeFactors_apply]

/-- Expansion of `sumPrimeFactors n` as a `Finsupp.sum` over `n.factorization`. -/
theorem sumPrimeFactors_eq_sum_factorization (n : ℕ) :
    sumPrimeFactors n = n.factorization.sum fun p k ↦ k * p := by
  rw [sumPrimeFactors_apply, Finsupp.sum, Nat.support_factorization]

/-- At a prime `p`, `sumPrimeFactors p = p`. -/
@[simp, grind =] theorem sumPrimeFactors_apply_prime {p : ℕ} (hp : p.Prime) :
    sumPrimeFactors p = p := by
  rw [sumPrimeFactors_eq_sum_factorization, hp.factorization, Finsupp.sum_single_index (by simp),
    one_mul]

/-- At a prime power `p ^ k`, `sumPrimeFactors (p ^ k) = k * p`. -/
@[simp, grind =] theorem sumPrimeFactors_apply_prime_pow {p k : ℕ} (hp : p.Prime) :
    sumPrimeFactors (p ^ k) = k * p := by
  rw [sumPrimeFactors_eq_sum_factorization, hp.factorization_pow,
    Finsupp.sum_single_index (by simp)]

/-- Complete additivity on nonzero arguments: `B(m * n) = B(m) + B(n)` for `m ≠ 0` and `n ≠ 0`. -/
theorem sumPrimeFactors_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    sumPrimeFactors (m * n) = sumPrimeFactors m + sumPrimeFactors n := by
  rw [sumPrimeFactors_eq_sum_factorization, sumPrimeFactors_eq_sum_factorization,
    sumPrimeFactors_eq_sum_factorization, Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- The prime divisor sum `sumPrimeFactors` is a completely additive arithmetic function. -/
theorem isCompletelyAdditive_sumPrimeFactors : sumPrimeFactors.IsCompletelyAdditive :=
  isCompletelyAdditive_iff.mpr ⟨sumPrimeFactors_one, sumPrimeFactors_mul⟩

/-- For all `n, k : ℕ`, `sumPrimeFactors (n ^ k) = k * sumPrimeFactors n`. -/
theorem sumPrimeFactors_pow (n k : ℕ) :
    sumPrimeFactors (n ^ k) = k * sumPrimeFactors n := by
  rcases eq_or_ne n 0 with rfl | hn
  · cases k <;> simp
  · simpa only [smul_eq_mul] using isCompletelyAdditive_sumPrimeFactors.map_pow hn k

private lemma sumPrimeFactors_list_prod :
    ∀ {l : List ℕ}, (∀ p ∈ l, p.Prime) → sumPrimeFactors l.prod = l.sum
  | [], _ => by simp
  | p :: l, hl => by
    have hp : p.Prime := hl p List.mem_cons_self
    have hrest : ∀ q ∈ l, q.Prime := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    have hprod_ne : l.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ (hrest 0 h0).ne_zero rfl
    rw [List.prod_cons, List.sum_cons, sumPrimeFactors_mul hp.ne_zero hprod_ne,
      sumPrimeFactors_apply_prime hp, sumPrimeFactors_list_prod hrest]

/-- `sumPrimeFactors n` equals the sum of `n.primeFactorsList` counted with multiplicity. -/
theorem sumPrimeFactors_eq_sum_primeFactorsList (n : ℕ) :
    sumPrimeFactors n = n.primeFactorsList.sum := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · conv_lhs => rw [← Nat.prod_primeFactorsList hn]
    exact sumPrimeFactors_list_prod fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp

/-- Hall's sum of distinct prime divisors $\beta(n) = \sum_{p \mid n} p$ (vanishing at $0$ and
$1$). -/
@[expose] def sumDistinctPrimeFactors : ArithmeticFunction ℕ where
  toFun n := ∑ p ∈ n.primeFactors, p
  map_zero' := by simp

/-- Definitional unfolding of `ArithmeticFunction.sumDistinctPrimeFactors`. -/
theorem sumDistinctPrimeFactors_def :
    sumDistinctPrimeFactors = ⟨fun n ↦ ∑ p ∈ n.primeFactors, p, by simp⟩ := rfl

/-- Pointwise evaluation of `ArithmeticFunction.sumDistinctPrimeFactors`. -/
theorem sumDistinctPrimeFactors_apply (n : ℕ) :
    sumDistinctPrimeFactors n = ∑ p ∈ n.primeFactors, p := rfl

/-- `sumDistinctPrimeFactors` vanishes at `0`. -/
@[grind =] theorem sumDistinctPrimeFactors_zero : sumDistinctPrimeFactors 0 = 0 := by simp

/-- `sumDistinctPrimeFactors` vanishes at `1`. -/
@[simp, grind =] theorem sumDistinctPrimeFactors_one : sumDistinctPrimeFactors 1 = 0 := by
  simp [sumDistinctPrimeFactors_apply]

/-- At a prime `p`, `sumDistinctPrimeFactors p = p`. -/
@[simp, grind =] theorem sumDistinctPrimeFactors_apply_prime {p : ℕ} (hp : p.Prime) :
    sumDistinctPrimeFactors p = p := by
  rw [sumDistinctPrimeFactors_apply, hp.primeFactors, sum_singleton]

/-- At a nontrivial prime power `p ^ k` (`k ≠ 0`), `sumDistinctPrimeFactors (p ^ k) = p`. -/
@[simp, grind =] theorem sumDistinctPrimeFactors_apply_prime_pow {p k : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) : sumDistinctPrimeFactors (p ^ k) = p := by
  rw [sumDistinctPrimeFactors_apply, Nat.primeFactors_pow p hk, hp.primeFactors, sum_singleton]

/-- Additivity on coprime arguments: `β(m * n) = β(m) + β(n)` whenever `m.Coprime n`. -/
theorem sumDistinctPrimeFactors_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sumDistinctPrimeFactors (m * n) = sumDistinctPrimeFactors m + sumDistinctPrimeFactors n := by
  rw [sumDistinctPrimeFactors_apply, sumDistinctPrimeFactors_apply, sumDistinctPrimeFactors_apply,
    hmn.primeFactors_mul, sum_union hmn.disjoint_primeFactors]

/-- The distinct prime divisor sum `sumDistinctPrimeFactors` is an additive arithmetic function. -/
theorem isAdditive_sumDistinctPrimeFactors : sumDistinctPrimeFactors.IsAdditive :=
  isAdditive_iff.mpr
    ⟨sumDistinctPrimeFactors_one, fun _ _ hmn ↦ sumDistinctPrimeFactors_mul_of_coprime hmn⟩

/-- Pointwise dominance `β(n) ≤ B(n)` for every `n : ℕ`. -/
theorem sumDistinctPrimeFactors_le_sumPrimeFactors (n : ℕ) :
    sumDistinctPrimeFactors n ≤ sumPrimeFactors n := by
  rw [sumDistinctPrimeFactors_apply, sumPrimeFactors_apply]
  refine sum_le_sum fun p hp ↦ ?_
  have hpos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  exact le_mul_of_one_le_left (Nat.zero_le p) hpos

/-! ### Core Size Bounds and Fixed-Point Characterizations -/

private lemma exists_prime_mul_of_composite {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    ∃ p m : ℕ, p.Prime ∧ 2 ≤ p ∧ 2 ≤ m ∧ p * m = n ∧
      sumPrimeFactors n = p + sumPrimeFactors m := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hpm⟩ := Nat.minFac_dvd n
  have hpm' : p * m = n := hpm.symm
  have hm2 : 2 ≤ m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [mul_zero] at hpm'; omega
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [mul_one] at hpm'; exact (hnp (hpm' ▸ hp)).elim
    · omega
  refine ⟨p, m, hp, hp.two_le, hm2, hpm', ?_⟩
  rw [← hpm', sumPrimeFactors_mul hp.ne_zero (by omega), sumPrimeFactors_apply_prime hp]

/-- Every integer `n ≥ 2` satisfies `2 ≤ β(n)`. -/
theorem two_le_sumDistinctPrimeFactors_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ sumDistinctPrimeFactors n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩
  rw [sumDistinctPrimeFactors_apply]
  exact hp.two_le.trans (single_le_sum (f := fun p ↦ p) (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Every integer `n ≥ 2` satisfies `2 ≤ B(n)`. -/
theorem two_le_sumPrimeFactors_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ≤ sumPrimeFactors n :=
  (two_le_sumDistinctPrimeFactors_of_two_le hn).trans (sumDistinctPrimeFactors_le_sumPrimeFactors n)

/-- Every integer `n ≥ 2` satisfies `0 < B(n)`. -/
theorem sumPrimeFactors_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < sumPrimeFactors n :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_sumPrimeFactors_of_two_le hn)

/-- `B(n) = 0` if and only if `n ≤ 1`. -/
@[simp, grind =] theorem sumPrimeFactors_eq_zero_iff {n : ℕ} : sumPrimeFactors n = 0 ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by interval_cases n <;> simp⟩
  by_contra hgt
  exact (sumPrimeFactors_pos_of_two_le (by omega)).ne' h

/-- `β(n) = 0` if and only if `n ≤ 1`. -/
@[simp, grind =] theorem sumDistinctPrimeFactors_eq_zero_iff {n : ℕ} :
    sumDistinctPrimeFactors n = 0 ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by interval_cases n <;> simp⟩
  by_contra hgt
  have := two_le_sumDistinctPrimeFactors_of_two_le (n := n) (by omega)
  omega

/-- Upper bound `B(n) ≤ n` for all `n : ℕ`. -/
theorem sumPrimeFactors_le_self (n : ℕ) : sumPrimeFactors n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · interval_cases n <;> simp
    · by_cases hpr : n.Prime
      · rw [sumPrimeFactors_apply_prime hpr]
      · obtain ⟨p, m, _, hp2, hm2, hpm, hBn⟩ := exists_prime_mul_of_composite hn2 hpr
        have hBm : sumPrimeFactors m ≤ m := ih m (by nlinarith)
        nlinarith

/-- Upper bound `β(n) ≤ n` for all `n : ℕ`. -/
theorem sumDistinctPrimeFactors_le_self (n : ℕ) : sumDistinctPrimeFactors n ≤ n :=
  (sumDistinctPrimeFactors_le_sumPrimeFactors n).trans (sumPrimeFactors_le_self n)

/-- For `1 ≤ n`, `B(n) = n` if and only if `n` is prime or `n = 4`. -/
theorem sumPrimeFactors_eq_self_iff {n : ℕ} (hn : 1 ≤ n) :
    sumPrimeFactors n = n ↔ n.Prime ∨ n = 4 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · simp at heq
    · by_cases hpr : n.Prime
      · exact Or.inl hpr
      · right
        obtain ⟨p, m, _, hp2, hm2, hpm, hBn⟩ := exists_prime_mul_of_composite hn2 hpr
        have hBm : sumPrimeFactors m ≤ m := sumPrimeFactors_le_self m
        nlinarith
  · rintro (hpr | rfl)
    · exact sumPrimeFactors_apply_prime hpr
    · simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two

/-- Every composite integer `n > 4` satisfies `B(n) < n`. -/
theorem sumPrimeFactors_lt_self_of_composite {n : ℕ} (hnp : ¬ n.Prime) (hn : 4 < n) :
    sumPrimeFactors n < n := by
  refine lt_of_le_of_ne (sumPrimeFactors_le_self n) fun heq ↦ ?_
  rcases (sumPrimeFactors_eq_self_iff (by omega)).mp heq with hpr | rfl
  · exact hnp hpr
  · omega

/-- Every composite integer `n ≥ 2` satisfies `4 ≤ B(n)`. -/
theorem four_le_sumPrimeFactors_of_composite {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    4 ≤ sumPrimeFactors n := by
  obtain ⟨p, m, _, hp2, hm2, _, hBn⟩ := exists_prime_mul_of_composite hn hnp
  have hBm : 2 ≤ sumPrimeFactors m := two_le_sumPrimeFactors_of_two_le hm2
  omega

/-- Every composite integer `n ≥ 2` satisfies `β(n) < n`. -/
theorem sumDistinctPrimeFactors_lt_self_of_composite {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    sumDistinctPrimeFactors n < n := by
  rcases lt_or_ge 4 n with hn4 | hn4
  · exact (sumDistinctPrimeFactors_le_sumPrimeFactors n).trans_lt
      (sumPrimeFactors_lt_self_of_composite hnp hn4)
  · interval_cases n
    · exact (hnp Nat.prime_two).elim
    · exact (hnp Nat.prime_three).elim
    · have h4 := sumDistinctPrimeFactors_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
      norm_num at h4 ⊢; omega

/-- Every composite integer `n ≥ 2` satisfies `2 * B(n) ≤ n + 4` (i.e., $B(n) \le 2 + n / 2$). -/
theorem two_mul_sumPrimeFactors_le_add_four {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    2 * sumPrimeFactors n ≤ n + 4 := by
  obtain ⟨p, m, _, hp2, hm2, hpm, hBn⟩ := exists_prime_mul_of_composite hn hnp
  have hBm : sumPrimeFactors m ≤ m := sumPrimeFactors_le_self m
  nlinarith

/-- Natural-division form of `two_mul_sumPrimeFactors_le_add_four`: for composite `n ≥ 2`,
`B(n) ≤ 2 + n / 2`. -/
theorem sumPrimeFactors_le_two_add_half_of_composite {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    sumPrimeFactors n ≤ 2 + n / 2 := by
  have := two_mul_sumPrimeFactors_le_add_four hn hnp
  omega

/-- Upper bound `B(n) ≤ Ω(n) * n.maxPrimeFac` in terms of the prime-factor multiplicity count `Ω`
and the greatest prime factor `Nat.maxPrimeFac`. -/
theorem sumPrimeFactors_le_cardFactors_mul_maxPrimeFac (n : ℕ) :
    sumPrimeFactors n ≤ Ω n * n.maxPrimeFac := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  calc
    sumPrimeFactors n = ∑ p ∈ n.primeFactors, n.factorization p * p := sumPrimeFactors_apply n
    _ ≤ ∑ p ∈ n.primeFactors, n.factorization p * n.maxPrimeFac :=
      sum_le_sum fun p hp ↦ Nat.mul_le_mul_left _
        (Nat.le_maxPrimeFac hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    _ = (∑ p ∈ n.primeFactors, n.factorization p) * n.maxPrimeFac := by rw [← sum_mul]
    _ = Ω n * n.maxPrimeFac := by
      rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

end Unshifted

/-! ### Prime-Part Integer Partitions and Recurrence -/

section PrimePartitions

/-- The number $\kappa(m)$ of partitions of $m$ into prime parts. -/
@[expose] def primePartitionCount (m : ℕ) : ℕ :=
  (Nat.Partition.restricted m Nat.Prime).card

/-- Definitional unfolding of `ArithmeticFunction.primePartitionCount`. -/
theorem primePartitionCount_def (m : ℕ) :
    primePartitionCount m = (Nat.Partition.restricted m Nat.Prime).card := rfl

/-- `primePartitionCount 0 = 1` (the empty partition). -/
@[simp, grind =] theorem primePartitionCount_zero : primePartitionCount 0 = 1 := by
  rw [primePartitionCount_def]
  have h : Nat.Partition.restricted 0 Nat.Prime = Finset.univ := by
    ext P; simp [Nat.Partition.restricted]
  rw [h, Finset.card_univ, Fintype.card_unique]

/-- `primePartitionCount 1 = 0` (`1` is not prime). -/
@[simp, grind =] theorem primePartitionCount_one : primePartitionCount 1 = 0 := by
  rw [primePartitionCount_def, Finset.card_eq_zero]
  ext P
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_forall]
  refine ⟨1, ?_, Nat.not_prime_one⟩
  rw [Nat.Partition.partition_one_parts]
  exact Multiset.mem_singleton_self 1

private lemma multiset_prod_pos_of_prime {s : Multiset ℕ} (hs : ∀ p ∈ s, p.Prime) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a.Prime := hs a (Multiset.mem_cons_self a s)
    have hrest : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.prod_cons]
    exact Nat.mul_pos ha.pos (ih hrest)

private lemma sumPrimeFactors_multiset_prod {s : Multiset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    sumPrimeFactors s.prod = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a.Prime := hs a (Multiset.mem_cons_self a s)
    have hrest : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
    have hs_pos : 1 ≤ s.prod := multiset_prod_pos_of_prime hrest
    rw [Multiset.prod_cons, Multiset.sum_cons, sumPrimeFactors_mul ha.ne_zero (by omega),
      sumPrimeFactors_apply_prime ha, ih hrest]

private lemma primeFactorsList_multiset_prod {s : Multiset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (s.prod.primeFactorsList : Multiset ℕ) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a.Prime := hs a (Multiset.mem_cons_self a s)
    have hrest : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
    have hs_pos : 1 ≤ s.prod := multiset_prod_pos_of_prime hrest
    rw [Multiset.prod_cons]
    have hperm := Nat.perm_primeFactorsList_mul ha.ne_zero (by omega : s.prod ≠ 0)
    rw [Multiset.coe_eq_coe.mpr hperm, Nat.primeFactorsList_prime ha]
    exact congrArg (a ::ₘ ·) (ih hrest)

/-- Canonical equivalence between positive integers $n \ge 1$ with $B(n) = m$ and partitions of
$m$ into prime parts. -/
def equivPrimePartition (m : ℕ) :
    {n : ℕ // 1 ≤ n ∧ sumPrimeFactors n = m} ≃ {P : Nat.Partition m // ∀ p ∈ P.parts, p.Prime} where
  toFun x :=
    ⟨{ parts := (x.val.primeFactorsList : Multiset ℕ)
       parts_pos := fun {p} hp ↦
         (Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hp)).pos
       parts_sum := by
         rw [Multiset.sum_coe, ← sumPrimeFactors_eq_sum_primeFactorsList, x.property.2] },
     fun p hp ↦ Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hp)⟩
  invFun P :=
    ⟨P.val.parts.prod, multiset_prod_pos_of_prime P.property,
     (sumPrimeFactors_multiset_prod P.property).trans P.val.parts_sum⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [Multiset.prod_coe]
    exact Nat.prod_primeFactorsList (by have := x.property.1; omega)
  right_inv P := Subtype.ext <| Nat.Partition.ext <| primeFactorsList_multiset_prod P.property

private lemma prod_le_two_pow_sum : ∀ l : List ℕ, l.prod ≤ 2 ^ l.sum
  | [] => by simp
  | p :: l => by
    rw [List.prod_cons, List.sum_cons, _root_.pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (prod_le_two_pow_sum l)

/-- For every $m \ge 1$, the set $\{n \in [1, 2^m] : B(n) = m\}$ has cardinality
`primePartitionCount m` (and coincides with all positive solutions $n \ge 1$ to $B(n) = m$). -/
theorem sumPrimeFactors_le_two_pow_bound {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ sumPrimeFactors n := by
  have hn0 : n ≠ 0 := by omega
  rw [sumPrimeFactors_eq_sum_primeFactorsList]
  conv_lhs => rw [← Nat.prod_primeFactorsList hn0]
  exact prod_le_two_pow_sum n.primeFactorsList

/-- Cardinality of the bounded preimage $\{n \in [1, 2^m] : B(n) = m\}$ equals
`primePartitionCount m`. -/
theorem card_filter_sumPrimeFactors_eq_primePartitionCount (m : ℕ) :
    ((Finset.Icc 1 (2 ^ m)).filter (fun n ↦ sumPrimeFactors n = m)).card =
      primePartitionCount m := by
  rw [primePartitionCount_def]
  refine Finset.card_bij (fun n hn ↦ (equivPrimePartition m ⟨n,
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩).val)
    (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (fun P hP ↦ ?_)
  · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (equivPrimePartition m _).property
  · have hsub : (equivPrimePartition m ⟨n₁, (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1,
        (Finset.mem_filter.mp hn₁).2⟩) =
        (equivPrimePartition m ⟨n₂, (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1,
        (Finset.mem_filter.mp hn₂).2⟩) := Subtype.ext heq
    exact congrArg Subtype.val ((equivPrimePartition m).injective hsub)
  · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    let x := (equivPrimePartition m).symm ⟨P, hP⟩
    have hx_le : x.val ≤ 2 ^ m := by
      have := sumPrimeFactors_le_two_pow_bound x.property.1
      rwa [x.property.2] at this
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨x.property.1, hx_le⟩, x.property.2⟩,
        ?_⟩
    exact congrArg Subtype.val ((equivPrimePartition m).apply_symm_apply ⟨P, hP⟩)

private lemma multiset_sum_le_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]
  exact Nat.le_add_right _ _

private lemma card_primePart_count_ge (m p k : ℕ) (hp : p.Prime) (_hk : 1 ≤ k) :
    ((Nat.Partition.restricted m Nat.Prime).filter (fun P ↦ k ≤ P.parts.count p)).card =
      if k * p ≤ m then primePartitionCount (m - k * p) else 0 := by
  split_ifs with hle
  · rw [primePartitionCount_def]
    refine Finset.card_bij
      (fun P hP ↦
        { parts := P.parts - Multiset.replicate k p
          parts_pos := fun {q} hq ↦
            P.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq)
          parts_sum := by
            have hrep : Multiset.replicate k p ≤ P.parts :=
              Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hP).2
            have hsum := congrArg Multiset.sum (tsub_add_cancel_of_le hrep)
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at hsum
            omega })
      (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun Q hQ ↦ ?_)
    · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact fun q hq ↦ hP.1 q (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq)
    · have hrep₁ : Multiset.replicate k p ≤ P₁.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hP₁).2
      have hrep₂ : Multiset.replicate k p ≤ P₂.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hP₂).2
      have hparts : P₁.parts - Multiset.replicate k p = P₂.parts - Multiset.replicate k p :=
        congrArg Nat.Partition.parts heq
      exact Nat.Partition.ext <| by
        rw [← tsub_add_cancel_of_le hrep₁, ← tsub_add_cancel_of_le hrep₂, hparts]
    · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      let P : Nat.Partition m :=
        { parts := Multiset.replicate k p + Q.parts
          parts_pos := fun {q} hq ↦ by
            rcases Multiset.mem_add.mp hq with h1 | h2
            · rw [Multiset.eq_of_mem_replicate h1]; exact hp.pos
            · exact Q.parts_pos h2
          parts_sum := by
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Q.parts_sum]
            omega }
      have hP_mem : P ∈ (Nat.Partition.restricted m Nat.Prime).filter
          (fun P ↦ k ≤ P.parts.count p) := by
        simp only [P, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
          Multiset.count_add, Multiset.count_replicate_self]
        refine ⟨fun q hq ↦ ?_, Nat.le_add_right k _⟩
        rcases Multiset.mem_add.mp hq with h1 | h2
        · rwa [Multiset.eq_of_mem_replicate h1]
        · exact hQ q h2
      refine ⟨P, hP_mem, Nat.Partition.ext ?_⟩
      dsimp only [P]
      exact add_tsub_cancel_left _ _
  · rw [Finset.card_eq_zero]
    ext P
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro _
    have hrep_le : P.parts.count p * p ≤ P.parts.sum := by
      have hs := multiset_sum_le_of_le
        (Multiset.le_count_iff_replicate_le.mp (le_rfl : P.parts.count p ≤ P.parts.count p))
      rwa [Multiset.sum_replicate, smul_eq_mul] at hs
    rw [P.parts_sum] at hrep_le
    by_contra! hge
    exact hle ((Nat.mul_le_mul_right p hge).trans hrep_le)

/-- Exact recurrence for $\kappa(m)$: for every $m \ge 1$,
$$m \cdot \kappa(m) = \beta(m) + \sum_{i = 1}^{m - 1} \kappa(m - i)\,\beta(i).$$ -/
theorem mul_primePartitionCount_eq_sum {m : ℕ} (hm : 1 ≤ m) :
    m * primePartitionCount m =
      sumDistinctPrimeFactors m +
        ∑ i ∈ Finset.Ico 1 m, primePartitionCount (m - i) * sumDistinctPrimeFactors i := by
  have hIcc : ∑ i ∈ Finset.Icc 1 m, primePartitionCount (m - i) * sumDistinctPrimeFactors i =
      sumDistinctPrimeFactors m +
        ∑ i ∈ Finset.Ico 1 m, primePartitionCount (m - i) * sumDistinctPrimeFactors i := by
    have hsplit : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, primePartitionCount_zero, one_mul]
  rw [← hIcc]
  let S := Nat.Partition.restricted m Nat.Prime
  let Pr := (Finset.Icc 1 m).filter Nat.Prime
  have hpart_sum : ∀ P ∈ S,
      ∑ p ∈ Pr, ∑ k ∈ Finset.Icc 1 m, (if k ≤ P.parts.count p then p else 0) = m := by
    intro P hP
    simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    have hinner : ∀ p ∈ Pr,
        (∑ k ∈ Finset.Icc 1 m, if k ≤ P.parts.count p then p else 0) = P.parts.count p * p := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hcnt_le : P.parts.count p ≤ m := by
        have h1 : P.parts.count p * p ≤ m := by
          have := multiset_sum_le_of_le
            (Multiset.le_count_iff_replicate_le.mp (le_rfl : P.parts.count p ≤ P.parts.count p))
          rwa [Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at this
        nlinarith [hp_prime.two_le]
      have hfilter : (Finset.Icc 1 m).filter (fun k ↦ k ≤ P.parts.count p) =
          Finset.Icc 1 (P.parts.count p) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        smul_eq_mul]
    rw [Finset.sum_congr rfl hinner]
    have hsub : P.parts.toFinset ⊆ Pr := by
      intro p hp
      have hp_mem : p ∈ P.parts := Multiset.mem_toFinset.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(hP p hp_mem).pos, Nat.Partition.le_of_mem_parts hp_mem⟩, hP p hp_mem⟩
    rw [← Finset.sum_subset hsub (fun p _ hp_not ↦ by
      simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hp_not)])]
    simp_rw [← smul_eq_mul]
    rw [← Finset.sum_multiset_count, P.parts_sum]
  have hlhs : m * primePartitionCount m =
      ∑ p ∈ Pr, ∑ k ∈ Finset.Icc 1 m,
        (if k * p ≤ m then primePartitionCount (m - k * p) * p else 0) := by
    calc m * primePartitionCount m
        = ∑ _P ∈ S, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm, primePartitionCount_def]
      _ = ∑ P ∈ S, ∑ p ∈ Pr, ∑ k ∈ Finset.Icc 1 m,
            (if k ≤ P.parts.count p then p else 0) :=
          (Finset.sum_congr rfl hpart_sum).symm
      _ = ∑ p ∈ Pr, ∑ k ∈ Finset.Icc 1 m, ∑ P ∈ S,
            (if k ≤ P.parts.count p then p else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ Pr, ∑ k ∈ Finset.Icc 1 m,
            (if k * p ≤ m then primePartitionCount (m - k * p) * p else 0) := by
          refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          have hcard : (∑ P ∈ S, if k ≤ P.parts.count p then p else 0) =
              (S.filter (fun P ↦ k ≤ P.parts.count p)).card * p := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          rw [hcard, card_primePart_count_ge m p k (Finset.mem_filter.mp hp).2
            (Finset.mem_Icc.mp hk).1]
          split_ifs <;> simp
  rw [hlhs]
  have hfibre : ∀ i ∈ Finset.Icc 1 m,
      primePartitionCount (m - i) * sumDistinctPrimeFactors i =
        ∑ p ∈ Pr, ∑ k ∈ Finset.Icc 1 m,
          if k * p = i then primePartitionCount (m - k * p) * p else 0 := by
    intro i hi
    have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hinner : ∀ p ∈ Pr,
        (∑ k ∈ Finset.Icc 1 m, if k * p = i then primePartitionCount (m - k * p) * p else 0) =
          if p ∈ i.primeFactors then primePartitionCount (m - i) * p else 0 := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      by_cases hmem : p ∈ i.primeFactors
      · rw [ite_eq_left hmem]
        have hdvd : p ∣ i := Nat.dvd_of_mem_primeFactors hmem
        have hk_mem : i / p ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp_prime.pos,
            (Nat.div_le_self i p).trans hi_le⟩
        rw [Finset.sum_eq_single (i / p)]
        · rw [Nat.div_mul_cancel hdvd, ite_eq_left rfl]
        · intro k _ hkne
          rw [ite_eq_right]
          intro hkp
          exact hkne (Nat.eq_div_of_mul_eq_left hp_prime.ne_zero hkp)
        · intro hnot; exact (hnot hk_mem).elim
      · rw [ite_eq_right hmem]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ite_eq_right]
        intro hkp
        exact hmem (Nat.mem_primeFactors.mpr ⟨hp_prime, ⟨k, by rw [← hkp, mul_comm]⟩, by omega⟩)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : Pr.filter (fun p ↦ p ∈ i.primeFactors) = i.primeFactors := by
      ext p
      simp only [Pr, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
      refine ⟨fun h ↦ h.2, fun ⟨hp, hdvd, hi0⟩ ↦ ?_⟩
      exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd (by omega) hdvd).trans hi_le⟩, hp⟩, hp, hdvd, hi0⟩
    rw [hfilt, sumDistinctPrimeFactors_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl hfibre]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hle : k * p ≤ m
  · have hkp_pos : 1 ≤ k * p := by
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp ‹p ∈ Pr›).2.two_le
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp ‹k ∈ Finset.Icc 1 m›).1
      nlinarith
    rw [ite_eq_left hle, Finset.sum_eq_single (k * p)]
    · rw [ite_eq_left rfl]
    · intro i _ hne; rw [ite_eq_right hne.symm]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hkp_pos, hle⟩)).elim
  · rw [ite_eq_right hle]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [ite_eq_right]
    intro hkp
    exact hle (hkp ▸ (Finset.mem_Icc.mp hi).2)

end PrimePartitions

end ArithmeticFunction

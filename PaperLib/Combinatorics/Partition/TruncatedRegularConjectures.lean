module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Mathlib.Data.Int.Interval

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic

/-!
# Truncated Linear Inequality Conjectures for Regular and Distinct Partitions

This module defines canonical partition-counting functions, periodic and polygonal indicator
sequences, and open conjectures of Ballantine and Merca (2023) concerning truncated linear
inequalities for Euler's partition function `p(n)`, the `6`-regular partition function `b_6(n)`,
and the count `Q_2(n)` of partitions into distinct parts avoiding `±2 (mod 6)`. Together with the
open conjectures, this module proves unconditional base-case families, conditional double
inequalities and cross-conjecture implications, and counterexamples refuting two raw strictness
thresholds in favor of their sharp generating-series support bounds under standard Lean axioms.

## Main declarations

- `Nat.Partition.regularCount`, `Nat.Partition.distinctAvoidingTwoModSix`,
  `Nat.Partition.distinctAvoidingTwoModSixCount`: counts of `ℓ`-regular partitions and of
  partitions into distinct parts congruent to `0, 1, 3, 5 (mod 6)`.
- `Nat.Partition.triangularRho`, `Nat.Partition.sixPentagonalIndicator`,
  `Nat.Partition.octagonalSignedIndicator`, `Nat.Partition.oblongRhoIndicator`: the periodic
  weight `ρ_k` and signed polygonal indicator sequences `α_n`, `β_n`, and `γ_n`.
- `Nat.Partition.truncatedOblongPartitionSum`, `Nat.Partition.truncatedTriangularRegularSum`,
  `Nat.Partition.truncatedPentagonalRegularDiff`,
  `Nat.Partition.truncatedSymPentagonalRegularDiff`,
  `Nat.Partition.truncatedPentagonalDistinctDiff`,
  `Nat.Partition.truncatedSymPentagonalDistinctDiff`: truncated convolution sums and differences.
- `Nat.Partition.BallantineMercaEulerConjecture`,
  `Nat.Partition.BallantineMercaEulerModThreeConjecture`,
  `Nat.Partition.BallantineMercaRegularPentagonalConjecture`,
  `Nat.Partition.BallantineMercaRegularSymPentagonalRawConjecture`,
  `Nat.Partition.BallantineMercaRegularSymPentagonalConjecture`,
  `Nat.Partition.BallantineMercaRegularTriangularRawConjecture`,
  `Nat.Partition.BallantineMercaRegularTriangularConjecture`,
  `Nat.Partition.BallantineMercaDistinctPentagonalConjecture`,
  `Nat.Partition.BallantineMercaDistinctSymPentagonalConjecture`: canonical open-conjecture
  predicates (together with the two raw strictness-threshold formulations).
- `Nat.Partition.not_ballantineMercaRegularSymPentagonalRawConjecture`,
  `Nat.Partition.not_ballantineMercaRegularTriangularRawConjecture`,
  `Nat.Partition.ballantineMercaRegularSymPentagonalConjecture_of_pentagonal`,
  `Nat.Partition.ballantineMercaDistinctSymPentagonalConjecture_of_pentagonal`: disproofs of the
  two raw strictness thresholds and conditional implications under standard Lean axioms.

## References

* Cristina Ballantine, Mircea Merca, *$6$-regular partitions: new combinatorial properties,
  congruences, and linear inequalities*, arXiv:2302.01253 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Finset

namespace Nat.Partition

/-! ### 1. Regular Partitions and Distinct Partitions Avoiding `±2 (mod 6)` -/

/-- The number `b_ℓ(n)` of `ℓ`-regular partitions of `n`, i.e., integer partitions of `n` in which
no part is divisible by `ℓ`. -/
def regularCount (ℓ n : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (¬ ℓ ∣ ·))

/-- Definitional expansion of `Nat.Partition.regularCount`. -/
theorem regularCount_def (ℓ n : ℕ) :
    regularCount ℓ n = #(Nat.Partition.restricted n (¬ ℓ ∣ ·)) := by rfl

@[simp, grind =]
theorem regularCount_zero_right (ℓ : ℕ) : regularCount ℓ 0 = 1 := by
  rw [regularCount_def]
  have h : Nat.Partition.restricted 0 (¬ ℓ ∣ ·) = Finset.univ := by
    ext p
    simp [Nat.Partition.restricted]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem regularCount_zero_left (n : ℕ) : regularCount 0 n = Fintype.card n.Partition := by
  rw [regularCount_def]
  have h : Nat.Partition.restricted n (¬ (0 : ℕ) ∣ ·) = Finset.univ := by
    ext p
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      zero_dvd_iff, iff_true]
    exact fun m hm ↦ (p.parts_pos hm).ne'
  rw [h, Finset.card_univ]

/-- By Glaisher's bijection, for `0 < ℓ`, the number of `ℓ`-regular partitions of `n` equals the
number of partitions of `n` in which every part has multiplicity strictly less than `ℓ`. -/
theorem regularCount_eq_card_countRestricted {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) :
    regularCount ℓ n = #(Nat.Partition.countRestricted n ℓ) :=
  Nat.Partition.card_restricted_eq_card_countRestricted n hℓ

/-- The number of `ℓ`-regular partitions of `n` is at most the total number of partitions `p(n)`. -/
theorem regularCount_le_card_partition (ℓ n : ℕ) :
    regularCount ℓ n ≤ Fintype.card n.Partition := by
  rw [regularCount_def, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- When `n < ℓ`, no positive part of a partition of `n` can be divisible by `ℓ`, so every
partition of `n` is `ℓ`-regular. -/
theorem regularCount_eq_card_partition_of_lt {ℓ n : ℕ} (h : n < ℓ) :
    regularCount ℓ n = Fintype.card n.Partition := by
  rw [regularCount_def]
  have h_univ : Nat.Partition.restricted n (¬ ℓ ∣ ·) = Finset.univ := by
    ext p
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro m hm hdvd
    exact Nat.not_lt.mpr (Nat.le_of_dvd (p.parts_pos hm) hdvd)
      (lt_of_le_of_lt (Nat.Partition.le_of_mem_parts hm) h)
  rw [h_univ, Finset.card_univ]

private def allOnes (n : ℕ) : n.Partition :=
  Nat.Partition.ofSums n (Multiset.replicate n 1) (by
    simp only [Multiset.sum_replicate, smul_eq_mul, mul_one])

private lemma allOnes_parts (n : ℕ) : (allOnes n).parts = Multiset.replicate n 1 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Multiset.count_eq_zero.mpr (fun h ↦ lt_irrefl 0 ((allOnes n).parts_pos h)),
      Multiset.count_eq_zero.mpr (fun h ↦ absurd (Multiset.mem_replicate.mp h).2 (by decide))]
  · rw [allOnes, Nat.Partition.count_ofSums_of_ne_zero _ hm]

/-- For `2 ≤ ℓ`, the all-ones partition of `n` is `ℓ`-regular, so `1 ≤ b_ℓ(n)`. -/
theorem one_le_regularCount_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    1 ≤ regularCount ℓ n := by
  rw [regularCount_def, Finset.one_le_card]
  refine ⟨allOnes n, ?_⟩
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    allOnes_parts, Multiset.mem_replicate]
  rintro m ⟨_, rfl⟩ hdvd
  have := Nat.le_of_dvd one_pos hdvd
  omega

private def twoAndOnes {n : ℕ} (hn : 2 ≤ n) : n.Partition :=
  Nat.Partition.ofSums n (2 ::ₘ Multiset.replicate (n - 2) 1) (by
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega)

private lemma two_mem_twoAndOnes {n : ℕ} (hn : 2 ≤ n) :
    2 ∈ (twoAndOnes hn).parts := by
  have hcnt : 0 < (twoAndOnes hn).parts.count 2 := by
    rw [twoAndOnes, Nat.Partition.count_ofSums_of_ne_zero _ (by decide)]
    simp
  exact Multiset.count_pos.mp hcnt

/-- For `3 ≤ ℓ` and `2 ≤ n`, both `(1^n)` and `(2, 1^{n-2})` are distinct `ℓ`-regular partitions
of `n`, giving `2 ≤ b_ℓ(n)`. -/
theorem two_le_regularCount_of_three_le {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : 2 ≤ n) :
    2 ≤ regularCount ℓ n := by
  rw [regularCount_def]
  have h1 : allOnes n ∈ Nat.Partition.restricted n (¬ ℓ ∣ ·) := by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      allOnes_parts, Multiset.mem_replicate]
    rintro m ⟨_, rfl⟩ hdvd
    have := Nat.le_of_dvd one_pos hdvd
    omega
  have h2 : twoAndOnes hn ∈ Nat.Partition.restricted n (¬ ℓ ∣ ·) := by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    intro m hm hdvd
    have hcnt : 0 < (twoAndOnes hn).parts.count m := Multiset.count_pos.mpr hm
    rw [twoAndOnes, Nat.Partition.count_ofSums_of_ne_zero _ ((twoAndOnes hn).parts_pos hm).ne']
      at hcnt
    have hm_mem : m ∈ (2 ::ₘ Multiset.replicate (n - 2) 1 : Multiset ℕ) :=
      Multiset.count_pos.mp hcnt
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hm_mem
    rcases hm_mem with rfl | ⟨_, rfl⟩
    · have := Nat.le_of_dvd (by decide) hdvd
      omega
    · have := Nat.le_of_dvd one_pos hdvd
      omega
  have hne : allOnes n ≠ twoAndOnes hn := by
    intro heq
    have hmem := two_mem_twoAndOnes hn
    rw [← heq, allOnes_parts, Multiset.mem_replicate] at hmem
    omega
  exact Finset.one_lt_card_iff.mpr ⟨allOnes n, twoAndOnes hn, h1, h2, hne⟩

/-- The finite set of partitions of `n` into distinct parts not congruent to `±2 (mod 6)`. -/
def distinctAvoidingTwoModSix (n : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun p ↦ ∀ m ∈ p.parts, m % 6 ≠ 2 ∧ m % 6 ≠ 4

/-- Definitional expansion of `Nat.Partition.distinctAvoidingTwoModSix`. -/
theorem distinctAvoidingTwoModSix_def (n : ℕ) :
    distinctAvoidingTwoModSix n =
      (Nat.Partition.distincts n).filter fun p ↦ ∀ m ∈ p.parts, m % 6 ≠ 2 ∧ m % 6 ≠ 4 := by
  rfl

@[simp, grind =]
theorem mem_distinctAvoidingTwoModSix {n : ℕ} {p : n.Partition} :
    p ∈ distinctAvoidingTwoModSix n ↔
      p ∈ Nat.Partition.distincts n ∧ ∀ m ∈ p.parts, m % 6 ≠ 2 ∧ m % 6 ≠ 4 := by
  rw [distinctAvoidingTwoModSix_def, Finset.mem_filter]

/-- The count `Q_2(n)` of partitions of `n` into distinct parts not congruent to `±2 (mod 6)`. -/
def distinctAvoidingTwoModSixCount (n : ℕ) : ℕ :=
  #(distinctAvoidingTwoModSix n)

/-- Definitional expansion of `Nat.Partition.distinctAvoidingTwoModSixCount`. -/
theorem distinctAvoidingTwoModSixCount_def (n : ℕ) :
    distinctAvoidingTwoModSixCount n = #(distinctAvoidingTwoModSix n) := by rfl

@[simp, grind =]
theorem distinctAvoidingTwoModSixCount_zero : distinctAvoidingTwoModSixCount 0 = 1 := by
  rw [distinctAvoidingTwoModSixCount_def]
  have h : distinctAvoidingTwoModSix 0 = Finset.univ := by
    ext p
    simp [distinctAvoidingTwoModSix_def, Nat.Partition.distincts]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem distinctAvoidingTwoModSixCount_one : distinctAvoidingTwoModSixCount 1 = 1 := by
  rw [distinctAvoidingTwoModSixCount_def]
  have h : distinctAvoidingTwoModSix 1 = Finset.univ := by
    ext p
    simp [distinctAvoidingTwoModSix_def, Nat.Partition.distincts]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem distinctAvoidingTwoModSixCount_two : distinctAvoidingTwoModSixCount 2 = 0 := by
  rw [distinctAvoidingTwoModSixCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_distinctAvoidingTwoModSix] at hp
  rcases hp with ⟨hdist, hmod⟩
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hdist
  have hne : p.parts ≠ 0 := by
    intro h0
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne
  have hm_pos : 0 < m := p.parts_pos hm
  have hm_le : m ≤ 2 := Nat.Partition.le_of_mem_parts hm
  interval_cases m
  · obtain ⟨q, hq⟩ := Multiset.exists_cons_of_mem hm
    have hsum : q.sum = 1 := by
      have := p.parts_sum
      rw [hq, Multiset.sum_cons] at this
      omega
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, Multiset.sum_zero] at hsum
      omega
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hq_ne
    have hr_pos : 0 < r := p.parts_pos (hq ▸ Multiset.mem_cons_of_mem hr)
    have hr_le : r ≤ 1 := hsum ▸ Multiset.le_sum_of_mem hr
    have hr1 : r = 1 := by omega
    rw [hq, Multiset.nodup_cons] at hdist
    exact hdist.1 (hr1 ▸ hr)
  · exact (hmod 2 hm).1 rfl

/-- The count `Q_2(n)` is at most the count of distinct-parts partitions of `n`. -/
theorem distinctAvoidingTwoModSixCount_le_card_distincts (n : ℕ) :
    distinctAvoidingTwoModSixCount n ≤ #(Nat.Partition.distincts n) := by
  rw [distinctAvoidingTwoModSixCount_def, distinctAvoidingTwoModSix_def]
  exact Finset.card_filter_le _ _

/-- The count `Q_2(n)` is at most Euler's partition count `p(n)`. -/
theorem distinctAvoidingTwoModSixCount_le_card_partition (n : ℕ) :
    distinctAvoidingTwoModSixCount n ≤ Fintype.card n.Partition := by
  rw [distinctAvoidingTwoModSixCount_def, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- For `2 ≤ n`, the all-ones partition `(1^n)` has repeated parts and hence does not contribute
to `Q_2(n)`, yielding strict inequality `Q_2(n) < p(n)`. -/
theorem distinctAvoidingTwoModSixCount_lt_card_partition {n : ℕ} (hn : 2 ≤ n) :
    distinctAvoidingTwoModSixCount n < Fintype.card n.Partition := by
  rw [distinctAvoidingTwoModSixCount_def, ← Finset.card_univ]
  refine Finset.card_lt_card ⟨Finset.subset_univ _, ?_⟩
  intro huniv
  have hmem : allOnes n ∈ distinctAvoidingTwoModSix n :=
    huniv (Finset.mem_univ _)
  rw [mem_distinctAvoidingTwoModSix] at hmem
  have hnodup : (allOnes n).parts.Nodup := by
    simpa [Nat.Partition.distincts] using hmem.1
  rw [allOnes_parts] at hnodup
  have hcnt := Multiset.nodup_iff_count_le_one.mp hnodup 1
  rw [Multiset.count_replicate_self] at hcnt
  omega

/-! ### 2. Periodic Weight and Polygonal Signed Indicator Sequences -/

/-- The `3`-periodic sequence `ρ_k` equal to `-2` when `k ≡ 1 (mod 3)` and `1` otherwise. -/
def triangularRho (k : ℤ) : ℤ :=
  if k % 3 = 1 then -2 else 1

/-- Definitional expansion of `Nat.Partition.triangularRho`. -/
theorem triangularRho_def (k : ℤ) :
    triangularRho k = if k % 3 = 1 then -2 else 1 := by rfl

@[simp, grind =]
theorem triangularRho_eq_neg_two_iff {k : ℤ} : triangularRho k = -2 ↔ k % 3 = 1 := by
  rw [triangularRho_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem triangularRho_three_mul (k : ℤ) : triangularRho (3 * k) = 1 := by
  rw [triangularRho_def, Int.mul_emod_right]
  decide

@[simp, grind =]
theorem triangularRho_three_mul_add_one (k : ℤ) : triangularRho (3 * k + 1) = -2 := by
  rw [triangularRho_def]
  have h : (3 * k + 1) % 3 = 1 := by omega
  simp [h]

@[simp, grind =]
theorem triangularRho_three_mul_add_two (k : ℤ) : triangularRho (3 * k + 2) = 1 := by
  rw [triangularRho_def]
  have h : (3 * k + 2) % 3 = 2 := by omega
  simp [h]

@[simp]
theorem triangularRho_zero : triangularRho 0 = 1 := by rfl

@[simp]
theorem triangularRho_one : triangularRho 1 = -2 := by rfl

@[simp]
theorem triangularRho_two : triangularRho 2 = 1 := by rfl

private lemma three_mul_self_sub_one_injective :
    Function.Injective fun m : ℤ ↦ 3 * m * (3 * m - 1) := by
  intro a b (hab : 3 * a * (3 * a - 1) = 3 * b * (3 * b - 1))
  by_contra hne
  have hdiff : ((a - b) : ℤ) * (9 * (a + b) - 3) = (0 : ℤ) := by
    linear_combination hab
  rcases Int.mul_eq_zero.mp hdiff with h0 | h1
  · exact hne (sub_eq_zero.mp h0)
  · omega

/-- The signed sixfold-pentagonal indicator `α_n`, equal to `(-1)^m` if `n = 3m(3m - 1)` for some
`m : ℤ` and `0` otherwise. Since `|m| ≤ |n|` whenever `n = 3m(3m - 1)` and `m ↦ 3m(3m - 1)` is
injective, the finite sum over `[-|n|, |n|]` has at most one nonzero summand. -/
def sixPentagonalIndicator (n : ℤ) : ℤ :=
  ∑ m ∈ Finset.Icc (-|n|) |n|, if n = 3 * m * (3 * m - 1) then (Int.negOnePow m : ℤ) else 0

/-- Definitional expansion of `Nat.Partition.sixPentagonalIndicator`. -/
theorem sixPentagonalIndicator_def (n : ℤ) :
    sixPentagonalIndicator n =
      ∑ m ∈ Finset.Icc (-|n|) |n|,
        if n = 3 * m * (3 * m - 1) then (Int.negOnePow m : ℤ) else 0 := by rfl

@[simp, grind =]
theorem sixPentagonalIndicator_three_mul (m : ℤ) :
    sixPentagonalIndicator (3 * m * (3 * m - 1)) = Int.negOnePow m := by
  rw [sixPentagonalIndicator_def, Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    simp only [ite_eq_right_iff]
    intro heq
    exact absurd (three_mul_self_sub_one_injective heq.symm) hkm
  · intro hm_not
    exfalso
    apply hm_not
    rw [Finset.mem_Icc]
    have hnn : 0 ≤ 3 * m * (3 * m - 1) := by
      rcases le_or_gt m 0 with hm0 | hm0
      · nlinarith
      · nlinarith
    rw [abs_of_nonneg hnn]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rcases lt_or_gt_of_ne hm0 with hneg | hgt <;> constructor <;> nlinarith

/-- If `n` is not of the form `3m(3m - 1)` for any integer `m`, then `α_n = 0`. -/
theorem sixPentagonalIndicator_eq_zero_of_forall_ne {n : ℤ}
    (h : ∀ m : ℤ, n ≠ 3 * m * (3 * m - 1)) :
    sixPentagonalIndicator n = 0 := by
  rw [sixPentagonalIndicator_def]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [h m]

@[simp]
theorem sixPentagonalIndicator_zero : sixPentagonalIndicator 0 = 1 := by
  simpa using sixPentagonalIndicator_three_mul 0

/-- Every nonzero value of `3m(3m - 1)` is at least `6`, so `α_n = 0` for `0 < n < 6`. -/
theorem sixPentagonalIndicator_eq_zero_of_pos_of_lt_six {n : ℤ} (hpos : 0 < n) (hlt : n < 6) :
    sixPentagonalIndicator n = 0 := by
  refine sixPentagonalIndicator_eq_zero_of_forall_ne fun m hm ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · omega
  · rcases lt_or_gt_of_ne hm0 with hneg | hgt <;> nlinarith

private lemma mul_three_mul_sub_two_injective :
    Function.Injective fun m : ℤ ↦ m * (3 * m - 2) := by
  intro a b (hab : a * (3 * a - 2) = b * (3 * b - 2))
  by_contra hne
  have hdiff : ((a - b) : ℤ) * (3 * (a + b) - 2) = (0 : ℤ) := by
    linear_combination hab
  rcases Int.mul_eq_zero.mp hdiff with h0 | h1
  · exact hne (sub_eq_zero.mp h0)
  · omega

/-- The signed generalized-octagonal indicator `β_n`, equal to `(-1)^m` if `n = m(3m - 2)` for
some `m : ℤ` and `0` otherwise. -/
def octagonalSignedIndicator (n : ℤ) : ℤ :=
  ∑ m ∈ Finset.Icc (-|n|) |n|, if n = m * (3 * m - 2) then (Int.negOnePow m : ℤ) else 0

/-- Definitional expansion of `Nat.Partition.octagonalSignedIndicator`. -/
theorem octagonalSignedIndicator_def (n : ℤ) :
    octagonalSignedIndicator n =
      ∑ m ∈ Finset.Icc (-|n|) |n|,
        if n = m * (3 * m - 2) then (Int.negOnePow m : ℤ) else 0 := by rfl

@[simp, grind =]
theorem octagonalSignedIndicator_mul_three_mul_sub_two (m : ℤ) :
    octagonalSignedIndicator (m * (3 * m - 2)) = Int.negOnePow m := by
  rw [octagonalSignedIndicator_def, Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    simp only [ite_eq_right_iff]
    intro heq
    exact absurd (mul_three_mul_sub_two_injective heq.symm) hkm
  · intro hm_not
    exfalso
    apply hm_not
    rw [Finset.mem_Icc]
    have hnn : 0 ≤ m * (3 * m - 2) := by
      rcases le_or_gt m 0 with hm0 | hm0
      · nlinarith
      · nlinarith
    rw [abs_of_nonneg hnn]
    by_cases hm_neg : m ≤ -1
    · constructor <;> nlinarith
    · by_cases hm2 : 2 ≤ m
      · constructor <;> nlinarith
      · interval_cases m <;> simp

/-- If `n` is not a generalized octagonal number `m(3m - 2)`, then `β_n = 0`. -/
theorem octagonalSignedIndicator_eq_zero_of_forall_ne {n : ℤ}
    (h : ∀ m : ℤ, n ≠ m * (3 * m - 2)) :
    octagonalSignedIndicator n = 0 := by
  rw [octagonalSignedIndicator_def]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [h m]

@[simp]
theorem octagonalSignedIndicator_zero : octagonalSignedIndicator 0 = 1 := by
  simpa using octagonalSignedIndicator_mul_three_mul_sub_two 0

@[simp]
theorem octagonalSignedIndicator_one : octagonalSignedIndicator 1 = -1 := by
  simpa using octagonalSignedIndicator_mul_three_mul_sub_two 1

/-- Every value of `β_n` lies in `{-1, 0, 1}`, hence `β_n ≤ 1`. -/
theorem octagonalSignedIndicator_le_one (n : ℤ) : octagonalSignedIndicator n ≤ 1 := by
  by_cases hex : ∃ m : ℤ, n = m * (3 * m - 2)
  · rcases hex with ⟨m, rfl⟩
    rw [octagonalSignedIndicator_mul_three_mul_sub_two]
    rcases Int.units_eq_one_or (Int.negOnePow m) with h1 | h1 <;> simp [h1]
  · push Not at hex
    rw [octagonalSignedIndicator_eq_zero_of_forall_ne hex]
    omega

/-- Since consecutive generalized octagonal numbers start `0, 1, 5, 8, ...`, `β_n = 0` for
`1 < n < 5`. -/
theorem octagonalSignedIndicator_eq_zero_of_gt_one_of_lt_five {n : ℤ} (h1 : 1 < n) (h5 : n < 5) :
    octagonalSignedIndicator n = 0 := by
  refine octagonalSignedIndicator_eq_zero_of_forall_ne fun m hm ↦ ?_
  by_cases hm0 : m ≤ -1
  · nlinarith
  · by_cases hm2 : 2 ≤ m
    · nlinarith
    · interval_cases m <;> omega

private lemma mul_succ_injective : Function.Injective fun m : ℕ ↦ m * (m + 1) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · nlinarith
  · rfl
  · nlinarith

/-- The oblong-number sequence `γ_n`, equal to `ρ_m` when `n = m(m + 1)` for `m : ℕ` and `0`
otherwise. -/
def oblongRhoIndicator (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Iic n, if n = m * (m + 1) then triangularRho m else 0

/-- Definitional expansion of `Nat.Partition.oblongRhoIndicator`. -/
theorem oblongRhoIndicator_def (n : ℕ) :
    oblongRhoIndicator n =
      ∑ m ∈ Finset.Iic n, if n = m * (m + 1) then triangularRho m else 0 := by rfl

@[simp, grind =]
theorem oblongRhoIndicator_mul_succ (m : ℕ) :
    oblongRhoIndicator (m * (m + 1)) = triangularRho m := by
  rw [oblongRhoIndicator_def, Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    simp only [ite_eq_right_iff]
    intro heq
    exact absurd (mul_succ_injective heq.symm) hkm
  · intro hm_not
    exfalso
    apply hm_not
    rw [Finset.mem_Iic]
    nlinarith

/-- If `n` is not an oblong number `m(m + 1)`, then `γ_n = 0`. -/
theorem oblongRhoIndicator_eq_zero_of_forall_ne {n : ℕ} (h : ∀ m : ℕ, n ≠ m * (m + 1)) :
    oblongRhoIndicator n = 0 := by
  rw [oblongRhoIndicator_def]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [h m]

@[simp]
theorem oblongRhoIndicator_zero : oblongRhoIndicator 0 = 1 := by
  simpa using oblongRhoIndicator_mul_succ 0

@[simp]
theorem oblongRhoIndicator_two : oblongRhoIndicator 2 = -2 := by
  simpa using oblongRhoIndicator_mul_succ 1

/-! ### 3. Truncated Convolution Sums and Differences -/

private lemma finset_Iic_succ (m : ℕ) :
    Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
  ext j
  simp only [Finset.mem_Iic, Finset.mem_insert]
  omega

/-- The truncated oblong-shifted partition sum `∑_{j=0}^m ρ_j p(n - j(j + 1))`, with negative
arguments contributing `0`. -/
def truncatedOblongPartitionSum (m n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Iic m,
    if j * (j + 1) ≤ n then
      triangularRho j * (Fintype.card (n - j * (j + 1)).Partition : ℤ)
    else 0

/-- Definitional expansion of `Nat.Partition.truncatedOblongPartitionSum`. -/
theorem truncatedOblongPartitionSum_def (m n : ℕ) :
    truncatedOblongPartitionSum m n =
      ∑ j ∈ Finset.Iic m,
        if j * (j + 1) ≤ n then
          triangularRho j * (Fintype.card (n - j * (j + 1)).Partition : ℤ)
        else 0 := by rfl

@[simp, grind =]
theorem truncatedOblongPartitionSum_zero (n : ℕ) :
    truncatedOblongPartitionSum 0 n = Fintype.card n.Partition := by
  simp [truncatedOblongPartitionSum_def]

/-- Step recurrence extending `truncatedOblongPartitionSum` from `m` to `m + 1`. -/
theorem truncatedOblongPartitionSum_succ (m n : ℕ) :
    truncatedOblongPartitionSum (m + 1) n =
      truncatedOblongPartitionSum m n +
        if (m + 1) * (m + 2) ≤ n then
          triangularRho (m + 1 : ℕ) * (Fintype.card (n - (m + 1) * (m + 2)).Partition : ℤ)
        else 0 := by
  rw [truncatedOblongPartitionSum_def, finset_Iic_succ,
    Finset.sum_insert (by simp), ← truncatedOblongPartitionSum_def, add_comm]

/-- The truncated triangular-shifted `ℓ`-regular partition sum `∑_{j=0}^m ρ_j b_ℓ(n - j(j+1)/2)`,
with negative arguments contributing `0`. -/
def truncatedTriangularRegularSum (ℓ m n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Iic m,
    if j * (j + 1) / 2 ≤ n then
      triangularRho j * (regularCount ℓ (n - j * (j + 1) / 2) : ℤ)
    else 0

/-- Definitional expansion of `Nat.Partition.truncatedTriangularRegularSum`. -/
theorem truncatedTriangularRegularSum_def (ℓ m n : ℕ) :
    truncatedTriangularRegularSum ℓ m n =
      ∑ j ∈ Finset.Iic m,
        if j * (j + 1) / 2 ≤ n then
          triangularRho j * (regularCount ℓ (n - j * (j + 1) / 2) : ℤ)
        else 0 := by rfl

@[simp, grind =]
theorem truncatedTriangularRegularSum_zero (ℓ n : ℕ) :
    truncatedTriangularRegularSum ℓ 0 n = regularCount ℓ n := by
  simp [truncatedTriangularRegularSum_def]

/-- Step recurrence extending `truncatedTriangularRegularSum` from `m` to `m + 1`. -/
theorem truncatedTriangularRegularSum_succ (ℓ m n : ℕ) :
    truncatedTriangularRegularSum ℓ (m + 1) n =
      truncatedTriangularRegularSum ℓ m n +
        if (m + 1) * (m + 2) / 2 ≤ n then
          triangularRho (m + 1 : ℕ) * (regularCount ℓ (n - (m + 1) * (m + 2) / 2) : ℤ)
        else 0 := by
  rw [truncatedTriangularRegularSum_def, finset_Iic_succ,
    Finset.sum_insert (by simp), ← truncatedTriangularRegularSum_def, add_comm]

/-- The asymmetric truncated pentagonal `6`-regular difference
`(-1)^k (α_n - ∑_{j=-(k-1)}^k (-1)^j b_6(n - j(3j - 1)/2))`. -/
def truncatedPentagonalRegularDiff (k n : ℕ) : ℤ :=
  (-1 : ℤ) ^ k *
    (sixPentagonalIndicator n -
      ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
        if pentagonal j ≤ n then
          (Int.negOnePow j : ℤ) * (regularCount 6 (n - pentagonal j) : ℤ)
        else 0)

/-- Definitional expansion of `Nat.Partition.truncatedPentagonalRegularDiff`. -/
theorem truncatedPentagonalRegularDiff_def (k n : ℕ) :
    truncatedPentagonalRegularDiff k n =
      (-1 : ℤ) ^ k *
        (sixPentagonalIndicator n -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            if pentagonal j ≤ n then
              (Int.negOnePow j : ℤ) * (regularCount 6 (n - pentagonal j) : ℤ)
            else 0) := by rfl

/-- For `k ≥ 1`, the symmetric truncated pentagonal `6`-regular difference
`(-1)^{k-1} (α_n - ∑_{j=-k}^k (-1)^j b_6(n - j(3j - 1)/2))`. The exponent `k - 1` uses
`ℕ`-subtraction, so this agrees with the integer exponent `k - 1` for all `k ≥ 1`. -/
def truncatedSymPentagonalRegularDiff (k n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k - 1) *
    (sixPentagonalIndicator n -
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        if pentagonal j ≤ n then
          (Int.negOnePow j : ℤ) * (regularCount 6 (n - pentagonal j) : ℤ)
        else 0)

/-- Definitional expansion of `Nat.Partition.truncatedSymPentagonalRegularDiff`. -/
theorem truncatedSymPentagonalRegularDiff_def (k n : ℕ) :
    truncatedSymPentagonalRegularDiff k n =
      (-1 : ℤ) ^ (k - 1) *
        (sixPentagonalIndicator n -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            if pentagonal j ≤ n then
              (Int.negOnePow j : ℤ) * (regularCount 6 (n - pentagonal j) : ℤ)
            else 0) := by rfl

/-- The asymmetric truncated pentagonal `Q_2`-difference
`(-1)^k (γ_n - ∑_{j=-(k-1)}^k (-1)^j Q_2(n - j(3j - 1)/2))`. -/
def truncatedPentagonalDistinctDiff (k n : ℕ) : ℤ :=
  (-1 : ℤ) ^ k *
    (oblongRhoIndicator n -
      ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
        if pentagonal j ≤ n then
          (Int.negOnePow j : ℤ) * (distinctAvoidingTwoModSixCount (n - pentagonal j) : ℤ)
        else 0)

/-- Definitional expansion of `Nat.Partition.truncatedPentagonalDistinctDiff`. -/
theorem truncatedPentagonalDistinctDiff_def (k n : ℕ) :
    truncatedPentagonalDistinctDiff k n =
      (-1 : ℤ) ^ k *
        (oblongRhoIndicator n -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            if pentagonal j ≤ n then
              (Int.negOnePow j : ℤ) * (distinctAvoidingTwoModSixCount (n - pentagonal j) : ℤ)
            else 0) := by rfl

/-- For `k ≥ 1`, the symmetric truncated pentagonal `Q_2`-difference
`(-1)^{k-1} (γ_n - ∑_{j=-k}^k (-1)^j Q_2(n - j(3j - 1)/2))`. The exponent `k - 1` uses
`ℕ`-subtraction, so this agrees with the integer exponent `k - 1` for all `k ≥ 1`. -/
def truncatedSymPentagonalDistinctDiff (k n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k - 1) *
    (oblongRhoIndicator n -
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        if pentagonal j ≤ n then
          (Int.negOnePow j : ℤ) * (distinctAvoidingTwoModSixCount (n - pentagonal j) : ℤ)
        else 0)

/-- Definitional expansion of `Nat.Partition.truncatedSymPentagonalDistinctDiff`. -/
theorem truncatedSymPentagonalDistinctDiff_def (k n : ℕ) :
    truncatedSymPentagonalDistinctDiff k n =
      (-1 : ℤ) ^ (k - 1) *
        (oblongRhoIndicator n -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            if pentagonal j ≤ n then
              (Int.negOnePow j : ℤ) * (distinctAvoidingTwoModSixCount (n - pentagonal j) : ℤ)
            else 0) := by rfl

/-! ### 4. Open Conjectures of Ballantine and Merca -/

/-- **Ballantine–Merca Euler Partition Conjecture** (2023): for all `n, k ≥ 0`,
(i) `∑_{j=0}^{3k} ρ_j p(n - j(j + 1)) ≥ Q_2(n)`, strictly when `n ≥ (3k + 1)(3k + 2)`; and
(ii) `∑_{j=0}^{3k+1} ρ_j p(n - j(j + 1)) ≤ Q_2(n)`, strictly when `n ≥ (3k + 2)(3k + 3)`. -/
def BallantineMercaEulerConjecture : Prop :=
  ∀ n k : ℕ,
    ((distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum (3 * k) n ∧
      ((3 * k + 1) * (3 * k + 2) ≤ n →
        (distinctAvoidingTwoModSixCount n : ℤ) < truncatedOblongPartitionSum (3 * k) n)) ∧
    (truncatedOblongPartitionSum (3 * k + 1) n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
      ((3 * k + 2) * (3 * k + 3) ≤ n →
        truncatedOblongPartitionSum (3 * k + 1) n < (distinctAvoidingTwoModSixCount n : ℤ)))

theorem ballantineMercaEulerConjecture_def :
    BallantineMercaEulerConjecture =
      ∀ n k : ℕ,
        ((distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum (3 * k) n ∧
          ((3 * k + 1) * (3 * k + 2) ≤ n →
            (distinctAvoidingTwoModSixCount n : ℤ) < truncatedOblongPartitionSum (3 * k) n)) ∧
        (truncatedOblongPartitionSum (3 * k + 1) n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
          ((3 * k + 2) * (3 * k + 3) ≤ n →
            truncatedOblongPartitionSum (3 * k + 1) n <
              (distinctAvoidingTwoModSixCount n : ℤ))) := by rfl

theorem ballantineMercaEulerConjecture_iff :
    BallantineMercaEulerConjecture ↔
      ∀ n k : ℕ,
        ((distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum (3 * k) n ∧
          ((3 * k + 1) * (3 * k + 2) ≤ n →
            (distinctAvoidingTwoModSixCount n : ℤ) < truncatedOblongPartitionSum (3 * k) n)) ∧
        (truncatedOblongPartitionSum (3 * k + 1) n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
          ((3 * k + 2) * (3 * k + 3) ≤ n →
            truncatedOblongPartitionSum (3 * k + 1) n <
              (distinctAvoidingTwoModSixCount n : ℤ))) := by rfl

/-- **Full Modulo-`3` Generating-Series Conjecture for `p(n)` and `Q_2(n)`** (Ballantine–Merca,
2023): for every truncation index `m ≥ 0` and every `n ≥ 0`, `∑_{j=0}^m ρ_j p(n - j(j + 1))` is
at least `Q_2(n)` when `m ≡ 0 (mod 3)` and at most `Q_2(n)` when `m ≢ 0 (mod 3)`, with strict
inequality whenever `n ≥ (m + 1)(m + 2)`. -/
def BallantineMercaEulerModThreeConjecture : Prop :=
  ∀ n m : ℕ,
    (m % 3 = 0 →
      (distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum m n ∧
        ((m + 1) * (m + 2) ≤ n →
          (distinctAvoidingTwoModSixCount n : ℤ) < truncatedOblongPartitionSum m n)) ∧
    (m % 3 ≠ 0 →
      truncatedOblongPartitionSum m n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
        ((m + 1) * (m + 2) ≤ n →
          truncatedOblongPartitionSum m n < (distinctAvoidingTwoModSixCount n : ℤ)))

theorem ballantineMercaEulerModThreeConjecture_def :
    BallantineMercaEulerModThreeConjecture =
      ∀ n m : ℕ,
        (m % 3 = 0 →
          (distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum m n ∧
            ((m + 1) * (m + 2) ≤ n →
              (distinctAvoidingTwoModSixCount n : ℤ) < truncatedOblongPartitionSum m n)) ∧
        (m % 3 ≠ 0 →
          truncatedOblongPartitionSum m n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
            ((m + 1) * (m + 2) ≤ n →
              truncatedOblongPartitionSum m n < (distinctAvoidingTwoModSixCount n : ℤ))) := by rfl

theorem ballantineMercaEulerModThreeConjecture_iff :
    BallantineMercaEulerModThreeConjecture ↔
      ∀ n m : ℕ,
        (m % 3 = 0 →
          (distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum m n ∧
            ((m + 1) * (m + 2) ≤ n →
              (distinctAvoidingTwoModSixCount n : ℤ) < truncatedOblongPartitionSum m n)) ∧
        (m % 3 ≠ 0 →
          truncatedOblongPartitionSum m n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
            ((m + 1) * (m + 2) ≤ n →
              truncatedOblongPartitionSum m n < (distinctAvoidingTwoModSixCount n : ℤ))) := by rfl

/-- **Ballantine–Merca Asymmetric Pentagonal `6`-Regular Conjecture** (2023): for all `n ≥ 0` and
`k > 0`, `(-1)^k (α_n - ∑_{j=-(k-1)}^k (-1)^j b_6(n - j(3j - 1)/2)) ≥ 0`, with strict inequality
whenever `n ≥ k(3k + 1)/2`. -/
def BallantineMercaRegularPentagonalConjecture : Prop :=
  ∀ n k : ℕ, 0 < k →
    0 ≤ truncatedPentagonalRegularDiff k n ∧
      (k * (3 * k + 1) / 2 ≤ n → 0 < truncatedPentagonalRegularDiff k n)

theorem ballantineMercaRegularPentagonalConjecture_def :
    BallantineMercaRegularPentagonalConjecture =
      ∀ n k : ℕ, 0 < k →
        0 ≤ truncatedPentagonalRegularDiff k n ∧
          (k * (3 * k + 1) / 2 ≤ n → 0 < truncatedPentagonalRegularDiff k n) := by rfl

theorem ballantineMercaRegularPentagonalConjecture_iff :
    BallantineMercaRegularPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤ truncatedPentagonalRegularDiff k n ∧
          (k * (3 * k + 1) / 2 ≤ n → 0 < truncatedPentagonalRegularDiff k n) := by rfl

/-- **Raw Symmetric Pentagonal `6`-Regular Statement**: the literal symmetric truncation with
strictness threshold `n ≥ k(3k + 1)/2`, which vanishes at `n = k(3k + 1)/2` (for example at
`k = 1, n = 2`) and is therefore refuted below. -/
def BallantineMercaRegularSymPentagonalRawConjecture : Prop :=
  ∀ n k : ℕ, 0 < k →
    0 ≤ truncatedSymPentagonalRegularDiff k n ∧
      (k * (3 * k + 1) / 2 ≤ n → 0 < truncatedSymPentagonalRegularDiff k n)

theorem ballantineMercaRegularSymPentagonalRawConjecture_def :
    BallantineMercaRegularSymPentagonalRawConjecture =
      ∀ n k : ℕ, 0 < k →
        0 ≤ truncatedSymPentagonalRegularDiff k n ∧
          (k * (3 * k + 1) / 2 ≤ n → 0 < truncatedSymPentagonalRegularDiff k n) := by rfl

theorem ballantineMercaRegularSymPentagonalRawConjecture_iff :
    BallantineMercaRegularSymPentagonalRawConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤ truncatedSymPentagonalRegularDiff k n ∧
          (k * (3 * k + 1) / 2 ≤ n → 0 < truncatedSymPentagonalRegularDiff k n) := by rfl

/-- **Ballantine–Merca Symmetric Pentagonal `6`-Regular Conjecture** (with sharp strictness
threshold `n ≥ (k + 1)(3k + 2)/2` matching the leading omitted pentagonal exponent `ω_{k+1}`):
for all `n ≥ 0` and `k > 0`, `(-1)^{k-1} (α_n - ∑_{j=-k}^k (-1)^j b_6(n - j(3j - 1)/2)) ≥ 0`,
with strict inequality whenever `n ≥ (k + 1)(3k + 2)/2`. -/
def BallantineMercaRegularSymPentagonalConjecture : Prop :=
  ∀ n k : ℕ, 0 < k →
    0 ≤ truncatedSymPentagonalRegularDiff k n ∧
      ((k + 1) * (3 * k + 2) / 2 ≤ n → 0 < truncatedSymPentagonalRegularDiff k n)

theorem ballantineMercaRegularSymPentagonalConjecture_def :
    BallantineMercaRegularSymPentagonalConjecture =
      ∀ n k : ℕ, 0 < k →
        0 ≤ truncatedSymPentagonalRegularDiff k n ∧
          ((k + 1) * (3 * k + 2) / 2 ≤ n → 0 < truncatedSymPentagonalRegularDiff k n) := by rfl

theorem ballantineMercaRegularSymPentagonalConjecture_iff :
    BallantineMercaRegularSymPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤ truncatedSymPentagonalRegularDiff k n ∧
          ((k + 1) * (3 * k + 2) / 2 ≤ n → 0 < truncatedSymPentagonalRegularDiff k n) := by rfl

/-- **Raw Triangular `6`-Regular Statement**: the literal formulation of the triangular
`6`-regular conjecture whose branch `(ii)` uses strictness threshold `n ≥ (3k + 2)(3k + 3)/2`
instead of `(3k + 3)(3k + 4)/2`, refuted at `k = 0, n = 3`. -/
def BallantineMercaRegularTriangularRawConjecture : Prop :=
  ∀ n k : ℕ,
    (octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 (3 * k) n ∧
      ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
        octagonalSignedIndicator n < truncatedTriangularRegularSum 6 (3 * k) n)) ∧
    (truncatedTriangularRegularSum 6 (3 * k + 2) n ≤ octagonalSignedIndicator n ∧
      ((3 * k + 2) * (3 * k + 3) / 2 ≤ n →
        truncatedTriangularRegularSum 6 (3 * k + 2) n < octagonalSignedIndicator n))

theorem ballantineMercaRegularTriangularRawConjecture_def :
    BallantineMercaRegularTriangularRawConjecture =
      ∀ n k : ℕ,
        (octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 (3 * k) n ∧
          ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
            octagonalSignedIndicator n < truncatedTriangularRegularSum 6 (3 * k) n)) ∧
        (truncatedTriangularRegularSum 6 (3 * k + 2) n ≤ octagonalSignedIndicator n ∧
          ((3 * k + 2) * (3 * k + 3) / 2 ≤ n →
            truncatedTriangularRegularSum 6 (3 * k + 2) n < octagonalSignedIndicator n)) := by rfl

theorem ballantineMercaRegularTriangularRawConjecture_iff :
    BallantineMercaRegularTriangularRawConjecture ↔
      ∀ n k : ℕ,
        (octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 (3 * k) n ∧
          ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
            octagonalSignedIndicator n < truncatedTriangularRegularSum 6 (3 * k) n)) ∧
        (truncatedTriangularRegularSum 6 (3 * k + 2) n ≤ octagonalSignedIndicator n ∧
          ((3 * k + 2) * (3 * k + 3) / 2 ≤ n →
            truncatedTriangularRegularSum 6 (3 * k + 2) n < octagonalSignedIndicator n)) := by rfl

/-- **Ballantine–Merca Triangular `6`-Regular Conjecture** (with sharp strictness threshold
`n ≥ (3k + 3)(3k + 4)/2` in `(ii)` matching the generating-series support `(m + 1)(m + 2)/2` at
`m = 3k + 2`): for all `n, k ≥ 0`,
(i) `∑_{j=0}^{3k} ρ_j b_6(n - j(j + 1)/2) ≥ β_n`, strictly when `n ≥ (3k + 1)(3k + 2)/2`; and
(ii) `∑_{j=0}^{3k+2} ρ_j b_6(n - j(j + 1)/2) ≤ β_n`, strictly when `n ≥ (3k + 3)(3k + 4)/2`. -/
def BallantineMercaRegularTriangularConjecture : Prop :=
  ∀ n k : ℕ,
    (octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 (3 * k) n ∧
      ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
        octagonalSignedIndicator n < truncatedTriangularRegularSum 6 (3 * k) n)) ∧
    (truncatedTriangularRegularSum 6 (3 * k + 2) n ≤ octagonalSignedIndicator n ∧
      ((3 * k + 3) * (3 * k + 4) / 2 ≤ n →
        truncatedTriangularRegularSum 6 (3 * k + 2) n < octagonalSignedIndicator n))

theorem ballantineMercaRegularTriangularConjecture_def :
    BallantineMercaRegularTriangularConjecture =
      ∀ n k : ℕ,
        (octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 (3 * k) n ∧
          ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
            octagonalSignedIndicator n < truncatedTriangularRegularSum 6 (3 * k) n)) ∧
        (truncatedTriangularRegularSum 6 (3 * k + 2) n ≤ octagonalSignedIndicator n ∧
          ((3 * k + 3) * (3 * k + 4) / 2 ≤ n →
            truncatedTriangularRegularSum 6 (3 * k + 2) n < octagonalSignedIndicator n)) := by rfl

theorem ballantineMercaRegularTriangularConjecture_iff :
    BallantineMercaRegularTriangularConjecture ↔
      ∀ n k : ℕ,
        (octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 (3 * k) n ∧
          ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
            octagonalSignedIndicator n < truncatedTriangularRegularSum 6 (3 * k) n)) ∧
        (truncatedTriangularRegularSum 6 (3 * k + 2) n ≤ octagonalSignedIndicator n ∧
          ((3 * k + 3) * (3 * k + 4) / 2 ≤ n →
            truncatedTriangularRegularSum 6 (3 * k + 2) n < octagonalSignedIndicator n)) := by rfl

/-- **Ballantine–Merca Asymmetric Pentagonal `Q_2` Conjecture** (2023): for all `n ≥ 0` and
`k > 0`, `(-1)^k (γ_n - ∑_{j=-(k-1)}^k (-1)^j Q_2(n - j(3j - 1)/2)) ≥ 0`. -/
def BallantineMercaDistinctPentagonalConjecture : Prop :=
  ∀ n k : ℕ, 0 < k → 0 ≤ truncatedPentagonalDistinctDiff k n

theorem ballantineMercaDistinctPentagonalConjecture_def :
    BallantineMercaDistinctPentagonalConjecture =
      ∀ n k : ℕ, 0 < k → 0 ≤ truncatedPentagonalDistinctDiff k n := by rfl

theorem ballantineMercaDistinctPentagonalConjecture_iff :
    BallantineMercaDistinctPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k → 0 ≤ truncatedPentagonalDistinctDiff k n := by rfl

/-- **Ballantine–Merca Symmetric Pentagonal `Q_2` Conjecture** (2023): for all `n ≥ 0` and
`k > 0`, `(-1)^{k-1} (γ_n - ∑_{j=-k}^k (-1)^j Q_2(n - j(3j - 1)/2)) ≥ 0`. -/
def BallantineMercaDistinctSymPentagonalConjecture : Prop :=
  ∀ n k : ℕ, 0 < k → 0 ≤ truncatedSymPentagonalDistinctDiff k n

theorem ballantineMercaDistinctSymPentagonalConjecture_def :
    BallantineMercaDistinctSymPentagonalConjecture =
      ∀ n k : ℕ, 0 < k → 0 ≤ truncatedSymPentagonalDistinctDiff k n := by rfl

theorem ballantineMercaDistinctSymPentagonalConjecture_iff :
    BallantineMercaDistinctSymPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k → 0 ≤ truncatedSymPentagonalDistinctDiff k n := by rfl

/-! ### 5. Unconditional Base Cases, Threshold Disproofs, and Conditional Consequences -/

/-- Unconditional `k = 0` weak inequality of `BallantineMercaEulerConjecture` branch `(i)`. -/
theorem distinctAvoidingTwoModSixCount_le_truncatedOblongPartitionSum_zero (n : ℕ) :
    (distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum 0 n := by
  rw [truncatedOblongPartitionSum_zero]
  exact_mod_cast distinctAvoidingTwoModSixCount_le_card_partition n

/-- Unconditional `k = 0` strict inequality of `BallantineMercaEulerConjecture` branch `(i)` for
all `n ≥ 2`. -/
theorem distinctAvoidingTwoModSixCount_lt_truncatedOblongPartitionSum_zero {n : ℕ} (hn : 2 ≤ n) :
    (distinctAvoidingTwoModSixCount n : ℤ) < truncatedOblongPartitionSum 0 n := by
  rw [truncatedOblongPartitionSum_zero]
  exact_mod_cast distinctAvoidingTwoModSixCount_lt_card_partition hn

/-- Unconditional `k = 0` weak inequality of `BallantineMercaRegularTriangularConjecture` branch
`(i)`: `β_n ≤ b_6(n)` for every `n ≥ 0`. -/
theorem octagonalSignedIndicator_le_truncatedTriangularRegularSum_zero (n : ℕ) :
    octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 0 n := by
  rw [truncatedTriangularRegularSum_zero]
  calc octagonalSignedIndicator n
      ≤ 1 := octagonalSignedIndicator_le_one n
    _ ≤ (regularCount 6 n : ℤ) := by
        exact_mod_cast one_le_regularCount_of_two_le (by decide) n

/-- Unconditional `k = 0` strict inequality of `BallantineMercaRegularTriangularConjecture` branch
`(i)`: `β_n < b_6(n)` for every `n ≥ 1`. -/
theorem octagonalSignedIndicator_lt_truncatedTriangularRegularSum_zero {n : ℕ} (hn : 1 ≤ n) :
    octagonalSignedIndicator n < truncatedTriangularRegularSum 6 0 n := by
  rw [truncatedTriangularRegularSum_zero]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, octagonalSignedIndicator_one]
    have h1 : 1 ≤ regularCount 6 1 := one_le_regularCount_of_two_le (by decide) 1
    omega
  · have h2 : 2 ≤ regularCount 6 n := two_le_regularCount_of_three_le (by decide) hn2
    have hβ : octagonalSignedIndicator n ≤ 1 := octagonalSignedIndicator_le_one n
    omega

private lemma pentagonal_neg_one_val : pentagonal (-1 : ℤ) = 2 := by
  rw [pentagonal_def]; decide

private lemma pentagonal_zero_val : pentagonal (0 : ℤ) = 0 := by
  rw [pentagonal_def]; decide

private lemma pentagonal_one_val : pentagonal (1 : ℤ) = 1 := by
  rw [pentagonal_def]; decide

private lemma pentagonal_two_val : pentagonal (2 : ℤ) = 5 := by
  rw [pentagonal_def]; decide

private lemma pentagonal_neg_two_val : pentagonal (-2 : ℤ) = 7 := by
  rw [pentagonal_def]; decide

private lemma card_partition_zero : Fintype.card (Nat.Partition 0) = 1 :=
  Fintype.card_unique

private lemma card_partition_one : Fintype.card (Nat.Partition 1) = 1 :=
  Fintype.card_unique

private lemma filter_pentagonal_le_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {-1, 1} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hl, hu⟩, hk0, hp⟩
    have hl4 : (-4 : ℤ) ≤ k := by omega
    have hu4 : k ≤ 4 := by omega
    interval_cases k <;>
      · rw [pentagonal_def] at hp
        omega
  · rintro (rfl | rfl) <;>
      · rw [pentagonal_def]
        omega

private lemma filter_pentagonal_le_five :
    (Finset.Icc (-((5 : ℕ) : ℤ)) ((5 : ℕ) : ℤ)).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ 5) =
      {-1, 1, 2} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hl, hu⟩, hk0, hp⟩
    have hl5 : (-5 : ℤ) ≤ k := by omega
    have hu5 : k ≤ 5 := by omega
    interval_cases k <;>
      · rw [pentagonal_def] at hp
        omega
  · rintro (rfl | rfl | rfl) <;>
      · rw [pentagonal_def]
        omega

private lemma card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  have h := Nat.Partition.card_partition_eq_sum_neg_negOnePow (n := 2) (by decide)
  rw [filter_pentagonal_le_of_le_four (by decide) (by decide)] at h
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    pentagonal_neg_one_val, pentagonal_one_val, Int.negOnePow_one, Int.negOnePow_neg,
    Units.val_neg, Units.val_one, neg_neg, one_mul, Nat.sub_self,
    show 2 - 1 = 1 from rfl, card_partition_zero, card_partition_one, Nat.cast_one] at h
  omega

private lemma card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  have h := Nat.Partition.card_partition_eq_sum_neg_negOnePow (n := 3) (by decide)
  rw [filter_pentagonal_le_of_le_four (by decide) (by decide)] at h
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    pentagonal_neg_one_val, pentagonal_one_val, Int.negOnePow_one, Int.negOnePow_neg,
    Units.val_neg, Units.val_one, neg_neg, one_mul, show 3 - 2 = 1 from rfl,
    show 3 - 1 = 2 from rfl, card_partition_one, card_partition_two] at h
  omega

private lemma card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  have h := Nat.Partition.card_partition_eq_sum_neg_negOnePow (n := 4) (by decide)
  rw [filter_pentagonal_le_of_le_four (by decide) (by decide)] at h
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    pentagonal_neg_one_val, pentagonal_one_val, Int.negOnePow_one, Int.negOnePow_neg,
    Units.val_neg, Units.val_one, neg_neg, one_mul, show 4 - 2 = 2 from rfl,
    show 4 - 1 = 3 from rfl, card_partition_two, card_partition_three] at h
  omega

private lemma card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  have h := Nat.Partition.card_partition_eq_sum_neg_negOnePow (n := 5) (by decide)
  have hpow2 : Int.negOnePow 2 = 1 := by decide
  rw [filter_pentagonal_le_five] at h
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton,
    pentagonal_neg_one_val, pentagonal_one_val, pentagonal_two_val, Int.negOnePow_one,
    Int.negOnePow_neg, hpow2, Units.val_neg, Units.val_one, neg_neg, one_mul, neg_one_mul,
    Nat.sub_self, show 5 - 2 = 3 from rfl, show 5 - 1 = 4 from rfl,
    card_partition_zero, card_partition_three, card_partition_four] at h
  omega

private lemma regularCount_six_one : regularCount 6 1 = 1 := by
  rw [regularCount_eq_card_partition_of_lt (by decide), card_partition_one]

private lemma regularCount_six_two : regularCount 6 2 = 2 := by
  rw [regularCount_eq_card_partition_of_lt (by decide), card_partition_two]

private lemma regularCount_six_three : regularCount 6 3 = 3 := by
  rw [regularCount_eq_card_partition_of_lt (by decide), card_partition_three]

private lemma regularCount_six_four : regularCount 6 4 = 5 := by
  rw [regularCount_eq_card_partition_of_lt (by decide), card_partition_four]

private lemma regularCount_six_five : regularCount 6 5 = 7 := by
  rw [regularCount_eq_card_partition_of_lt (by decide), card_partition_five]

/-- At `k = 1` and `n = 2 = k(3k + 1)/2`, the symmetric pentagonal `6`-regular difference
evaluates to `0` rather than a positive integer. -/
theorem truncatedSymPentagonalRegularDiff_one_two :
    truncatedSymPentagonalRegularDiff 1 2 = 0 := by
  rw [truncatedSymPentagonalRegularDiff_def]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  have hα : sixPentagonalIndicator ((2 : ℕ) : ℤ) = 0 :=
    sixPentagonalIndicator_eq_zero_of_pos_of_lt_six (by decide) (by decide)
  rw [hIcc, hα]
  simp [pentagonal_neg_one_val, pentagonal_zero_val, pentagonal_one_val,
    regularCount_six_one, regularCount_six_two]

/-- At `k = 1` and `n = 5 = (k + 1)(3k + 2)/2`, the symmetric pentagonal `6`-regular difference
first becomes strictly positive (`7 - 5 - 3 = -1`, negated to `1`). -/
theorem truncatedSymPentagonalRegularDiff_one_five :
    truncatedSymPentagonalRegularDiff 1 5 = 1 := by
  rw [truncatedSymPentagonalRegularDiff_def]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  have hα : sixPentagonalIndicator ((5 : ℕ) : ℤ) = 0 :=
    sixPentagonalIndicator_eq_zero_of_pos_of_lt_six (by decide) (by decide)
  rw [hIcc, hα]
  simp [pentagonal_neg_one_val, pentagonal_zero_val, pentagonal_one_val,
    regularCount_six_three, regularCount_six_four, regularCount_six_five]

/-- Disproof of the raw strictness threshold `n ≥ k(3k + 1)/2` in the symmetric pentagonal
`6`-regular conjecture, witnessed at `k = 1, n = 2`. -/
theorem not_ballantineMercaRegularSymPentagonalRawConjecture :
    ¬ BallantineMercaRegularSymPentagonalRawConjecture := by
  intro h
  have hstrict := (h 2 1 (by decide)).2 (by decide)
  rw [truncatedSymPentagonalRegularDiff_one_two] at hstrict
  exact lt_irrefl 0 hstrict

/-- At `k = 0` (`3k + 2 = 2`) and `n = 3 = (3k + 2)(3k + 3)/2`, the triangular `6`-regular partial
sum `b_6(3) - 2 b_6(2) + b_6(0)` equals `0 = β_3`, so strict inequality fails. -/
theorem truncatedTriangularRegularSum_six_two_three :
    truncatedTriangularRegularSum 6 2 3 = octagonalSignedIndicator 3 := by
  have hβ : octagonalSignedIndicator 3 = 0 :=
    octagonalSignedIndicator_eq_zero_of_gt_one_of_lt_five (by decide) (by decide)
  have hIic : Finset.Iic (2 : ℕ) = {0, 1, 2} := by decide
  rw [hβ, truncatedTriangularRegularSum_def, hIic]
  simp [regularCount_six_two, regularCount_six_three]

/-- Disproof of the raw strictness threshold `n ≥ (3k + 2)(3k + 3)/2` in branch `(ii)` of the
triangular `6`-regular conjecture, witnessed at `k = 0, n = 3`. -/
theorem not_ballantineMercaRegularTriangularRawConjecture :
    ¬ BallantineMercaRegularTriangularRawConjecture := by
  intro h
  have hstrict := (h 3 0).2.2 (by decide)
  rw [truncatedTriangularRegularSum_six_two_three] at hstrict
  exact lt_irrefl _ hstrict

private lemma Icc_neg_insert_succ (k : ℕ) :
    Finset.Icc (-(((k + 1 : ℕ) : ℤ) - 1)) ((k + 1 : ℕ) : ℤ) =
      insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
  ext j
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma notMem_Icc_succ (k : ℕ) :
    ((k : ℤ) + 1) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
  simp only [Finset.mem_Icc]
  omega

private lemma neg_one_pow_succ_add_one {k : ℕ} (hk : 0 < k) :
    (-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [pow_add]

private lemma neg_one_pow_mul_negOnePow_add_one {k : ℕ} (hk : 0 < k) :
    (-1 : ℤ) ^ (k - 1) * (Int.negOnePow ((k : ℤ) + 1) : ℤ) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have heven_int : Even (((r + r + 1 : ℕ) : ℤ) + 1) := by
      refine ⟨(r : ℤ) + 1, ?_⟩
      push_cast
      ring
    rw [Int.negOnePow_even _ heven_int]
    have heven_nat : Even (r + r) := ⟨r, rfl⟩
    simp [heven_nat.neg_one_pow]
  · have hodd_int : Odd (((2 * r + 1 + 1 : ℕ) : ℤ) + 1) := by
      refine ⟨(r : ℤ) + 1, ?_⟩
      push_cast
      ring
    rw [Int.negOnePow_odd _ hodd_int]
    have hodd_nat : Odd (2 * r + 1) := ⟨r, rfl⟩
    simp [hodd_nat.neg_one_pow]

/-- Algebraic decomposition relating the symmetric pentagonal `6`-regular difference at `k` to the
asymmetric difference at `k + 1` plus the single term `b_6(n - ω_{k+1})`. -/
theorem truncatedSymPentagonalRegularDiff_eq_add {k : ℕ} (hk : 0 < k) (n : ℕ) :
    truncatedSymPentagonalRegularDiff k n =
      truncatedPentagonalRegularDiff (k + 1) n +
        if pentagonal ((k : ℤ) + 1) ≤ n then
          (regularCount 6 (n - pentagonal ((k : ℤ) + 1)) : ℤ)
        else 0 := by
  rw [truncatedPentagonalRegularDiff_def, truncatedSymPentagonalRegularDiff_def,
    Icc_neg_insert_succ, Finset.sum_insert (notMem_Icc_succ k), neg_one_pow_succ_add_one hk]
  have hsign := neg_one_pow_mul_negOnePow_add_one hk
  split_ifs with hp
  · linear_combination hsign * (regularCount 6 (n - pentagonal ((k : ℤ) + 1)) : ℤ)
  · ring

/-- Algebraic decomposition relating the symmetric pentagonal `Q_2`-difference at `k` to the
asymmetric difference at `k + 1` plus `Q_2(n - ω_{k+1})`. -/
theorem truncatedSymPentagonalDistinctDiff_eq_add {k : ℕ} (hk : 0 < k) (n : ℕ) :
    truncatedSymPentagonalDistinctDiff k n =
      truncatedPentagonalDistinctDiff (k + 1) n +
        if pentagonal ((k : ℤ) + 1) ≤ n then
          (distinctAvoidingTwoModSixCount (n - pentagonal ((k : ℤ) + 1)) : ℤ)
        else 0 := by
  rw [truncatedPentagonalDistinctDiff_def, truncatedSymPentagonalDistinctDiff_def,
    Icc_neg_insert_succ, Finset.sum_insert (notMem_Icc_succ k), neg_one_pow_succ_add_one hk]
  have hsign := neg_one_pow_mul_negOnePow_add_one hk
  split_ifs with hp
  · linear_combination hsign * (distinctAvoidingTwoModSixCount (n - pentagonal ((k : ℤ) + 1)) : ℤ)
  · ring

/-- The full modulo-`3` generating-series conjecture implies `BallantineMercaEulerConjecture`. -/
theorem ballantineMercaEulerConjecture_of_modThree (h : BallantineMercaEulerModThreeConjecture) :
    BallantineMercaEulerConjecture := by
  rw [ballantineMercaEulerModThreeConjecture_iff] at h
  rw [ballantineMercaEulerConjecture_iff]
  intro n k
  refine ⟨(h n (3 * k)).1 (Nat.mul_mod_right 3 k), (h n (3 * k + 1)).2 (by omega)⟩

/-- Conditional double inequality `p(n) - 2p(n-2) + p(n-6) ≤ Q_2(n) ≤ p(n) - 2p(n-2) + p(n-6) +
p(n-12)` under `BallantineMercaEulerModThreeConjecture`. -/
theorem truncatedOblongPartitionSum_two_le_and_le_three_of_modThree
    (h : BallantineMercaEulerModThreeConjecture) (n : ℕ) :
    truncatedOblongPartitionSum 2 n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
      (distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum 3 n := by
  rw [ballantineMercaEulerModThreeConjecture_iff] at h
  exact ⟨((h n 2).2 (by decide)).1, ((h n 3).1 (by decide)).1⟩

/-- Conditional double inequality `p(n) - 2p(n-2) ≤ Q_2(n) ≤ p(n) - 2p(n-2) + p(n-6) + p(n-12)`
directly from `BallantineMercaEulerConjecture`. -/
theorem truncatedOblongPartitionSum_one_le_and_le_three_of_euler
    (h : BallantineMercaEulerConjecture) (n : ℕ) :
    truncatedOblongPartitionSum 1 n ≤ (distinctAvoidingTwoModSixCount n : ℤ) ∧
      (distinctAvoidingTwoModSixCount n : ℤ) ≤ truncatedOblongPartitionSum 3 n := by
  rw [ballantineMercaEulerConjecture_iff] at h
  exact ⟨(h n 0).2.1, (h n 1).1.1⟩

private lemma pentagonal_nat_add_one (k : ℕ) :
    pentagonal ((k : ℤ) + 1) = (k + 1) * (3 * k + 2) / 2 := by
  have h2p := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  have heven : 2 ∣ (k + 1) * (3 * k + 2) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(2 * r + 1) * (3 * r + 1), by ring⟩
    · exact ⟨(r + 1) * (6 * r + 5), by ring⟩
  obtain ⟨q, hq⟩ := heven
  have hdiv : (k + 1) * (3 * k + 2) / 2 = q := by omega
  rw [hdiv]
  have hq_int : 2 * (q : ℤ) = ((k : ℤ) + 1) * (3 * ((k : ℤ) + 1) - 1) := by
    have hq_cast : (((k + 1) * (3 * k + 2) : ℕ) : ℤ) = ((2 * q : ℕ) : ℤ) :=
      congrArg Nat.cast hq
    push_cast at hq_cast
    linarith
  omega

/-- The asymmetric pentagonal `6`-regular conjecture implies the repaired symmetric pentagonal
`6`-regular conjecture (including strictness for `n ≥ (k + 1)(3k + 2)/2`). -/
theorem ballantineMercaRegularSymPentagonalConjecture_of_pentagonal
    (h : BallantineMercaRegularPentagonalConjecture) :
    BallantineMercaRegularSymPentagonalConjecture := by
  rw [ballantineMercaRegularPentagonalConjecture_iff] at h
  rw [ballantineMercaRegularSymPentagonalConjecture_iff]
  intro n k hk
  have h1 := (h n (k + 1) (Nat.succ_pos k)).1
  have hp := pentagonal_nat_add_one k
  rw [truncatedSymPentagonalRegularDiff_eq_add hk n]
  refine ⟨?_, fun hle ↦ ?_⟩
  · split_ifs
    · have hb : (0 : ℤ) ≤ regularCount 6 (n - pentagonal ((k : ℤ) + 1)) := Nat.cast_nonneg _
      omega
    · omega
  · rw [hp] at *
    simp only [hle, ↓reduceIte]
    have hb : 1 ≤ regularCount 6 (n - (k + 1) * (3 * k + 2) / 2) :=
      one_le_regularCount_of_two_le (by decide) _
    omega

/-- Conditional double inequality `b_6(n) - 2b_6(n-1) + b_6(n-3) ≤ β_n ≤ b_6(n) - 2b_6(n-1) +
b_6(n-3) + b_6(n-6)` from `BallantineMercaRegularTriangularConjecture`. -/
theorem truncatedTriangularRegularSum_two_le_and_le_three
    (h : BallantineMercaRegularTriangularConjecture) (n : ℕ) :
    truncatedTriangularRegularSum 6 2 n ≤ octagonalSignedIndicator n ∧
      octagonalSignedIndicator n ≤ truncatedTriangularRegularSum 6 3 n := by
  rw [ballantineMercaRegularTriangularConjecture_iff] at h
  exact ⟨(h n 0).2.1, (h n 1).1.1⟩

/-- The asymmetric pentagonal `Q_2` conjecture implies the symmetric pentagonal `Q_2` conjecture. -/
theorem ballantineMercaDistinctSymPentagonalConjecture_of_pentagonal
    (h : BallantineMercaDistinctPentagonalConjecture) :
    BallantineMercaDistinctSymPentagonalConjecture := by
  rw [ballantineMercaDistinctPentagonalConjecture_iff] at h
  rw [ballantineMercaDistinctSymPentagonalConjecture_iff]
  intro n k hk
  have h1 := h n (k + 1) (Nat.succ_pos k)
  rw [truncatedSymPentagonalDistinctDiff_eq_add hk n]
  split_ifs
  · have hq : (0 : ℤ) ≤ distinctAvoidingTwoModSixCount (n - pentagonal ((k : ℤ) + 1)) :=
      Nat.cast_nonneg _
    omega
  · omega

end Nat.Partition

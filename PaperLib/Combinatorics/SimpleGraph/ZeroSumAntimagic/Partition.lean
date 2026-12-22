module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Zero-Sum Partitions of Integer Intervals

Constructive Kaplan–Lev–Roditty and Liang–Wong–Zhu zero-sum partitions of discrete integer
intervals `[1, k]` into blocks of prescribed cardinalities `r_i ≥ 2` with block sums divisible by
`k + 1` (for even `k`) or `k` (for odd `k`), together with shifted modulo-`k` partitions of
`[1, k - 1] \ {k / 2}` for even `k ≥ 2`.

Starting from the two-row matrix arrangement of `[1, 2s + 6l]`, the interval `[1, 2s + 6l]` is
partitioned into `l` three-element $A$-sets of sum `2s + 6l + 1`, `s` two-element $B$-sets of sum
`2s + 6l + 1`, and `l` three-element $C$-sets of sum `2(2s + 6l + 1)`. Grouping these elementary
blocks yields general and refined zero-sum partitions over arbitrary `Finset` index sets with
explicit control over exact block sums, embedded two-element $B$-blocks, and placement of the
maximum label `k` in the odd-sum regime.

## Main declarations

- **Two-row matrix & $A$-, $B$-, and $C$-sets**: `Nat.zerosumMatrixEntry`,
  `Nat.zerosumMatrixEntry_def`, `Nat.zerosumMatrixEntry_zero`, `Nat.zerosumMatrixEntry_one`,
  `Nat.zerosumMatrixEntry_zero_add_one`, `Nat.zerosumSetA`, `Nat.zerosumSetB`, `Nat.zerosumSetC`,
  `Nat.zerosumSetA_subset_Icc`, `Nat.zerosumSetB_subset_Icc`, `Nat.zerosumSetC_subset_Icc`,
  `Nat.card_zerosumSetA`, `Nat.sum_zerosumSetA`, `Nat.card_zerosumSetB`, `Nat.sum_zerosumSetB`,
  `Nat.card_zerosumSetC`, `Nat.sum_zerosumSetC`, `Nat.zerosumBlock`,
  `Nat.zerosumBlock_of_le_left`, `Nat.zerosumBlock_of_mem_B`, `Nat.zerosumBlock_of_mem_C`,
  `Nat.biUnion_zerosumBlock`, `Nat.pairwiseDisjoint_zerosumBlock`.
- **Elementary block partition**: `Nat.exists_zerosum_block_partition`.
- **Zero-sum modulus & general/refined partitions**: `Nat.zerosumModulus`,
  `Nat.zerosumModulus_of_even`, `Nat.zerosumModulus_of_odd`,
  `Nat.even_card_filter_odd_of_even_sum`, `Nat.exists_even_zerosum_partition_of_subset`,
  `Nat.exists_even_zerosum_partition_finset`, `Nat.exists_even_zerosum_partition_with_setC`,
  `Nat.exists_even_zerosum_partition_with_setA_setC`, `Nat.exists_odd_zerosum_partition_with_max`,
  `Nat.exists_zerosum_partition_finset`, `Nat.exists_zerosum_partition`,
  `Nat.exists_even_mod_self_zerosum_partition`.
- **Concrete witnesses & hypothesis sharpness**: `Nat.zerosumSetA_five_two`,
  `Nat.zerosumSetB_five_two`, `Nat.zerosumSetC_five_two`, `Nat.biUnion_zerosumBlock_five_two`,
  `Nat.not_exists_zerosum_partition_one_three`.

## References

* Johnny Sierra, Daphne Der-Fen Liu, Jessica Toy, *Antimagic Labelings of Forests*,
  arXiv:2307.16836 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Two-Row Matrix and Elementary $A$-, $B$-, and $C$-Blocks -/

/-- Entry `(row, i)` of the two-row zero-sum matrix on `[1, k]`, with `i` in row `0` and
`k - i + 1` in row `1`. -/
def zerosumMatrixEntry (k : ℕ) (row : Fin 2) (i : ℕ) : ℕ :=
  match row with
  | 0 => i
  | 1 => k - i + 1

/-- Definitional unfolding of `Nat.zerosumMatrixEntry`. -/
lemma zerosumMatrixEntry_def (k : ℕ) (row : Fin 2) (i : ℕ) :
    zerosumMatrixEntry k row i =
      match row with
      | 0 => i
      | 1 => k - i + 1 := rfl

/-- Row `0` of `Nat.zerosumMatrixEntry` lists column indices `i` in increasing order. -/
@[simp, grind =]
lemma zerosumMatrixEntry_zero (k i : ℕ) : zerosumMatrixEntry k 0 i = i := rfl

/-- Row `1` of `Nat.zerosumMatrixEntry` lists `k - i + 1` in decreasing order. -/
@[simp, grind =]
lemma zerosumMatrixEntry_one (k i : ℕ) : zerosumMatrixEntry k 1 i = k - i + 1 := rfl

/-- Each column `i ≤ k` of the two-row zero-sum matrix sums to `k + 1`. -/
theorem zerosumMatrixEntry_zero_add_one {k i : ℕ} (hi : i ≤ k) :
    zerosumMatrixEntry k 0 i + zerosumMatrixEntry k 1 i = k + 1 := by
  simp only [zerosumMatrixEntry_zero, zerosumMatrixEntry_one]
  omega

/-- The `i`-th elementary $A$-set `{i, l + s + i, 2s + 6l - (l + s + 2i) + 1}` in `[1, 2s + 6l]`. -/
def zerosumSetA (s l i : ℕ) : Finset ℕ :=
  {i, l + s + i, 2 * s + 6 * l - (l + s + 2 * i) + 1}

/-- Definitional unfolding of `Nat.zerosumSetA`. -/
lemma zerosumSetA_def (s l i : ℕ) :
    zerosumSetA s l i = {i, l + s + i, 2 * s + 6 * l - (l + s + 2 * i) + 1} := rfl

/-- The `i`-th elementary $B$-set `{l + i, 2s + 6l - l - i + 1}` in `[1, 2s + 6l]`. -/
def zerosumSetB (s l i : ℕ) : Finset ℕ :=
  {l + i, 2 * s + 6 * l - l - i + 1}

/-- Definitional unfolding of `Nat.zerosumSetB`. -/
lemma zerosumSetB_def (s l i : ℕ) :
    zerosumSetB s l i = {l + i, 2 * s + 6 * l - l - i + 1} := rfl

/-- The `i`-th elementary $C$-set
`{2s + 6l - i + 1, s + 3l + 1 - i, 2s + 6l - (s + 3l + 1 - 2i) + 1}` in `[1, 2s + 6l]`. -/
def zerosumSetC (s l i : ℕ) : Finset ℕ :=
  {2 * s + 6 * l - i + 1, s + 3 * l + 1 - i, 2 * s + 6 * l - (s + 3 * l + 1 - 2 * i) + 1}

/-- Definitional unfolding of `Nat.zerosumSetC`. -/
lemma zerosumSetC_def (s l i : ℕ) :
    zerosumSetC s l i =
      {2 * s + 6 * l - i + 1, s + 3 * l + 1 - i,
        2 * s + 6 * l - (s + 3 * l + 1 - 2 * i) + 1} := rfl

private lemma card_and_sum_pair {a b : ℕ} (hab : a ≠ b) :
    ({a, b} : Finset ℕ).card = 2 ∧ ∑ x ∈ ({a, b} : Finset ℕ), x = a + b := by
  have hab' : a ∉ ({b} : Finset ℕ) := by simp [hab]
  exact ⟨by simp [hab'], by simp [hab']⟩

private lemma card_and_sum_triple {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).card = 3 ∧ ∑ x ∈ ({a, b, c} : Finset ℕ), x = a + b + c := by
  have ha : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset ℕ) := by simp [hbc]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]
  · rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, add_assoc]

/-- For `1 ≤ i ≤ l`, `zerosumSetA s l i` is contained in `[1, 2s + 6l]`. -/
lemma zerosumSetA_subset_Icc {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    zerosumSetA s l i ⊆ Finset.Icc 1 (2 * s + 6 * l) := by
  intro x hx
  simp only [zerosumSetA, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
  omega

/-- For `1 ≤ i ≤ s`, `zerosumSetB s l i` is contained in `[1, 2s + 6l]`. -/
lemma zerosumSetB_subset_Icc {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ s) :
    zerosumSetB s l i ⊆ Finset.Icc 1 (2 * s + 6 * l) := by
  intro x hx
  simp only [zerosumSetB, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
  omega

/-- For `1 ≤ i ≤ l`, `zerosumSetC s l i` is contained in `[1, 2s + 6l]`. -/
lemma zerosumSetC_subset_Icc {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    zerosumSetC s l i ⊆ Finset.Icc 1 (2 * s + 6 * l) := by
  intro x hx
  simp only [zerosumSetC, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
  omega

/-- For `1 ≤ i ≤ l`, `zerosumSetA s l i` has cardinality `3`. -/
theorem card_zerosumSetA {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    (zerosumSetA s l i).card = 3 :=
  (card_and_sum_triple (by omega) (by omega) (by omega)).1

/-- For `1 ≤ i ≤ l`, the elements of `zerosumSetA s l i` sum to `2s + 6l + 1`. -/
theorem sum_zerosumSetA {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    ∑ a ∈ zerosumSetA s l i, a = 2 * s + 6 * l + 1 := by
  rw [zerosumSetA, (card_and_sum_triple (by omega) (by omega) (by omega)).2]
  omega

/-- For `i ≤ s`, `zerosumSetB s l i` has cardinality `2`. -/
theorem card_zerosumSetB {s l i : ℕ} (hi : i ≤ s) :
    (zerosumSetB s l i).card = 2 :=
  (card_and_sum_pair (by omega)).1

/-- For `i ≤ s`, the elements of `zerosumSetB s l i` sum to `2s + 6l + 1`. -/
theorem sum_zerosumSetB {s l i : ℕ} (hi : i ≤ s) :
    ∑ a ∈ zerosumSetB s l i, a = 2 * s + 6 * l + 1 := by
  rw [zerosumSetB, (card_and_sum_pair (by omega)).2]
  omega

/-- For `1 ≤ i ≤ l`, `zerosumSetC s l i` has cardinality `3`. -/
theorem card_zerosumSetC {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    (zerosumSetC s l i).card = 3 :=
  (card_and_sum_triple (by omega) (by omega) (by omega)).1

/-- For `1 ≤ i ≤ l`, the elements of `zerosumSetC s l i` sum to `2(2s + 6l + 1)`. -/
theorem sum_zerosumSetC {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    ∑ a ∈ zerosumSetC s l i, a = 2 * (2 * s + 6 * l + 1) := by
  rw [zerosumSetC, (card_and_sum_triple (by omega) (by omega) (by omega)).2]
  omega

/-- Combined family `Q_1, ..., Q_{s + 2l}` of elementary zero-sum blocks on `[1, 2s + 6l]`,
enumerating the `l` $A$-sets on `[1, l]`, the `s` $B$-sets on `[l + 1, s + l]`, and the `l`
$C$-sets on `[s + l + 1, s + 2l]`. -/
def zerosumBlock (s l i : ℕ) : Finset ℕ :=
  if 1 ≤ i ∧ i ≤ l then zerosumSetA s l i
  else if l + 1 ≤ i ∧ i ≤ s + l then zerosumSetB s l (i - l)
  else if s + l + 1 ≤ i ∧ i ≤ s + 2 * l then zerosumSetC s l (i - (s + l))
  else ∅

/-- Definitional unfolding of `Nat.zerosumBlock`. -/
lemma zerosumBlock_def (s l i : ℕ) :
    zerosumBlock s l i =
      if 1 ≤ i ∧ i ≤ l then zerosumSetA s l i
      else if l + 1 ≤ i ∧ i ≤ s + l then zerosumSetB s l (i - l)
      else if s + l + 1 ≤ i ∧ i ≤ s + 2 * l then zerosumSetC s l (i - (s + l))
      else ∅ := rfl

/-- On `1 ≤ i ≤ l`, `zerosumBlock s l i` is the `i`-th $A$-set `zerosumSetA s l i`. -/
lemma zerosumBlock_of_le_left {s l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    zerosumBlock s l i = zerosumSetA s l i :=
  ite_eq_left ⟨hi₁, hi₂⟩

/-- On `l + 1 ≤ i ≤ s + l`, `zerosumBlock s l i` is `zerosumSetB s l (i - l)`. -/
lemma zerosumBlock_of_mem_B {s l i : ℕ} (hi₁ : l + 1 ≤ i) (hi₂ : i ≤ s + l) :
    zerosumBlock s l i = zerosumSetB s l (i - l) := by
  rw [zerosumBlock, ite_eq_right (by omega), ite_eq_left ⟨hi₁, hi₂⟩]

/-- On `s + l + 1 ≤ i ≤ s + 2l`, `zerosumBlock s l i` is `zerosumSetC s l (i - (s + l))`. -/
lemma zerosumBlock_of_mem_C {s l i : ℕ} (hi₁ : s + l + 1 ≤ i) (hi₂ : i ≤ s + 2 * l) :
    zerosumBlock s l i = zerosumSetC s l (i - (s + l)) := by
  rw [zerosumBlock, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hi₁, hi₂⟩]

/-- The `s + 2l` blocks `zerosumBlock s l i` for `i ∈ [1, s + 2l]` cover `[1, 2s + 6l]`. -/
theorem biUnion_zerosumBlock (s l : ℕ) :
    (Finset.Icc 1 (s + 2 * l)).biUnion (zerosumBlock s l) = Finset.Icc 1 (2 * s + 6 * l) := by
  apply Finset.Subset.antisymm
  · intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    rw [Finset.mem_Icc] at hi
    by_cases hA : i ≤ l
    · rw [zerosumBlock_of_le_left hi.1 hA] at hxi
      exact zerosumSetA_subset_Icc hi.1 hA hxi
    · by_cases hB : i ≤ s + l
      · rw [zerosumBlock_of_mem_B (by omega) hB] at hxi
        exact zerosumSetB_subset_Icc (by omega) (by omega) hxi
      · rw [zerosumBlock_of_mem_C (by omega) hi.2] at hxi
        exact zerosumSetC_subset_Icc (by omega) (by omega) hxi
  · intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_biUnion]
    by_cases h1 : x ≤ l
    · refine ⟨x, Finset.mem_Icc.mpr ⟨hx.1, by omega⟩, ?_⟩
      rw [zerosumBlock_of_le_left hx.1 h1, zerosumSetA]
      simp
    · by_cases h2 : x ≤ l + s
      · refine ⟨x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [zerosumBlock_of_mem_B (by omega) (by omega), zerosumSetB]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · by_cases h3 : x ≤ s + 2 * l
        · refine ⟨x - (l + s), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [zerosumBlock_of_le_left (by omega) (by omega), zerosumSetA]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · by_cases h4 : x ≤ s + 3 * l
          · let j := s + 3 * l + 1 - x
            refine ⟨s + l + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [zerosumBlock_of_mem_C (by omega) (by omega),
              show s + l + j - (s + l) = j by omega, zerosumSetC]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          · by_cases h5 : x ≤ s + 5 * l
            · rcases Nat.even_or_odd (x - (s + 3 * l)) with ⟨j, hj⟩ | ⟨q, hq⟩
              · refine ⟨s + l + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
                rw [zerosumBlock_of_mem_C (by omega) (by omega),
                  show s + l + j - (s + l) = j by omega, zerosumSetC]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                omega
              · let j := l - q
                refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
                rw [zerosumBlock_of_le_left (by omega) (by omega), zerosumSetA]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                omega
            · by_cases h6 : x ≤ 2 * s + 5 * l
              · let j := 2 * s + 5 * l + 1 - x
                refine ⟨l + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
                rw [zerosumBlock_of_mem_B (by omega) (by omega),
                  show l + j - l = j by omega, zerosumSetB]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                omega
              · let j := 2 * s + 6 * l + 1 - x
                refine ⟨s + l + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
                rw [zerosumBlock_of_mem_C (by omega) (by omega),
                  show s + l + j - (s + l) = j by omega, zerosumSetC]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                omega

private lemma pairwiseDisjoint_of_card_biUnion_eq {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} (h : (s.biUnion t).card = ∑ i ∈ s, (t i).card) :
    (s : Set ι).PairwiseDisjoint t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha] at h
    have hle : (s.biUnion t).card ≤ ∑ i ∈ s, (t i).card := Finset.card_biUnion_le
    have hu := Finset.card_union_add_card_inter (t a) (s.biUnion t)
    have hinter : (t a ∩ s.biUnion t).card = 0 := by omega
    have hdisj : Disjoint (t a) (s.biUnion t) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
    have hcard_s : (s.biUnion t).card = ∑ i ∈ s, (t i).card := by omega
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem ha]
    exact ⟨ih hcard_s, fun b hb ↦ hdisj.mono_right (Finset.subset_biUnion_of_mem t hb)⟩

private lemma Icc_split_three (s l : ℕ) :
    Disjoint (Finset.Icc 1 l) (Finset.Icc (l + 1) (s + l)) ∧
    Disjoint (Finset.Icc 1 l ∪ Finset.Icc (l + 1) (s + l))
      (Finset.Icc (s + l + 1) (s + 2 * l)) ∧
    Finset.Icc 1 l ∪ Finset.Icc (l + 1) (s + l) ∪ Finset.Icc (s + l + 1) (s + 2 * l) =
      Finset.Icc 1 (s + 2 * l) := by
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx₁ hx₂
    simp only [Finset.mem_Icc] at hx₁ hx₂
    omega
  · intro x hx₁ hx₂
    simp only [Finset.mem_union, Finset.mem_Icc] at hx₁ hx₂
    omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega

private lemma sum_card_zerosumBlock (s l : ℕ) :
    ∑ i ∈ Finset.Icc 1 (s + 2 * l), (zerosumBlock s l i).card = 2 * s + 6 * l := by
  obtain ⟨hd₁, hd₂, hunion⟩ := Icc_split_three s l
  rw [← hunion, Finset.sum_union hd₂, Finset.sum_union hd₁]
  have hA : ∑ i ∈ Finset.Icc 1 l, (zerosumBlock s l i).card = 3 * l := by
    have hcongr : ∑ i ∈ Finset.Icc 1 l, (zerosumBlock s l i).card =
        ∑ _i ∈ Finset.Icc 1 l, 3 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [zerosumBlock_of_le_left hi.1 hi.2, card_zerosumSetA hi.1 hi.2]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]
    omega
  have hB : ∑ i ∈ Finset.Icc (l + 1) (s + l), (zerosumBlock s l i).card = 2 * s := by
    have hcongr : ∑ i ∈ Finset.Icc (l + 1) (s + l), (zerosumBlock s l i).card =
        ∑ _i ∈ Finset.Icc (l + 1) (s + l), 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [zerosumBlock_of_mem_B hi.1 hi.2, card_zerosumSetB (by omega)]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]
    omega
  have hC : ∑ i ∈ Finset.Icc (s + l + 1) (s + 2 * l), (zerosumBlock s l i).card = 3 * l := by
    have hcongr : ∑ i ∈ Finset.Icc (s + l + 1) (s + 2 * l), (zerosumBlock s l i).card =
        ∑ _i ∈ Finset.Icc (s + l + 1) (s + 2 * l), 3 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [zerosumBlock_of_mem_C hi.1 hi.2, card_zerosumSetC (by omega) (by omega)]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]
    omega
  omega

/-- The elementary zero-sum blocks `zerosumBlock s l i` are pairwise disjoint across
`i ∈ [1, s + 2l]`. -/
theorem pairwiseDisjoint_zerosumBlock (s l : ℕ) :
    (Set.Icc 1 (s + 2 * l)).PairwiseDisjoint (zerosumBlock s l) := by
  rw [← Finset.coe_Icc]
  apply pairwiseDisjoint_of_card_biUnion_eq
  rw [biUnion_zerosumBlock, Nat.card_Icc, sum_card_zerosumBlock]
  omega

/-! ### 2. Elementary `[1, 2s + 6l]` Block Partition Theorem -/

/-- For any `s, l : ℕ`, the interval `[1, 2s + 6l]` admits a partition into `s + 2l` pairwise
disjoint blocks `Q_1, ..., Q_{s + 2l}` consisting of `l` three-element blocks of sum
`2s + 6l + 1`, `s` two-element blocks of sum `2s + 6l + 1`, and `l` three-element blocks of sum
`2(2s + 6l + 1)`. -/
theorem exists_zerosum_block_partition (s l : ℕ) :
    ∃ Q : ℕ → Finset ℕ,
      (Set.Icc 1 (s + 2 * l)).PairwiseDisjoint Q ∧
      (Finset.Icc 1 (s + 2 * l)).biUnion Q = Finset.Icc 1 (2 * s + 6 * l) ∧
      (∀ i ∈ Set.Icc 1 l, (Q i).card = 3 ∧ ∑ a ∈ Q i, a = 2 * s + 6 * l + 1) ∧
      (∀ i ∈ Set.Icc (1 + l) (s + l), (Q i).card = 2 ∧ ∑ a ∈ Q i, a = 2 * s + 6 * l + 1) ∧
      (∀ i ∈ Set.Icc (s + l + 1) (s + 2 * l),
        (Q i).card = 3 ∧ ∑ a ∈ Q i, a = 2 * (2 * s + 6 * l + 1)) := by
  refine ⟨zerosumBlock s l, pairwiseDisjoint_zerosumBlock s l, biUnion_zerosumBlock s l,
    ?_, ?_, ?_⟩
  · rintro i ⟨hi₁, hi₂⟩
    rw [zerosumBlock_of_le_left hi₁ hi₂]
    exact ⟨card_zerosumSetA hi₁ hi₂, sum_zerosumSetA hi₁ hi₂⟩
  · rintro i ⟨hi₁, hi₂⟩
    rw [zerosumBlock_of_mem_B (by omega) hi₂]
    exact ⟨card_zerosumSetB (by omega), sum_zerosumSetB (by omega)⟩
  · rintro i ⟨hi₁, hi₂⟩
    rw [zerosumBlock_of_mem_C hi₁ hi₂]
    exact ⟨card_zerosumSetC (by omega) (by omega), sum_zerosumSetC (by omega) (by omega)⟩

/-! ### 3. Zero-Sum Modulus and General / Refined Partition Theorems -/

/-- The Kaplan–Lev–Roditty zero-sum modulus `k'`, equal to `k + 1` when `k` is even and `k` when
`k` is odd. -/
def zerosumModulus (k : ℕ) : ℕ :=
  if Even k then k + 1 else k

/-- Definitional unfolding of `Nat.zerosumModulus`. -/
lemma zerosumModulus_def (k : ℕ) :
    zerosumModulus k = if Even k then k + 1 else k := rfl

/-- For even `k`, `zerosumModulus k = k + 1`. -/
@[simp, grind =]
lemma zerosumModulus_of_even {k : ℕ} (hk : Even k) : zerosumModulus k = k + 1 :=
  ite_eq_left hk

/-- For odd `k`, `zerosumModulus k = k`. -/
@[simp, grind =]
lemma zerosumModulus_of_odd {k : ℕ} (hk : Odd k) : zerosumModulus k = k :=
  ite_eq_right (Nat.not_even_iff_odd.mpr hk)

/-- Whenever `∑ i ∈ I, r i` is even, the number of indices `i ∈ I` with `Odd (r i)` is even. -/
theorem even_card_filter_odd_of_even_sum {ι : Type*} (I : Finset ι) (r : ι → ℕ)
    (heven : Even (∑ i ∈ I, r i)) :
    Even (I.filter (fun i ↦ Odd (r i))).card := by
  have hmod : ∑ i ∈ I, r i % 2 = (I.filter (fun i ↦ Odd (r i))).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ho : Odd (r i)
    · rw [ite_eq_left ho, Nat.odd_iff.mp ho]
    · rw [ite_eq_right ho, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
  rw [Nat.even_iff, ← hmod, ← Finset.sum_nat_mod, Nat.even_iff.mp heven]

private lemma exists_finset_partition_Icc {ι : Type*} (I : Finset ι) (f : ι → ℕ) (offset : ℕ) :
    ∃ J : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint J ∧
      I.biUnion J = Finset.Icc (offset + 1) (offset + ∑ i ∈ I, f i) ∧
      (∀ i ∉ I, J i = ∅) ∧
      ∀ i ∈ I, (J i).card = f i := by
  classical
  induction I using Finset.induction_on generalizing offset with
  | empty =>
    refine ⟨fun _ ↦ ∅, by simp, ?_, by simp, by simp⟩
    simp
  | insert a s ha ih =>
    obtain ⟨J', hpd', hbi', hout', hcard'⟩ := ih (offset + f a)
    let Ja := Finset.Icc (offset + 1) (offset + f a)
    let J := Function.update J' a Ja
    have hdisj_Ja : Disjoint Ja (Finset.Icc (offset + f a + 1) (offset + f a + ∑ i ∈ s, f i)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Ja, Finset.mem_Icc] at hx₁ hx₂
      omega
    have hbi_eq : s.biUnion J = s.biUnion J' := by
      refine Finset.biUnion_congr rfl fun b hb ↦ ?_
      exact Function.update_of_ne (ne_of_mem_of_not_mem hb ha) Ja J'
    refine ⟨J, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem ha]
      refine ⟨?_, fun b hb ↦ ?_⟩
      · intro x hx y hy hxy
        dsimp only [Function.onFun, J]
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hx ha),
          Function.update_of_ne (ne_of_mem_of_not_mem hy ha)]
        exact hpd' hx hy hxy
      · dsimp only [J]
        rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]
        exact hdisj_Ja.mono_right (hbi' ▸ Finset.subset_biUnion_of_mem J' hb)
    · rw [Finset.biUnion_insert, hbi_eq, hbi', Finset.sum_insert ha]
      dsimp only [J]
      rw [Function.update_self]
      ext x
      simp only [Ja, Finset.mem_union, Finset.mem_Icc]
      omega
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      simpa [J, hi.1] using hout' i hi.2
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [J, Ja, Function.update_self, Nat.card_Icc]
        omega
      · simpa [J, ne_of_mem_of_not_mem his ha] using hcard' i his

private lemma union_three_interval_partitions {ι : Type*} {I : Finset ι} {s l : ℕ}
    {JA JB JC : ι → Finset ℕ}
    (hJA_pd : (I : Set ι).PairwiseDisjoint JA) (hJA_bi : I.biUnion JA = Finset.Icc 1 l)
    (hJB_pd : (I : Set ι).PairwiseDisjoint JB) (hJB_bi : I.biUnion JB = Finset.Icc (l + 1) (s + l))
    (hJC_pd : (I : Set ι).PairwiseDisjoint JC)
    (hJC_bi : I.biUnion JC = Finset.Icc (s + l + 1) (s + 2 * l)) :
    (∀ i ∈ I, JA i ∪ JB i ∪ JC i ⊆ Finset.Icc 1 (s + 2 * l)) ∧
    (I : Set ι).PairwiseDisjoint (fun i ↦ JA i ∪ JB i ∪ JC i) ∧
    I.biUnion (fun i ↦ JA i ∪ JB i ∪ JC i) = Finset.Icc 1 (s + 2 * l) := by
  obtain ⟨hd_AB, hd_ABC, hunion_Icc⟩ := Icc_split_three s l
  have hJA_sub : ∀ i ∈ I, JA i ⊆ Finset.Icc 1 l := fun i hi ↦
    hJA_bi ▸ Finset.subset_biUnion_of_mem JA hi
  have hJB_sub : ∀ i ∈ I, JB i ⊆ Finset.Icc (l + 1) (s + l) := fun i hi ↦
    hJB_bi ▸ Finset.subset_biUnion_of_mem JB hi
  have hJC_sub : ∀ i ∈ I, JC i ⊆ Finset.Icc (s + l + 1) (s + 2 * l) := fun i hi ↦
    hJC_bi ▸ Finset.subset_biUnion_of_mem JC hi
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [← hunion_Icc]
    exact Finset.union_subset_union (Finset.union_subset_union (hJA_sub i hi) (hJB_sub i hi))
      (hJC_sub i hi)
  · intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hAB_disj : ∀ a ∈ JA i₁, a ∉ JB i₂ := fun a ha hb ↦
      Finset.disjoint_left.mp hd_AB (hJA_sub i₁ hi₁ ha) (hJB_sub i₂ hi₂ hb)
    have hBA_disj : ∀ a ∈ JB i₁, a ∉ JA i₂ := fun a hb ha ↦
      Finset.disjoint_left.mp hd_AB (hJA_sub i₂ hi₂ ha) (hJB_sub i₁ hi₁ hb)
    have hAC_disj : ∀ a ∈ JA i₁ ∪ JB i₁, a ∉ JC i₂ := fun a hab hc ↦
      Finset.disjoint_left.mp hd_ABC
        (Finset.union_subset_union (hJA_sub i₁ hi₁) (hJB_sub i₁ hi₁) hab) (hJC_sub i₂ hi₂ hc)
    have hCA_disj : ∀ a ∈ JC i₁, a ∉ JA i₂ ∪ JB i₂ := fun a hc hab ↦
      Finset.disjoint_left.mp hd_ABC
        (Finset.union_subset_union (hJA_sub i₂ hi₂) (hJB_sub i₂ hi₂) hab) (hJC_sub i₁ hi₁ hc)
    rcases Finset.mem_union.mp hx₁ with hAB₁ | hC₁ <;>
      rcases Finset.mem_union.mp hx₂ with hAB₂ | hC₂
    · rcases Finset.mem_union.mp hAB₁ with hA₁ | hB₁ <;>
        rcases Finset.mem_union.mp hAB₂ with hA₂ | hB₂
      · exact Finset.disjoint_left.mp (hJA_pd hi₁ hi₂ hne) hA₁ hA₂
      · exact hAB_disj x hA₁ hB₂
      · exact hBA_disj x hB₁ hA₂
      · exact Finset.disjoint_left.mp (hJB_pd hi₁ hi₂ hne) hB₁ hB₂
    · exact hAC_disj x hAB₁ hC₂
    · exact hCA_disj x hC₁ hAB₂
    · exact Finset.disjoint_left.mp (hJC_pd hi₁ hi₂ hne) hC₁ hC₂
  · have hsplit : I.biUnion (fun i ↦ JA i ∪ JB i ∪ JC i) =
        I.biUnion JA ∪ I.biUnion JB ∪ I.biUnion JC := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨a, ha, (hA | hB) | hC⟩
        · exact Or.inl (Or.inl ⟨a, ha, hA⟩)
        · exact Or.inl (Or.inr ⟨a, ha, hB⟩)
        · exact Or.inr ⟨a, ha, hC⟩
      · rintro ((⟨a, ha, hA⟩ | ⟨a, ha, hB⟩) | ⟨a, ha, hC⟩)
        · exact ⟨a, ha, Or.inl (Or.inl hA)⟩
        · exact ⟨a, ha, Or.inl (Or.inr hB)⟩
        · exact ⟨a, ha, Or.inr hC⟩
    rw [hsplit, hJA_bi, hJB_bi, hJC_bi, hunion_Icc]

private lemma assemble_blocks_of_subset {ι : Type*} (I : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ I, 2 ≤ r i) (SC : Finset ι) (hSC_sub : SC ⊆ I.filter (fun i ↦ Odd (r i)))
    (hSC_card : 2 * SC.card = (I.filter (fun i ↦ Odd (r i))).card)
    {Q : ℕ → Finset ℕ} {U : Finset ℕ} {M : ℕ}
    (hQ_pd : ∀ s, 2 * s + 6 * SC.card = ∑ i ∈ I, r i →
      (Set.Icc 1 (s + 2 * SC.card)).PairwiseDisjoint Q)
    (hQ_bi : ∀ s, 2 * s + 6 * SC.card = ∑ i ∈ I, r i →
      (Finset.Icc 1 (s + 2 * SC.card)).biUnion Q = U)
    (hQ_A : ∀ s, 2 * s + 6 * SC.card = ∑ i ∈ I, r i →
      ∀ q ∈ Finset.Icc 1 SC.card, (Q q).card = 3 ∧ ∑ a ∈ Q q, a = M)
    (hQ_B : ∀ s, 2 * s + 6 * SC.card = ∑ i ∈ I, r i →
      ∀ q ∈ Finset.Icc (SC.card + 1) (s + SC.card), (Q q).card = 2 ∧ ∑ a ∈ Q q, a = M)
    (hQ_C : ∀ s, 2 * s + 6 * SC.card = ∑ i ∈ I, r i →
      ∀ q ∈ Finset.Icc (s + SC.card + 1) (s + 2 * SC.card),
        (Q q).card = 3 ∧ ∑ a ∈ Q q, a = 2 * M) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = U ∧
      (∀ i ∉ I, D i = ∅) ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % M = 0 ∧
        M ≤ ∑ a ∈ D i, a ∧
        (Even (r i) → ∑ a ∈ D i, a = (r i / 2) * M) ∧
        (i ∈ SC → ∑ a ∈ D i, a = ((r i + 1) / 2) * M) ∧
        (Odd (r i) → i ∉ SC → ∑ a ∈ D i, a = ((r i - 1) / 2) * M) ∧
        (r i ≠ 3 → ∃ B ⊆ D i, B.card = 2 ∧ ∑ a ∈ B, a = M) := by
  classical
  let F := I.filter (fun i ↦ Odd (r i))
  let m : ι → ℕ := fun i ↦ if Odd (r i) then (r i - 3) / 2 else r i / 2
  let fA : ι → ℕ := fun i ↦ if Odd (r i) ∧ i ∉ SC then 1 else 0
  let fC : ι → ℕ := fun i ↦ if i ∈ SC then 1 else 0
  let s := ∑ i ∈ I, m i
  let l := SC.card
  have hm_odd : ∀ i, Odd (r i) → m i = (r i - 3) / 2 := fun i ho ↦ ite_eq_left ho
  have hm_even : ∀ i, ¬ Odd (r i) → m i = r i / 2 := fun i hno ↦ ite_eq_right hno
  have hfA_pos : ∀ i, Odd (r i) → i ∉ SC → fA i = 1 := fun i ho hsc ↦ ite_eq_left ⟨ho, hsc⟩
  have hfA_neg : ∀ i, ¬ (Odd (r i) ∧ i ∉ SC) → fA i = 0 := fun i h ↦ ite_eq_right h
  have hfC_pos : ∀ i, i ∈ SC → fC i = 1 := fun i hsc ↦ ite_eq_left hsc
  have hfC_neg : ∀ i, i ∉ SC → fC i = 0 := fun i hsc ↦ ite_eq_right hsc
  have hSC_I : SC ⊆ I := hSC_sub.trans (Finset.filter_subset _ _)
  have hsum_fC : ∑ i ∈ I, fC i = l := by
    have hfilt : I.filter (fun i ↦ i ∈ SC) = SC :=
      Finset.Subset.antisymm (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨hSC_I hx, hx⟩)
    dsimp only [fC, l]
    rw [← Finset.card_filter, hfilt]
  have hsum_fA : ∑ i ∈ I, fA i = l := by
    have hfilt : I.filter (fun i ↦ Odd (r i) ∧ i ∉ SC) = F \ SC := by
      ext x
      simp [F, Finset.mem_sdiff, Finset.mem_filter, and_assoc]
    dsimp only [fA, l]
    rw [← Finset.card_filter, hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hSC_sub]
    dsimp only [F]
    omega
  have hsl : 2 * s + 6 * l = ∑ i ∈ I, r i := by
    have hr_decomp : ∀ i ∈ I, r i = 2 * m i + if Odd (r i) then 3 else 0 := by
      intro i hi
      have hri := hr i hi
      by_cases ho : Odd (r i)
      · rw [hm_odd i ho, ite_eq_left ho]; obtain ⟨q, hq⟩ := ho; omega
      · rw [hm_even i ho, ite_eq_right ho]; obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp ho; omega
    calc
      2 * s + 6 * l = 2 * (∑ i ∈ I, m i) + 3 * F.card := by dsimp only [s, l, F]; omega
      _ = (∑ i ∈ I, 2 * m i) + ∑ i ∈ I, (if Odd (r i) then 3 else 0) := by
        rw [Finset.mul_sum, Finset.card_filter, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> omega
      _ = ∑ i ∈ I, (2 * m i + if Odd (r i) then 3 else 0) := Finset.sum_add_distrib.symm
      _ = ∑ i ∈ I, r i := Finset.sum_congr rfl fun i hi ↦ (hr_decomp i hi).symm
  obtain ⟨JA, hJA_pd, hJA_bi, hJA_out, hJA_card⟩ := exists_finset_partition_Icc I fA 0
  obtain ⟨JB, hJB_pd, hJB_bi, hJB_out, hJB_card⟩ := exists_finset_partition_Icc I m l
  obtain ⟨JC, hJC_pd, hJC_bi, hJC_out, hJC_card⟩ := exists_finset_partition_Icc I fC (s + l)
  rw [zero_add, zero_add, hsum_fA] at hJA_bi
  rw [show l + s = s + l by omega] at hJB_bi
  rw [hsum_fC, show s + l + l = s + 2 * l by omega] at hJC_bi
  obtain ⟨hd_AB, hd_ABC, _⟩ := Icc_split_three s l
  have hJA_sub : ∀ i ∈ I, JA i ⊆ Finset.Icc 1 l := fun i hi ↦
    hJA_bi ▸ Finset.subset_biUnion_of_mem JA hi
  have hJB_sub : ∀ i ∈ I, JB i ⊆ Finset.Icc (l + 1) (s + l) := fun i hi ↦
    hJB_bi ▸ Finset.subset_biUnion_of_mem JB hi
  have hJC_sub : ∀ i ∈ I, JC i ⊆ Finset.Icc (s + l + 1) (s + 2 * l) := fun i hi ↦
    hJC_bi ▸ Finset.subset_biUnion_of_mem JC hi
  let J : ι → Finset ℕ := fun i ↦ JA i ∪ JB i ∪ JC i
  obtain ⟨hJ_sub, hJ_pd, hJ_bi⟩ := union_three_interval_partitions
    hJA_pd hJA_bi hJB_pd hJB_bi hJC_pd hJC_bi
  let D : ι → Finset ℕ := fun i ↦ (J i).biUnion Q
  have hQ_pd' : (Set.Icc 1 (s + 2 * l)).PairwiseDisjoint Q := hQ_pd s hsl
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun, D]
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨q₁, hq₁, hxq₁⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨q₂, hq₂, hxq₂⟩ := Finset.mem_biUnion.mp hx₂
    have hq_ne : q₁ ≠ q₂ := fun h ↦
      Finset.disjoint_left.mp (hJ_pd hi₁ hi₂ hne) hq₁ (h ▸ hq₂)
    have hq₁_mem : q₁ ∈ Set.Icc 1 (s + 2 * l) := Finset.mem_Icc.mp (hJ_sub i₁ hi₁ hq₁)
    have hq₂_mem : q₂ ∈ Set.Icc 1 (s + 2 * l) := Finset.mem_Icc.mp (hJ_sub i₂ hi₂ hq₂)
    exact Finset.disjoint_left.mp (hQ_pd' hq₁_mem hq₂_mem hq_ne) hxq₁ hxq₂
  · rw [← Finset.biUnion_biUnion, hJ_bi, hQ_bi s hsl]
  · intro i hi
    simp [D, J, hJA_out i hi, hJB_out i hi, hJC_out i hi]
  · intro i hi
    have hJi_sub_set : (J i : Set ℕ) ⊆ Set.Icc 1 (s + 2 * l) := by
      rw [← Finset.coe_Icc]
      exact Finset.coe_subset.mpr (hJ_sub i hi)
    have hJi_pd : (J i : Set ℕ).PairwiseDisjoint Q := hQ_pd'.subset hJi_sub_set
    have hd₁ : Disjoint (JA i) (JB i) := hd_AB.mono (hJA_sub i hi) (hJB_sub i hi)
    have hd₂ : Disjoint (JA i ∪ JB i) (JC i) :=
      hd_ABC.mono (Finset.union_subset_union (hJA_sub i hi) (hJB_sub i hi)) (hJC_sub i hi)
    have hcard_D : (D i).card = 3 * fA i + 2 * m i + 3 * fC i := by
      rw [Finset.card_biUnion hJi_pd, Finset.sum_union hd₂, Finset.sum_union hd₁]
      have hcA : ∑ q ∈ JA i, (Q q).card = 3 * fA i := by
        have h := Finset.sum_congr rfl fun q hq ↦ (hQ_A s hsl q (hJA_sub i hi hq)).1
        rw [h, Finset.sum_const, hJA_card i hi, Nat.nsmul_eq_mul, mul_comm]
      have hcB : ∑ q ∈ JB i, (Q q).card = 2 * m i := by
        have h := Finset.sum_congr rfl fun q hq ↦ (hQ_B s hsl q (hJB_sub i hi hq)).1
        rw [h, Finset.sum_const, hJB_card i hi, Nat.nsmul_eq_mul, mul_comm]
      have hcC : ∑ q ∈ JC i, (Q q).card = 3 * fC i := by
        have h := Finset.sum_congr rfl fun q hq ↦ (hQ_C s hsl q (hJC_sub i hi hq)).1
        rw [h, Finset.sum_const, hJC_card i hi, Nat.nsmul_eq_mul, mul_comm]
      omega
    have hsum_D : ∑ a ∈ D i, a = (fA i + m i + 2 * fC i) * M := by
      rw [Finset.sum_biUnion hJi_pd, Finset.sum_union hd₂, Finset.sum_union hd₁]
      have hsA : ∑ q ∈ JA i, ∑ a ∈ Q q, a = fA i * M := by
        have h := Finset.sum_congr rfl fun q hq ↦ (hQ_A s hsl q (hJA_sub i hi hq)).2
        rw [h, Finset.sum_const, hJA_card i hi, Nat.nsmul_eq_mul]
      have hsB : ∑ q ∈ JB i, ∑ a ∈ Q q, a = m i * M := by
        have h := Finset.sum_congr rfl fun q hq ↦ (hQ_B s hsl q (hJB_sub i hi hq)).2
        rw [h, Finset.sum_const, hJB_card i hi, Nat.nsmul_eq_mul]
      have hsC : ∑ q ∈ JC i, ∑ a ∈ Q q, a = (2 * fC i) * M := by
        have h := Finset.sum_congr rfl fun q hq ↦ (hQ_C s hsl q (hJC_sub i hi hq)).2
        rw [h, Finset.sum_const, hJC_card i hi, Nat.nsmul_eq_mul, ← mul_assoc, mul_comm (fC i) 2]
      rw [hsA, hsB, hsC, ← add_mul, ← add_mul]
    have hri := hr i hi
    have hcard_eq : (D i).card = r i := by
      by_cases ho : Odd (r i)
      · by_cases hsc : i ∈ SC
        · rw [hfA_neg i (by simp [hsc]), hfC_pos i hsc, hm_odd i ho] at hcard_D
          obtain ⟨q, hq⟩ := ho
          omega
        · rw [hfA_pos i ho hsc, hfC_neg i hsc, hm_odd i ho] at hcard_D
          obtain ⟨q, hq⟩ := ho
          omega
      · have hsc : i ∉ SC := fun h ↦ ho (Finset.mem_filter.mp (hSC_sub h)).2
        rw [hfA_neg i (by simp [ho]), hfC_neg i hsc, hm_even i ho] at hcard_D
        obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp ho
        omega
    have hmult_pos : 1 ≤ fA i + m i + 2 * fC i := by
      by_cases ho : Odd (r i)
      · by_cases hsc : i ∈ SC
        · rw [hfC_pos i hsc]; omega
        · rw [hfA_pos i ho hsc]; omega
      · rw [hm_even i ho]
        obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp ho
        omega
    refine ⟨hcard_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsum_D, Nat.mul_mod_left]
    · calc
        M = 1 * M := (one_mul M).symm
        _ ≤ (fA i + m i + 2 * fC i) * M := Nat.mul_le_mul_right M hmult_pos
        _ = ∑ a ∈ D i, a := hsum_D.symm
    · intro hev
      have ho : ¬ Odd (r i) := Nat.not_odd_iff_even.mpr hev
      have hsc : i ∉ SC := fun h ↦ ho (Finset.mem_filter.mp (hSC_sub h)).2
      rw [hsum_D, hfA_neg i (by simp [ho]), hfC_neg i hsc, hm_even i ho]
      simp
    · intro hsc
      have ho : Odd (r i) := (Finset.mem_filter.mp (hSC_sub hsc)).2
      rw [hsum_D, hfA_neg i (by simp [hsc]), hfC_pos i hsc, hm_odd i ho]
      congr 1
      obtain ⟨q, hq⟩ := ho
      omega
    · intro ho hsc
      rw [hsum_D, hfA_pos i ho hsc, hfC_neg i hsc, hm_odd i ho]
      congr 1
      obtain ⟨q, hq⟩ := ho
      omega
    · intro hne3
      have hm_pos : 0 < m i := by
        by_cases ho : Odd (r i)
        · rw [hm_odd i ho]
          obtain ⟨q, hq⟩ := ho
          omega
        · rw [hm_even i ho]
          obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp ho
          omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [hJB_card i hi]; exact hm_pos)
      have hqJ : q ∈ J i := Finset.mem_union_left _ (Finset.mem_union_right _ hq)
      obtain ⟨hc, hs⟩ := hQ_B s hsl q (hJB_sub i hi hq)
      exact ⟨Q q, Finset.subset_biUnion_of_mem Q hqJ, hc, hs⟩

/-- Master even zero-sum partition theorem: given `r : ι → ℕ` with `2 ≤ r i` on `I`, even sum
`k = ∑ i ∈ I, r i`, and any half-sized subset `SC` of the odd-cardinality indices in `I`, there is
a partition `D` of `[1, k]` into blocks of sizes `r i` with sums divisible by `k + 1`, exact block
sums `(r i / 2)(k + 1)` on even indices, `((r i + 1) / 2)(k + 1)` on `SC`, and
`((r i - 1) / 2)(k + 1)` on odd indices outside `SC`, plus an embedded `2`-element subset of sum
`k + 1` whenever `r i ≠ 3`. -/
theorem exists_even_zerosum_partition_of_subset {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) (heven : Even (∑ i ∈ I, r i)) (SC : Finset ι)
    (hSC_sub : SC ⊆ I.filter (fun i ↦ Odd (r i)))
    (hSC_card : 2 * SC.card = (I.filter (fun i ↦ Odd (r i))).card) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 (∑ i ∈ I, r i) ∧
      (∀ i ∉ I, D i = ∅) ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % (∑ j ∈ I, r j + 1) = 0 ∧
        ∑ j ∈ I, r j + 1 ≤ ∑ a ∈ D i, a ∧
        (Even (r i) → ∑ a ∈ D i, a = (r i / 2) * (∑ j ∈ I, r j + 1)) ∧
        (i ∈ SC → ∑ a ∈ D i, a = ((r i + 1) / 2) * (∑ j ∈ I, r j + 1)) ∧
        (Odd (r i) → i ∉ SC → ∑ a ∈ D i, a = ((r i - 1) / 2) * (∑ j ∈ I, r j + 1)) ∧
        (r i ≠ 3 → ∃ B ⊆ D i, B.card = 2 ∧ ∑ a ∈ B, a = ∑ j ∈ I, r j + 1) := by
  obtain ⟨h, hk_eq⟩ := heven
  let Q : ℕ → Finset ℕ := zerosumBlock (h - 3 * SC.card) SC.card
  exact assemble_blocks_of_subset I r hr SC hSC_sub hSC_card
    (Q := Q) (U := Finset.Icc 1 (∑ i ∈ I, r i)) (M := ∑ j ∈ I, r j + 1)
    (fun s hsl ↦ by
      have hs : h - 3 * SC.card = s := by omega
      dsimp only [Q]
      rw [hs]
      exact pairwiseDisjoint_zerosumBlock s SC.card)
    (fun s hsl ↦ by
      have hs : h - 3 * SC.card = s := by omega
      dsimp only [Q]
      rw [hs, biUnion_zerosumBlock, hsl])
    (fun s hsl q hq ↦ by
      have hs : h - 3 * SC.card = s := by omega
      rw [Finset.mem_Icc] at hq
      dsimp only [Q]
      rw [hs, zerosumBlock_of_le_left hq.1 hq.2]
      exact ⟨card_zerosumSetA hq.1 hq.2, by rw [sum_zerosumSetA hq.1 hq.2, hsl]⟩)
    (fun s hsl q hq ↦ by
      have hs : h - 3 * SC.card = s := by omega
      rw [Finset.mem_Icc] at hq
      dsimp only [Q]
      rw [hs, zerosumBlock_of_mem_B hq.1 hq.2]
      exact ⟨card_zerosumSetB (by omega), by rw [sum_zerosumSetB (by omega), hsl]⟩)
    (fun s hsl q hq ↦ by
      have hs : h - 3 * SC.card = s := by omega
      rw [Finset.mem_Icc] at hq
      dsimp only [Q]
      rw [hs, zerosumBlock_of_mem_C hq.1 hq.2]
      exact ⟨card_zerosumSetC (by omega) (by omega),
        by rw [sum_zerosumSetC (by omega) (by omega), hsl]⟩)

/-- Even zero-sum partition over a `Finset` `I`, choosing the $C$-block index subset
automatically. -/
theorem exists_even_zerosum_partition_finset {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) (heven : Even (∑ i ∈ I, r i)) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 (∑ i ∈ I, r i) ∧
      (∀ i ∉ I, D i = ∅) ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % (∑ j ∈ I, r j + 1) = 0 ∧
        ∑ j ∈ I, r j + 1 ≤ ∑ a ∈ D i, a ∧
        (Even (r i) → ∑ a ∈ D i, a = (r i / 2) * (∑ j ∈ I, r j + 1)) ∧
        (r i ≠ 3 → ∃ B ⊆ D i, B.card = 2 ∧ ∑ a ∈ B, a = ∑ j ∈ I, r j + 1) := by
  obtain ⟨l, hl⟩ := even_card_filter_odd_of_even_sum I r heven
  obtain ⟨SC, hSC_sub, hSC_card⟩ :=
    Finset.exists_subset_card_eq (s := I.filter (fun i ↦ Odd (r i))) (n := l) (by omega)
  obtain ⟨D, hpd, hbi, hout, hD⟩ :=
    exists_even_zerosum_partition_of_subset I r hr heven SC hSC_sub (by omega)
  refine ⟨D, hpd, hbi, hout, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := hD i hi
  exact ⟨h1, h2, h3, h4, h7⟩

/-- Even zero-sum partition over `I` assigning a $C$-block to a prescribed odd-size index `j ∈ I`,
so that `∑ a ∈ D j, a = ((r j + 1) / 2) * (∑ m ∈ I, r m + 1) ≥ 2 * (∑ m ∈ I, r m + 1)`. -/
theorem exists_even_zerosum_partition_with_setC {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) (heven : Even (∑ i ∈ I, r i)) {j : ι} (hj : j ∈ I)
    (hj_odd : Odd (r j)) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 (∑ i ∈ I, r i) ∧
      (∀ i ∉ I, D i = ∅) ∧
      ∑ a ∈ D j, a = ((r j + 1) / 2) * (∑ m ∈ I, r m + 1) ∧
      2 * (∑ m ∈ I, r m + 1) ≤ ∑ a ∈ D j, a ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % (∑ m ∈ I, r m + 1) = 0 ∧
        ∑ m ∈ I, r m + 1 ≤ ∑ a ∈ D i, a ∧
        (Even (r i) → ∑ a ∈ D i, a = (r i / 2) * (∑ m ∈ I, r m + 1)) ∧
        (r i ≠ 3 → ∃ B ⊆ D i, B.card = 2 ∧ ∑ a ∈ B, a = ∑ m ∈ I, r m + 1) := by
  classical
  let F := I.filter (fun i ↦ Odd (r i))
  have hjF : j ∈ F := Finset.mem_filter.mpr ⟨hj, hj_odd⟩
  have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨j, hjF⟩
  obtain ⟨l, hl⟩ := even_card_filter_odd_of_even_sum I r heven
  have hl' : F.card = l + l := hl
  have hcard_erase : (F.erase j).card = 2 * l - 1 := by
    rw [Finset.card_erase_of_mem hjF]
    omega
  obtain ⟨SC₀, hSC₀_sub, hSC₀_card⟩ :=
    Finset.exists_subset_card_eq (s := F.erase j) (n := l - 1) (by omega)
  let SC := insert j SC₀
  have hj_notMem : j ∉ SC₀ := fun h ↦ (Finset.mem_erase.mp (hSC₀_sub h)).1 rfl
  have hSC_sub : SC ⊆ F := Finset.insert_subset hjF (hSC₀_sub.trans (Finset.erase_subset j F))
  have hSC_card : 2 * SC.card = F.card := by
    rw [Finset.card_insert_of_notMem hj_notMem, hSC₀_card]
    omega
  obtain ⟨D, hpd, hbi, hout, hD⟩ :=
    exists_even_zerosum_partition_of_subset I r hr heven SC hSC_sub hSC_card
  have hDj_eq : ∑ a ∈ D j, a = ((r j + 1) / 2) * (∑ m ∈ I, r m + 1) :=
    (hD j hj).2.2.2.2.1 (Finset.mem_insert_self j SC₀)
  have hDj_ge : 2 * (∑ m ∈ I, r m + 1) ≤ ∑ a ∈ D j, a := by
    rw [hDj_eq]
    refine Nat.mul_le_mul_right _ ?_
    obtain ⟨q, hq⟩ := hj_odd
    have hrj := hr j hj
    omega
  refine ⟨D, hpd, hbi, hout, hDj_eq, hDj_ge, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := hD i hi
  exact ⟨h1, h2, h3, h4, h7⟩

/-- Even zero-sum partition over `I` assigning an $A$-block to `iA` and a $C$-block to a distinct
odd-size index `iC`, recording both exact sum formulas. -/
theorem exists_even_zerosum_partition_with_setA_setC {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) (heven : Even (∑ i ∈ I, r i)) {iA iC : ι}
    (hiA : iA ∈ I) (hiC : iC ∈ I) (hne : iA ≠ iC) (hoddA : Odd (r iA)) (hoddC : Odd (r iC)) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 (∑ i ∈ I, r i) ∧
      (∀ i ∉ I, D i = ∅) ∧
      ∑ a ∈ D iA, a = ((r iA - 1) / 2) * (∑ m ∈ I, r m + 1) ∧
      ∑ a ∈ D iC, a = ((r iC + 1) / 2) * (∑ m ∈ I, r m + 1) ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % (∑ m ∈ I, r m + 1) = 0 ∧
        ∑ m ∈ I, r m + 1 ≤ ∑ a ∈ D i, a ∧
        (Even (r i) → ∑ a ∈ D i, a = (r i / 2) * (∑ m ∈ I, r m + 1)) ∧
        (r i ≠ 3 → ∃ B ⊆ D i, B.card = 2 ∧ ∑ a ∈ B, a = ∑ m ∈ I, r m + 1) := by
  classical
  let F := I.filter (fun i ↦ Odd (r i))
  have hiAF : iA ∈ F := Finset.mem_filter.mpr ⟨hiA, hoddA⟩
  have hiCF : iC ∈ F := Finset.mem_filter.mpr ⟨hiC, hoddC⟩
  have hiCF' : iC ∈ F.erase iA := Finset.mem_erase.mpr ⟨hne.symm, hiCF⟩
  obtain ⟨l, hl⟩ := even_card_filter_odd_of_even_sum I r heven
  have hl' : F.card = l + l := hl
  have hF_ge : 2 ≤ F.card := by
    have hsub : ({iA, iC} : Finset ι) ⊆ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiAF
      · exact Finset.mem_singleton.mp hx' ▸ hiCF
    calc
      2 = ({iA, iC} : Finset ι).card := by simp [hne]
      _ ≤ F.card := Finset.card_le_card hsub
  have hcard_erase : ((F.erase iA).erase iC).card = 2 * l - 2 := by
    rw [Finset.card_erase_of_mem hiCF', Finset.card_erase_of_mem hiAF]
    omega
  obtain ⟨SC₀, hSC₀_sub, hSC₀_card⟩ :=
    Finset.exists_subset_card_eq (s := (F.erase iA).erase iC) (n := l - 1) (by omega)
  let SC := insert iC SC₀
  have hiC_notMem : iC ∉ SC₀ := fun h ↦ (Finset.mem_erase.mp (hSC₀_sub h)).1 rfl
  have hiA_notMem_SC₀ : iA ∉ SC₀ := fun h ↦
    (Finset.mem_erase.mp ((Finset.erase_subset iC (F.erase iA)) (hSC₀_sub h))).1 rfl
  have hiA_notMem : iA ∉ SC := by simp [SC, hne, hiA_notMem_SC₀]
  have hSC_sub : SC ⊆ F := Finset.insert_subset hiCF
    (hSC₀_sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  have hSC_card : 2 * SC.card = F.card := by
    rw [Finset.card_insert_of_notMem hiC_notMem, hSC₀_card]
    omega
  obtain ⟨D, hpd, hbi, hout, hD⟩ :=
    exists_even_zerosum_partition_of_subset I r hr heven SC hSC_sub hSC_card
  refine ⟨D, hpd, hbi, hout,
    (hD iA hiA).2.2.2.2.2.1 hoddA hiA_notMem,
    (hD iC hiC).2.2.2.2.1 (Finset.mem_insert_self iC SC₀),
    fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := hD i hi
  exact ⟨h1, h2, h3, h4, h7⟩

private lemma exists_odd_zerosum_partition_aux {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) (hk_pos : 0 < ∑ i ∈ I, r i)
    (hodd : Odd (∑ i ∈ I, r i)) {j : ι} (hj : j ∈ I) (hj_odd : Odd (r j)) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 (∑ i ∈ I, r i) ∧
      (∀ i ∉ I, D i = ∅) ∧
      (∑ i ∈ I, r i) ∈ D j ∧
      2 * (∑ i ∈ I, r i) ≤ ∑ a ∈ D j, a ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % (∑ m ∈ I, r m) = 0 ∧
        (∑ m ∈ I, r m) ≤ ∑ a ∈ D i, a := by
  classical
  let k := ∑ i ∈ I, r i
  have hrj_ge3 : 3 ≤ r j := by
    have h2 := hr j hj
    obtain ⟨q, hq⟩ := hj_odd
    omega
  let r' : ι → ℕ := Function.update r j (r j - 1)
  have hr' : ∀ i ∈ I, 2 ≤ r' i := by
    intro i hi
    by_cases hij : i = j
    · subst hij; simp only [r', Function.update_self]; omega
    · simpa [r', hij] using hr i hi
  have hsum_r' : ∑ i ∈ I, r' i = k - 1 := by
    have h1 := Finset.add_sum_erase I r hj
    have h2 := Finset.add_sum_erase I r' hj
    have herase : ∑ i ∈ I.erase j, r' i = ∑ i ∈ I.erase j, r i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [herase] at h2
    dsimp only [r', k] at h1 h2 ⊢
    rw [Function.update_self] at h2
    omega
  have heven' : Even (∑ i ∈ I, r' i) := by
    rw [hsum_r']
    obtain ⟨q, hq⟩ := hodd
    refine ⟨q, ?_⟩
    dsimp only [k]
    omega
  have hk_add : ∑ i ∈ I, r' i + 1 = k := by
    rw [hsum_r']
    exact Nat.sub_add_cancel hk_pos
  obtain ⟨D', hpd', hbi', hout', hD'⟩ := exists_even_zerosum_partition_finset I r' hr' heven'
  have hk_notMem : ∀ i ∈ I, k ∉ D' i := by
    intro i hi hk_mem
    have hmem : k ∈ Finset.Icc 1 (k - 1) := by
      rw [← hsum_r', ← hbi']
      exact Finset.mem_biUnion.mpr ⟨i, hi, hk_mem⟩
    rw [Finset.mem_Icc] at hmem
    omega
  let D : ι → Finset ℕ := Function.update D' j (insert k (D' j))
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun, D]
    by_cases h1 : i₁ = j
    · subst h1
      rw [Function.update_self, Function.update_of_ne hne.symm]
      exact Finset.disjoint_insert_left.mpr ⟨hk_notMem i₂ hi₂, hpd' hi₁ hi₂ hne⟩
    · by_cases h2 : i₂ = j
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self]
        exact Finset.disjoint_insert_right.mpr ⟨hk_notMem i₁ hi₁, hpd' hi₁ hi₂ hne⟩
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hpd' hi₁ hi₂ hne
  · have hbi_eq : I.biUnion D = insert k (I.biUnion D') := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, hxi⟩
        by_cases hij : i = j
        · subst hij
          simp only [D, Function.update_self, Finset.mem_insert] at hxi
          exact hxi.imp id fun h ↦ ⟨i, hi, h⟩
        · simp only [D, Function.update_of_ne hij] at hxi
          exact Or.inr ⟨i, hi, hxi⟩
      · rintro (rfl | ⟨i, hi, hxi⟩)
        · exact ⟨j, hj, by simp [D]⟩
        · by_cases hij : i = j
          · subst hij
            exact ⟨i, hi, by simp [D, hxi]⟩
          · exact ⟨i, hi, by simpa [D, hij] using hxi⟩
    rw [hbi_eq, hbi', hsum_r']
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    dsimp only [k]
    omega
  · intro i hi
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simpa [D, hij] using hout' i hi
  · simp [D, k]
  · simp only [D, Function.update_self, Finset.sum_insert (hk_notMem j hj)]
    have hge := hk_add ▸ (hD' j hj).2.2.1
    dsimp only [k] at hge ⊢
    omega
  · intro i hi
    obtain ⟨hc', hm', hge', -⟩ := hD' i hi
    rw [hk_add] at hm' hge'
    by_cases hij : i = j
    · subst hij
      simp only [D, Function.update_self, Finset.card_insert_of_notMem (hk_notMem i hi),
        Finset.sum_insert (hk_notMem i hi)]
      simp only [r', Function.update_self] at hc'
      dsimp only [k] at hm' hge' ⊢
      refine ⟨by omega, ?_, by omega⟩
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, hm']
    · simp only [D, Function.update_of_ne hij]
      simp only [r', Function.update_of_ne hij] at hc'
      exact ⟨hc', hm', hge'⟩

/-- Master odd zero-sum partition theorem: given `r : ι → ℕ` with `2 ≤ r i` on `I`, odd sum
`k = ∑ i ∈ I, r i`, and a prescribed index `j ∈ I` with `Odd (r j)`, there is a partition `D` of
`[1, k]` into blocks of sizes `r i` with sums divisible by `k` and at least `k`, such that the
maximum label `k` belongs to `D j` and `2k ≤ ∑ a ∈ D j, a`. -/
theorem exists_odd_zerosum_partition_with_max {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) (hodd : Odd (∑ i ∈ I, r i)) {j : ι} (hj : j ∈ I)
    (hj_odd : Odd (r j)) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 (∑ i ∈ I, r i) ∧
      (∀ i ∉ I, D i = ∅) ∧
      (∑ i ∈ I, r i) ∈ D j ∧
      2 * (∑ i ∈ I, r i) ≤ ∑ a ∈ D j, a ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % (∑ m ∈ I, r m) = 0 ∧
        (∑ m ∈ I, r m) ≤ ∑ a ∈ D i, a := by
  have hk_pos : 0 < ∑ i ∈ I, r i := by
    have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (r i)) hj
    have hrj := hr j hj
    omega
  exact exists_odd_zerosum_partition_aux I r hr hk_pos hodd hj hj_odd

private lemma exists_odd_mem_of_odd_sum {ι : Type*} {I : Finset ι} {r : ι → ℕ}
    (hodd : Odd (∑ i ∈ I, r i)) : ∃ j ∈ I, Odd (r j) := by
  by_contra! h
  have hev : Even (∑ i ∈ I, r i) := by
    rw [Nat.even_iff, Finset.sum_nat_mod]
    have hzero : ∑ i ∈ I, r i % 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Nat.even_iff.mp (h i hi)
    simp [hzero]
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Unified zero-sum partition over an arbitrary `Finset` `I`: whenever `2 ≤ r i` for all `i ∈ I`,
`[1, ∑ i ∈ I, r i]` partitions into pairwise disjoint subsets `D i` of cardinalities `r i` whose
sums are divisible by and at least `zerosumModulus (∑ m ∈ I, r m)`. -/
theorem exists_zerosum_partition_finset {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 (∑ i ∈ I, r i) ∧
      (∀ i ∉ I, D i = ∅) ∧
      ∀ i ∈ I,
        (D i).card = r i ∧
        (∑ a ∈ D i, a) % zerosumModulus (∑ m ∈ I, r m) = 0 ∧
        zerosumModulus (∑ m ∈ I, r m) ≤ ∑ a ∈ D i, a := by
  rcases Nat.even_or_odd (∑ i ∈ I, r i) with heven | hodd
  · obtain ⟨D, hpd, hbi, hout, hD⟩ := exists_even_zerosum_partition_finset I r hr heven
    refine ⟨D, hpd, hbi, hout, fun i hi ↦ ?_⟩
    obtain ⟨hc, hm, hge, -⟩ := hD i hi
    simpa [zerosumModulus_of_even heven] using ⟨hc, hm, hge⟩
  · obtain ⟨j, hj, hj_odd⟩ := exists_odd_mem_of_odd_sum hodd
    obtain ⟨D, hpd, hbi, hout, _, _, hD⟩ :=
      exists_odd_zerosum_partition_with_max I r hr hodd hj hj_odd
    refine ⟨D, hpd, hbi, hout, fun i hi ↦ ?_⟩
    simpa [zerosumModulus_of_odd hodd] using hD i hi

/-- Kaplan–Lev–Roditty zero-sum partition of `[1, k]` on `[1, t]`: for every positive integer
`k = ∑ i ∈ [1, t], r i` with `2 ≤ r i` on `[1, t]`, `[1, k]` partitions into pairwise disjoint
blocks `D_1, ..., D_t` of sizes `r_i` with `(∑ a ∈ D_i, a) % zerosumModulus k = 0`. -/
theorem exists_zerosum_partition {t k : ℕ} {r : ℕ → ℕ} (hk_pos : 0 < k)
    (hk : ∑ i ∈ Finset.Icc 1 t, r i = k) (hr : ∀ i ∈ Set.Icc 1 t, 2 ≤ r i) :
    ∃ D : ℕ → Finset ℕ,
      (Set.Icc 1 t).PairwiseDisjoint D ∧
      (Finset.Icc 1 t).biUnion D = Finset.Icc 1 k ∧
      ∀ i ∈ Set.Icc 1 t, (D i).card = r i ∧ (∑ a ∈ D i, a) % zerosumModulus k = 0 := by
  have hr' : ∀ i ∈ Finset.Icc 1 t, 2 ≤ r i := fun i hi ↦ hr i (Finset.mem_Icc.mp hi)
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨D, hpd, hbi, _, hD⟩ :=
      exists_even_zerosum_partition_finset (Finset.Icc 1 t) r hr' (hk.symm ▸ heven)
    refine ⟨D, by simpa using hpd, by simpa [hk] using hbi, fun i hi ↦ ?_⟩
    obtain ⟨hc, hm, -⟩ := hD i (Finset.mem_Icc.mpr hi)
    exact ⟨hc, by simpa [hk, zerosumModulus_of_even heven] using hm⟩
  · have hodd' : Odd (∑ i ∈ Finset.Icc 1 t, r i) := hk.symm ▸ hodd
    obtain ⟨j, hj, hj_odd⟩ := exists_odd_mem_of_odd_sum hodd'
    obtain ⟨D, hpd, hbi, _, _, _, hD⟩ :=
      exists_odd_zerosum_partition_aux (Finset.Icc 1 t) r hr' (hk.symm ▸ hk_pos) hodd' hj hj_odd
    refine ⟨D, by simpa using hpd, by simpa [hk] using hbi, fun i hi ↦ ?_⟩
    obtain ⟨hc, hm, -⟩ := hD i (Finset.mem_Icc.mpr hi)
    exact ⟨hc, by simpa [hk, zerosumModulus_of_odd hodd] using hm⟩

/-! ### 4. Shifted Modulo-`k` Partition of `[1, k - 1] \ {k / 2}` for Even `k ≥ 2` -/

private lemma shiftMid_inj (m : ℕ) :
    Function.Injective (fun x : ℕ ↦ if x < m then x else x + 1) := by
  intro x y hxy
  dsimp only at hxy
  split_ifs at hxy <;> omega

private lemma image_shiftMid_Icc {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) :
    (Finset.Icc 1 (k - 2)).image (fun x ↦ if x < k / 2 then x else x + 1) =
      (Finset.Icc 1 (k - 1)).erase (k / 2) := by
  obtain ⟨m, rfl⟩ := hk_even
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  ext y
  simp only [hdiv, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    split_ifs <;> omega
  · rintro ⟨hne, hy₁, hy₂⟩
    by_cases hlt : y < m
    · exact ⟨y, ⟨hy₁, by omega⟩, ite_eq_left hlt⟩
    · exact ⟨y - 1, ⟨by omega, by omega⟩, by rw [ite_eq_right (by omega)]; omega⟩

private lemma card_and_sum_shifted_zerosumSetA (s : ℕ) {l i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    (((zerosumSetA s l i).image (fun x ↦ if x < s + 3 * l + 1 then x else x + 1)).card = 3 ∧
      ∑ a ∈ (zerosumSetA s l i).image (fun x ↦ if x < s + 3 * l + 1 then x else x + 1), a =
        2 * s + 6 * l + 2) := by
  rw [zerosumSetA, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    ite_eq_left (by omega : i < s + 3 * l + 1),
    ite_eq_left (by omega : l + s + i < s + 3 * l + 1),
    ite_eq_right (by omega : ¬ 2 * s + 6 * l - (l + s + 2 * i) + 1 < s + 3 * l + 1)]
  obtain ⟨hc, hs⟩ := card_and_sum_triple
    (a := i) (b := l + s + i) (c := 2 * s + 6 * l - (l + s + 2 * i) + 1 + 1)
    (by omega) (by omega) (by omega)
  exact ⟨hc, by omega⟩

private lemma card_and_sum_shifted_zerosumSetB (s l : ℕ) {i : ℕ} (hi : i ≤ s) :
    (((zerosumSetB s l i).image (fun x ↦ if x < s + 3 * l + 1 then x else x + 1)).card = 2 ∧
      ∑ a ∈ (zerosumSetB s l i).image (fun x ↦ if x < s + 3 * l + 1 then x else x + 1), a =
        2 * s + 6 * l + 2) := by
  rw [zerosumSetB, Finset.image_insert, Finset.image_singleton,
    ite_eq_left (by omega : l + i < s + 3 * l + 1),
    ite_eq_right (by omega : ¬ 2 * s + 6 * l - l - i + 1 < s + 3 * l + 1)]
  obtain ⟨hc, hs⟩ := card_and_sum_pair
    (a := l + i) (b := 2 * s + 6 * l - l - i + 1 + 1) (by omega)
  exact ⟨hc, by omega⟩

private lemma card_and_sum_shifted_zerosumSetC (s l i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i ≤ l) :
    (((zerosumSetC s l i).image (fun x ↦ if x < s + 3 * l + 1 then x else x + 1)).card = 3 ∧
      ∑ a ∈ (zerosumSetC s l i).image (fun x ↦ if x < s + 3 * l + 1 then x else x + 1), a =
        2 * (2 * s + 6 * l + 2)) := by
  rw [zerosumSetC, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    ite_eq_right (by omega : ¬ 2 * s + 6 * l - i + 1 < s + 3 * l + 1),
    ite_eq_left (by omega : s + 3 * l + 1 - i < s + 3 * l + 1),
    ite_eq_right (by omega : ¬ 2 * s + 6 * l - (s + 3 * l + 1 - 2 * i) + 1 < s + 3 * l + 1)]
  obtain ⟨hc, hs⟩ := card_and_sum_triple
    (a := 2 * s + 6 * l - i + 1 + 1)
    (b := s + 3 * l + 1 - i)
    (c := 2 * s + 6 * l - (s + 3 * l + 1 - 2 * i) + 1 + 1)
    (by omega) (by omega) (by omega)
  exact ⟨hc, by omega⟩

/-- Shifted modulo-`k` partition of `[1, k - 1] \ {k / 2}`: for even `k ≥ 2` and `r : ι → ℕ`
with `2 ≤ r i` on `I` and `∑ i ∈ I, r i = k - 2`, the punctured interval
`[1, k - 1] \ {k / 2}` partitions into pairwise disjoint subsets `D i` of sizes `r i` whose sums
are divisible by `k` and at least `k`. -/
theorem exists_even_mod_self_zerosum_partition {ι : Type*} (I : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ I, 2 ≤ r i) {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k)
    (hsum : ∑ i ∈ I, r i = k - 2) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = (Finset.Icc 1 (k - 1)).erase (k / 2) ∧
      (∀ i ∉ I, D i = ∅) ∧
      ∀ i ∈ I, (D i).card = r i ∧ (∑ a ∈ D i, a) % k = 0 ∧ k ≤ ∑ a ∈ D i, a := by
  obtain ⟨m, rfl⟩ := hk_even
  have hm : 1 ≤ m := by omega
  have heven_sum : Even (∑ i ∈ I, r i) := ⟨m - 1, by omega⟩
  obtain ⟨l, hl⟩ := even_card_filter_odd_of_even_sum I r heven_sum
  obtain ⟨SC, hSC_sub, hSC_card⟩ :=
    Finset.exists_subset_card_eq (s := I.filter (fun i ↦ Odd (r i))) (n := l) (by omega)
  let s₀ := (m - 1) - 3 * SC.card
  let φ : ℕ → ℕ := fun x ↦ if x < (m + m) / 2 then x else x + 1
  let Q : ℕ → Finset ℕ := fun q ↦ (zerosumBlock s₀ SC.card q).image φ
  obtain ⟨D, hpd, hbi, hout, hD⟩ := assemble_blocks_of_subset I r hr SC hSC_sub (by omega)
    (Q := Q) (U := (Finset.Icc 1 ((m + m) - 1)).erase ((m + m) / 2)) (M := m + m)
    (fun s hsl ↦ by
      have hs : s₀ = s := by dsimp only [s₀]; omega
      intro q₁ hq₁ q₂ hq₂ hne
      dsimp only [Function.onFun, Q]
      rw [hs]
      exact (Finset.disjoint_image (shiftMid_inj ((m + m) / 2))).mpr
        (pairwiseDisjoint_zerosumBlock s SC.card hq₁ hq₂ hne))
    (fun s hsl ↦ by
      have hs : s₀ = s := by dsimp only [s₀]; omega
      have hk2 : 2 * s + 6 * SC.card = (m + m) - 2 := by omega
      have hbi_img : (Finset.Icc 1 (s + 2 * SC.card)).biUnion
          (fun q ↦ (zerosumBlock s SC.card q).image φ) =
          ((Finset.Icc 1 (s + 2 * SC.card)).biUnion (zerosumBlock s SC.card)).image φ := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨q, hq, x, hx, rfl⟩
          exact ⟨x, ⟨q, hq, hx⟩, rfl⟩
        · rintro ⟨x, ⟨q, hq, hx⟩, rfl⟩
          exact ⟨q, hq, x, hx, rfl⟩
      dsimp only [Q]
      rw [hs, hbi_img, biUnion_zerosumBlock, hk2]
      exact image_shiftMid_Icc ⟨m, rfl⟩ hk_ge)
    (fun s hsl q hq ↦ by
      have hs : s₀ = s := by dsimp only [s₀]; omega
      have hmid : (m + m) / 2 = s + 3 * SC.card + 1 := by omega
      have hk_eq : 2 * s + 6 * SC.card + 2 = m + m := by omega
      rw [Finset.mem_Icc] at hq
      dsimp only [Q, φ]
      rw [hs, zerosumBlock_of_le_left hq.1 hq.2]
      simp_rw [hmid]
      simpa [hk_eq] using card_and_sum_shifted_zerosumSetA s hq.1 hq.2)
    (fun s hsl q hq ↦ by
      have hs : s₀ = s := by dsimp only [s₀]; omega
      have hmid : (m + m) / 2 = s + 3 * SC.card + 1 := by omega
      have hk_eq : 2 * s + 6 * SC.card + 2 = m + m := by omega
      rw [Finset.mem_Icc] at hq
      dsimp only [Q, φ]
      rw [hs, zerosumBlock_of_mem_B hq.1 hq.2]
      simp_rw [hmid]
      simpa [hk_eq] using card_and_sum_shifted_zerosumSetB s SC.card (by omega))
    (fun s hsl q hq ↦ by
      have hs : s₀ = s := by dsimp only [s₀]; omega
      have hmid : (m + m) / 2 = s + 3 * SC.card + 1 := by omega
      have hk_eq : 2 * s + 6 * SC.card + 2 = m + m := by omega
      rw [Finset.mem_Icc] at hq
      dsimp only [Q, φ]
      rw [hs, zerosumBlock_of_mem_C hq.1 hq.2]
      simp_rw [hmid]
      simpa [hk_eq] using
        card_and_sum_shifted_zerosumSetC s SC.card (q - (s + SC.card)) (by omega) (by omega))
  refine ⟨D, hpd, hbi, hout, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hD i hi
  exact ⟨h1, h2, h3⟩

/-! ### 5. Concrete Witnesses and Hypothesis Sharpness -/

/-- Concrete evaluation of the elementary $A$-sets for `s = 5, l = 2` on `[1, 22]`. -/
theorem zerosumSetA_five_two :
    zerosumSetA 5 2 1 = {1, 8, 14} ∧ zerosumSetA 5 2 2 = {2, 9, 12} := by
  decide

/-- Concrete evaluation of the elementary $B$-sets for `s = 5, l = 2` on `[1, 22]`. -/
theorem zerosumSetB_five_two :
    zerosumSetB 5 2 1 = {3, 20} ∧
    zerosumSetB 5 2 2 = {4, 19} ∧
    zerosumSetB 5 2 3 = {5, 18} ∧
    zerosumSetB 5 2 4 = {6, 17} ∧
    zerosumSetB 5 2 5 = {7, 16} := by
  decide

/-- Concrete evaluation of the elementary $C$-sets for `s = 5, l = 2` on `[1, 22]`. -/
theorem zerosumSetC_five_two :
    zerosumSetC 5 2 1 = {22, 11, 13} ∧ zerosumSetC 5 2 2 = {21, 10, 15} := by
  decide

/-- Concrete verification that the `9` elementary blocks for `s = 5, l = 2` partition `[1, 22]`. -/
theorem biUnion_zerosumBlock_five_two :
    (Finset.Icc 1 9).biUnion (zerosumBlock 5 2) = Finset.Icc 1 22 :=
  biUnion_zerosumBlock 5 2

/-- Hypothesis-sharpness witness for `Nat.exists_zerosum_partition`: the lower bound `2 ≤ r i`
cannot be weakened to `1 ≤ r i`, as `[1, 4]` admits no partition into disjoint subsets `D₁, D₂`
of cardinalities `1` and `3` whose sums are `0` modulo `5` (`= zerosumModulus 4`). -/
theorem not_exists_zerosum_partition_one_three :
    ¬ ∃ D₁ D₂ : Finset ℕ,
      Disjoint D₁ D₂ ∧
      D₁ ∪ D₂ = Finset.Icc 1 4 ∧
      D₁.card = 1 ∧
      D₂.card = 3 ∧
      (∑ a ∈ D₁, a) % 5 = 0 ∧
      (∑ a ∈ D₂, a) % 5 = 0 := by
  rintro ⟨D₁, D₂, _, hunion, hcard₁, _, hmod₁, _⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard₁
  have hx : x ∈ Finset.Icc 1 4 := by
    rw [← hunion]
    exact Finset.mem_union_left D₂ (Finset.mem_singleton_self x)
  rw [Finset.mem_Icc] at hx
  rw [Finset.sum_singleton] at hmod₁
  omega

end Nat

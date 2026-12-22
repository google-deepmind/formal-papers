module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Part Multiplicities, the Fine–Stanley Identity, and Sign-Reversing Involutions

This module develops multiset surgery operations on integer partitions (`Nat.Partition`),
part-multiplicity totals across unrestricted and lower-threshold-restricted partitions, the
multi-copy part-removal bijection, the Fine–Stanley theorem equating total occurrences of part
`k` with total frequent distinct part counts across `Nat.Partition n`, and the cancellation
principle for sign-reversing involutions on finite sets.

## Main declarations

- `Nat.Partition.add`, `Nat.Partition.replicateParts`: direct sum of integer partitions via
  multiset sum of parts, and the uniform block `(k^m)` of `m` copies of `k`.
- `Nat.Partition.partitionWithCountGeEquiv`, `Nat.Partition.card_filter_count_ge_eq_card_partition`:
  bijection removing `m` copies of a positive part `k` from
  `{p : n.Partition // m ≤ p.parts.count k}` onto `(n - m * k).Partition`.
- `Nat.Partition.upperPartition`, `Nat.Partition.lowerPartition`,
  `Nat.Partition.upper_add_lower_sum`, `Nat.Partition.upper_parts_add_lower_parts`: threshold
  decomposition of `p : n.Partition` at cutoff `r : ℕ` into parts `≥ r` and parts `< r`.
- `Nat.Partition.partCount`, `Nat.Partition.frequentDistinctCount`, `Nat.Partition.partCountSum`,
  `Nat.Partition.restrictedPartCountSum`, `Nat.Partition.partCountSum_eq_sum_card_partition`,
  `Nat.Partition.sum_mul_partCountSum`: part multiplicities, frequent distinct part counts,
  part-multiplicity sums, partition-count expansion, and total-size identity.
- `Nat.Partition.fineStanleyEquiv`, `Nat.Partition.sum_partCount_eq_sum_frequentDistinctCount`,
  `Nat.Partition.sum_count_parts_eq_sum_card_filter_count_ge`: explicit block-exchange bijection
  and the Fine–Stanley identity, together with concrete evaluations
  `Nat.Partition.card_partition_four` and `Nat.Partition.partCountSum_one_four`.
- `Finset.sum_eq_card_fixedPoints_of_signReversing`,
  `Finset.sum_eq_zero_of_fixedPointFree_signReversing`: cancellation principle for sign-reversing
  involutions on finite sets.

## References

* Bruce E. Sagan, *Rooted partitions and number-theoretic functions*, arXiv:2310.19098 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset

namespace Nat.Partition

/-! ### Partition Direct Sum and Uniform Blocks -/

/-- Direct sum of two integer partitions `p : m.Partition` and `q : n.Partition`, obtained by
summing their multisets of parts to form a partition of `m + n`. -/
def add {m n : ℕ} (p : m.Partition) (q : n.Partition) : (m + n).Partition where
  parts := p.parts + q.parts
  parts_pos hi := (Multiset.mem_add.mp hi).elim p.parts_pos q.parts_pos
  parts_sum := by simp [p.parts_sum, q.parts_sum]

/-- Definitional constructor formula for `Nat.Partition.add`. -/
theorem add_def {m n : ℕ} (p : m.Partition) (q : n.Partition) :
    p.add q = Nat.Partition.ofSums (m + n) (p.parts + q.parts)
      (by simp [p.parts_sum, q.parts_sum]) := by
  apply Nat.Partition.ext
  rw [show (p.add q).parts = p.parts + q.parts from rfl, ofSums_parts]
  exact (Multiset.filter_eq_self.mpr fun i hi ↦
    ((Multiset.mem_add.mp hi).elim p.parts_pos q.parts_pos).ne').symm

/-- The multiset of parts of `p.add q` is `p.parts + q.parts`. -/
@[simp, grind =]
theorem add_parts {m n : ℕ} (p : m.Partition) (q : n.Partition) :
    (p.add q).parts = p.parts + q.parts :=
  rfl

/-- Multiplicity of `k` in `p.add q` equals the sum of its multiplicities in `p` and `q`. -/
@[grind =]
theorem count_add_parts {m n : ℕ} (p : m.Partition) (q : n.Partition) (k : ℕ) :
    (p.add q).parts.count k = p.parts.count k + q.parts.count k := by
  simp

/-- Membership of a part in `p.add q` splits disjunctively across `p` and `q`. -/
theorem mem_add_parts {m n : ℕ} {p : m.Partition} {q : n.Partition} {k : ℕ} :
    k ∈ (p.add q).parts ↔ k ∈ p.parts ∨ k ∈ q.parts :=
  Multiset.mem_add

/-- Total number of parts in `p.add q` equals the sum of part counts of `p` and `q`. -/
theorem card_add_parts {m n : ℕ} (p : m.Partition) (q : n.Partition) :
    (p.add q).parts.card = p.parts.card + q.parts.card := by
  simp

/-- A direct sum `p.add q` lies in `restricted (m + n) P` if and only if `p ∈ restricted m P` and
`q ∈ restricted n P`. -/
theorem mem_restricted_add_iff {m n : ℕ} {p : m.Partition} {q : n.Partition}
    (P : ℕ → Prop) [DecidablePred P] :
    p.add q ∈ restricted (m + n) P ↔ p ∈ restricted m P ∧ q ∈ restricted n P := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and, add_parts, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
    fun ⟨hp, hq⟩ i hi ↦ hi.elim (hp i) (hq i)⟩

/-- The uniform block partition `(k^m)` of `m * k`, formed from `m` copies of `k` via
`Nat.Partition.ofSums` (yielding the empty partition when `m = 0` or `k = 0`). -/
def replicateParts (m k : ℕ) : (m * k).Partition :=
  Nat.Partition.ofSums (m * k) (Multiset.replicate m k) (by simp)

/-- Definitional equality for `Nat.Partition.replicateParts`. -/
theorem replicateParts_def (m k : ℕ) :
    replicateParts m k = Nat.Partition.ofSums (m * k) (Multiset.replicate m k) (by simp) :=
  rfl

/-- Zero copies of any part `k` form the indiscrete empty partition of `0 * k`. -/
@[simp]
theorem replicateParts_zero_left (k : ℕ) : replicateParts 0 k = indiscrete (0 * k) := by
  ext i
  simp [replicateParts, indiscrete]

/-- Copies of `0` filter out to the indiscrete empty partition of `0`. -/
@[simp]
theorem replicateParts_zero_right (m : ℕ) : replicateParts m 0 = indiscrete 0 := by
  ext i
  simp [replicateParts, indiscrete]

/-- For `0 < k`, the parts of `replicateParts m k` are `Multiset.replicate m k`. -/
@[simp]
theorem replicateParts_parts_of_pos {m k : ℕ} (hk : 0 < k) :
    (replicateParts m k).parts = Multiset.replicate m k := by
  rw [replicateParts, ofSums_parts, Multiset.filter_eq_self]
  intro i hi
  rw [Multiset.mem_replicate] at hi
  exact hi.2 ▸ hk.ne'

/-- For `0 < k`, the multiplicity of `k` in `replicateParts m k` is `m`. -/
@[grind =]
theorem count_replicateParts_self {m k : ℕ} (hk : 0 < k) :
    (replicateParts m k).parts.count k = m := by
  simp [hk]

/-- Any integer `j ≠ k` has multiplicity `0` in `replicateParts m k`. -/
theorem count_replicateParts_of_ne {m k j : ℕ} (hjk : j ≠ k) :
    (replicateParts m k).parts.count j = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk, Multiset.mem_replicate, hjk]

/-- The uniform block `replicateParts m k` belongs to `restricted (m * k) P` if and only if
`m = 0`, `k = 0`, or `P k`. -/
theorem mem_restricted_replicateParts_iff {m k : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    replicateParts m k ∈ restricted (m * k) P ↔ m = 0 ∨ k = 0 ∨ P k := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [replicateParts]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  simp [hk, hk.ne', hm.ne', Multiset.mem_replicate]

/-! ### Multi-Copy Part-Removal Bijection -/

/-- For `0 < k` and `m * k ≤ n`, partitions of `n` containing at least `m` copies of `k` are in
bijection with partitions of `n - m * k` via removing and adjoining `Multiset.replicate m k`. -/
def partitionWithCountGeEquiv {n m k : ℕ} (hk : 0 < k) (hmk : m * k ≤ n) :
    {p : n.Partition // m ≤ p.parts.count k} ≃ (n - m * k).Partition where
  toFun p :=
    { parts := p.val.parts - Multiset.replicate m k
      parts_pos := fun hi ↦ p.val.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      parts_sum := by
        have hsub : Multiset.replicate m k ≤ p.val.parts :=
          Multiset.le_count_iff_replicate_le.mp p.property
        have hsum : (p.val.parts - Multiset.replicate m k).sum + m * k = n := by
          simpa [p.val.parts_sum] using congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
        omega }
  invFun q :=
    ⟨{ parts := q.parts + Multiset.replicate m k
       parts_pos := fun hi ↦ by
         rcases Multiset.mem_add.mp hi with hq | hr
         · exact q.parts_pos hq
         · exact (Multiset.mem_replicate.mp hr).2 ▸ hk
       parts_sum := by
         rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
         omega },
      by simp⟩
  left_inv p := Subtype.ext <| Nat.Partition.ext <|
    Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp p.property)
  right_inv q := Nat.Partition.ext <| add_tsub_cancel_right q.parts (Multiset.replicate m k)

/-- Applying `partitionWithCountGeEquiv` subtracts `Multiset.replicate m k` from the parts. -/
@[simp]
theorem partitionWithCountGeEquiv_apply_parts {n m k : ℕ} (hk : 0 < k) (hmk : m * k ≤ n)
    (p : {p : n.Partition // m ≤ p.parts.count k}) :
    (partitionWithCountGeEquiv hk hmk p).parts = p.val.parts - Multiset.replicate m k :=
  rfl

/-- Applying `(partitionWithCountGeEquiv hk hmk).symm` adjoins `Multiset.replicate m k`. -/
@[simp]
theorem partitionWithCountGeEquiv_symm_apply_parts {n m k : ℕ} (hk : 0 < k) (hmk : m * k ≤ n)
    (q : (n - m * k).Partition) :
    ((partitionWithCountGeEquiv hk hmk).symm q).val.parts = q.parts + Multiset.replicate m k :=
  rfl

/-- For `0 < k` and `m * k ≤ n`, the number of partitions of `n` in which `k` occurs at least `m`
times equals `Fintype.card (n - m * k).Partition`. -/
theorem card_filter_count_ge_eq_card_partition {n m k : ℕ} (hk : 0 < k) (hmk : m * k ≤ n) :
    #{p : n.Partition | m ≤ p.parts.count k} = Fintype.card (n - m * k).Partition := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (partitionWithCountGeEquiv hk hmk)

/-! ### Threshold Splitting of Partitions -/

/-- Upper threshold component `p^{\ge r}` of `p : n.Partition`, consisting of all parts `≥ r`. -/
def upperPartition (r : ℕ) {n : ℕ} (p : n.Partition) : (p.parts.filter (r ≤ ·)).sum.Partition where
  parts := p.parts.filter (r ≤ ·)
  parts_pos hi := p.parts_pos (Multiset.mem_of_mem_filter hi)
  parts_sum := rfl

/-- Definitional constructor formula for `Nat.Partition.upperPartition`. -/
theorem upperPartition_def (r : ℕ) {n : ℕ} (p : n.Partition) :
    p.upperPartition r = Nat.Partition.ofMultiset (p.parts.filter (r ≤ ·)) := by
  apply Nat.Partition.ext
  rw [show (p.upperPartition r).parts = p.parts.filter (r ≤ ·) from rfl, ofMultiset_parts]
  exact (Multiset.filter_eq_self.mpr fun i hi ↦
    (p.parts_pos (Multiset.mem_of_mem_filter hi)).ne').symm

/-- Lower threshold component `p^{< r}` of `p : n.Partition`, consisting of all parts `< r`. -/
def lowerPartition (r : ℕ) {n : ℕ} (p : n.Partition) : (p.parts.filter (· < r)).sum.Partition where
  parts := p.parts.filter (· < r)
  parts_pos hi := p.parts_pos (Multiset.mem_of_mem_filter hi)
  parts_sum := rfl

/-- Definitional constructor formula for `Nat.Partition.lowerPartition`. -/
theorem lowerPartition_def (r : ℕ) {n : ℕ} (p : n.Partition) :
    p.lowerPartition r = Nat.Partition.ofMultiset (p.parts.filter (· < r)) := by
  apply Nat.Partition.ext
  rw [show (p.lowerPartition r).parts = p.parts.filter (· < r) from rfl, ofMultiset_parts]
  exact (Multiset.filter_eq_self.mpr fun i hi ↦
    (p.parts_pos (Multiset.mem_of_mem_filter hi)).ne').symm

/-- Parts of `p.upperPartition r` are `p.parts.filter (r ≤ ·)`. -/
@[simp]
theorem upperPartition_parts (r : ℕ) {n : ℕ} (p : n.Partition) :
    (p.upperPartition r).parts = p.parts.filter (r ≤ ·) :=
  rfl

/-- Parts of `p.lowerPartition r` are `p.parts.filter (· < r)`. -/
@[simp]
theorem lowerPartition_parts (r : ℕ) {n : ℕ} (p : n.Partition) :
    (p.lowerPartition r).parts = p.parts.filter (· < r) :=
  rfl

/-- The parts of `p.upperPartition r` and `p.lowerPartition r` sum to `p.parts`. -/
theorem upper_parts_add_lower_parts (r : ℕ) {n : ℕ} (p : n.Partition) :
    (p.upperPartition r).parts + (p.lowerPartition r).parts = p.parts := by
  simp only [upperPartition_parts, lowerPartition_parts]
  have hnot : (fun a : ℕ ↦ ¬ r ≤ a) = (· < r) := funext fun _ ↦ propext not_le
  simpa [hnot] using Multiset.filter_add_not (r ≤ ·) p.parts

/-- The sizes of the upper and lower threshold components sum to `n`. -/
theorem upper_add_lower_sum (r : ℕ) {n : ℕ} (p : n.Partition) :
    (p.parts.filter (r ≤ ·)).sum + (p.parts.filter (· < r)).sum = n := by
  have h := congrArg Multiset.sum (p.upper_parts_add_lower_parts r)
  simpa [p.parts_sum] using h

/-- Every part of `p.upperPartition r` is at least `r`. -/
theorem forall_ge_mem_upperPartition (r : ℕ) {n : ℕ} (p : n.Partition) :
    ∀ a ∈ (p.upperPartition r).parts, r ≤ a :=
  fun _ ha ↦ (Multiset.mem_filter.mp ha).2

/-- Every part of `p.lowerPartition r` is strictly less than `r`. -/
theorem forall_lt_mem_lowerPartition (r : ℕ) {n : ℕ} (p : n.Partition) :
    ∀ a ∈ (p.lowerPartition r).parts, a < r :=
  fun _ ha ↦ (Multiset.mem_filter.mp ha).2

/-- For `r ≤ k`, `p.upperPartition r` preserves the multiplicity of `k`. -/
theorem count_upperPartition_of_ge {r k : ℕ} (hkr : r ≤ k) {n : ℕ} (p : n.Partition) :
    (p.upperPartition r).parts.count k = p.parts.count k := by
  simp [hkr]

/-- For `k < r`, `k` has multiplicity `0` in `p.upperPartition r`. -/
theorem count_upperPartition_of_lt {r k : ℕ} (hkr : k < r) {n : ℕ} (p : n.Partition) :
    (p.upperPartition r).parts.count k = 0 := by
  simp [not_le_of_gt hkr]

/-- For `k < r`, `p.lowerPartition r` preserves the multiplicity of `k`. -/
theorem count_lowerPartition_of_lt {r k : ℕ} (hkr : k < r) {n : ℕ} (p : n.Partition) :
    (p.lowerPartition r).parts.count k = p.parts.count k := by
  simp [hkr]

/-- For `r ≤ k`, `k` has multiplicity `0` in `p.lowerPartition r`. -/
theorem count_lowerPartition_of_ge {r k : ℕ} (hkr : r ≤ k) {n : ℕ} (p : n.Partition) :
    (p.lowerPartition r).parts.count k = 0 := by
  simp [not_lt_of_ge hkr]

/-! ### Part-Multiplicity Statistics and the Fine–Stanley Identity -/

/-- Multiplicity $f_k(p)$ of part size `k` in `p : n.Partition`. -/
def partCount (k : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.count k

/-- Definitional equality for `Nat.Partition.partCount`. -/
theorem partCount_def (k : ℕ) {n : ℕ} (p : n.Partition) :
    p.partCount k = p.parts.count k :=
  rfl

/-- Simp evaluation of `Nat.Partition.partCount`. -/
@[simp, grind =]
theorem partCount_apply (k : ℕ) {n : ℕ} (p : n.Partition) :
    p.partCount k = p.parts.count k :=
  rfl

/-- Number $g_k(p)$ of distinct part sizes occurring in `p : n.Partition` with multiplicity at
least `k`. -/
def frequentDistinctCount (k : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  #{m ∈ p.parts.toFinset | k ≤ p.parts.count m}

/-- Definitional equality for `Nat.Partition.frequentDistinctCount`. -/
theorem frequentDistinctCount_def (k : ℕ) {n : ℕ} (p : n.Partition) :
    p.frequentDistinctCount k = #{m ∈ p.parts.toFinset | k ≤ p.parts.count m} :=
  rfl

/-- Every partition of `0` has `0` frequent distinct parts for every threshold `k`. -/
@[simp]
theorem frequentDistinctCount_zero_partition (k : ℕ) (p : Nat.Partition 0) :
    p.frequentDistinctCount k = 0 := by
  simp [frequentDistinctCount_def]

/-- At threshold `k = 1`, `p.frequentDistinctCount 1` counts all distinct part sizes in `p`. -/
theorem frequentDistinctCount_one {n : ℕ} (p : n.Partition) :
    p.frequentDistinctCount 1 = #p.parts.toFinset := by
  rw [frequentDistinctCount_def, Finset.filter_true_of_mem]
  intro m hm
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hm)

/-- Total multiplicity $S_k(n) = \sum_{p \vdash n} f_k(p)$ of part `k` across all partitions of
`n`. -/
def partCountSum (k n : ℕ) : ℕ :=
  ∑ p : n.Partition, p.parts.count k

/-- Definitional equality for `Nat.Partition.partCountSum`. -/
theorem partCountSum_def (k n : ℕ) :
    partCountSum k n = ∑ p : n.Partition, p.parts.count k :=
  rfl

/-- Restricted total multiplicity $S_k^{\ge r}(n)$ of part `k` across partitions of `n` whose parts
are all at least `r`. -/
def restrictedPartCountSum (r k n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.restricted n (r ≤ ·), p.parts.count k

/-- Definitional equality for `Nat.Partition.restrictedPartCountSum`. -/
theorem restrictedPartCountSum_def (r k n : ℕ) :
    restrictedPartCountSum r k n = ∑ p ∈ Nat.Partition.restricted n (r ≤ ·), p.parts.count k :=
  rfl

/-- Restricting parts to `1 ≤ ·` imposes no constraint, so `restrictedPartCountSum 1 k n` equals
`partCountSum k n`. -/
@[simp]
theorem restrictedPartCountSum_one (k n : ℕ) :
    restrictedPartCountSum 1 k n = partCountSum k n := by
  rw [restrictedPartCountSum_def, partCountSum_def]
  have huniv : Nat.Partition.restricted n (1 ≤ ·) = Finset.univ := by
    ext p
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun i hi ↦ p.parts_pos hi
  rw [huniv]

/-- Zero never occurs as a part, so `partCountSum 0 n = 0`. -/
@[simp]
theorem partCountSum_zero_left (n : ℕ) : partCountSum 0 n = 0 := by
  simp [partCountSum_def]

/-- Zero never occurs as a part, so `restrictedPartCountSum r 0 n = 0`. -/
@[simp]
theorem restrictedPartCountSum_zero_left (r n : ℕ) : restrictedPartCountSum r 0 n = 0 := by
  simp [restrictedPartCountSum_def]

/-- When `k < r`, no partition in `restricted n (r ≤ ·)` contains `k`, so
`restrictedPartCountSum r k n = 0`. -/
@[simp]
theorem restrictedPartCountSum_of_lt {r k : ℕ} (hk : k < r) (n : ℕ) :
    restrictedPartCountSum r k n = 0 := by
  rw [restrictedPartCountSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact (not_le_of_gt hk) (hp k hmem)

/-- When `n < k`, no partition of `n` can contain a part `k`, so `partCountSum k n = 0`. -/
@[simp]
theorem partCountSum_of_gt {k n : ℕ} (h : n < k) : partCountSum k n = 0 := by
  rw [partCountSum_def]
  exact Finset.sum_eq_zero fun p _ ↦
    Multiset.count_eq_zero.mpr fun hmem ↦ (not_le_of_gt h) (le_of_mem_parts hmem)

/-- When `n < k`, `restrictedPartCountSum r k n = 0`. -/
@[simp]
theorem restrictedPartCountSum_of_gt {r k n : ℕ} (h : n < k) :
    restrictedPartCountSum r k n = 0 := by
  rw [restrictedPartCountSum_def]
  exact Finset.sum_eq_zero fun p _ ↦
    Multiset.count_eq_zero.mpr fun hmem ↦ (not_le_of_gt h) (le_of_mem_parts hmem)

private lemma count_mul_le_size {n : ℕ} (p : n.Partition) (k : ℕ) :
    p.parts.count k * k ≤ n := by
  have hrep : Multiset.replicate (p.parts.count k) k ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
  omega

/-- Expansion of the total multiplicity `partCountSum k n` of a positive part `k` as the sum of
partition counts `Fintype.card (n - m * k).Partition` over `1 ≤ m ≤ n / k`. -/
theorem partCountSum_eq_sum_card_partition {k : ℕ} (hk : 0 < k) (n : ℕ) :
    partCountSum k n = ∑ m ∈ Finset.Icc 1 (n / k), Fintype.card (n - m * k).Partition := by
  rw [partCountSum_def]
  have hcount : ∀ p : n.Partition,
      p.parts.count k = ∑ m ∈ Finset.Icc 1 (n / k), if m ≤ p.parts.count k then 1 else 0 := by
    intro p
    have hle : p.parts.count k ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (count_mul_le_size p k)
    rw [← Finset.card_filter]
    have hfilt : {m ∈ Finset.Icc 1 (n / k) | m ≤ p.parts.count k} =
        Finset.Icc 1 (p.parts.count k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl fun p _ ↦ hcount p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hmk : m * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hm.2
  rw [← Finset.card_filter, card_filter_count_ge_eq_card_partition hk hmk]

/-- For `0 < k`, part `k` occurs exactly once across all partitions of `k` (namely in `(k)`). -/
@[simp]
theorem partCountSum_self {k : ℕ} (hk : 0 < k) : partCountSum k k = 1 := by
  rw [partCountSum_eq_sum_card_partition hk k, Nat.div_self hk, Finset.Icc_self,
    Finset.sum_singleton, one_mul, Nat.sub_self]
  exact Fintype.card_unique

/-- Weighted sum identity $\sum_{k=1}^n k \, S_k(n) = n \, p(n)$ summing total part sizes across
all partitions of `n`. -/
theorem sum_mul_partCountSum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k * partCountSum k n = n * Fintype.card n.Partition := by
  simp_rw [partCountSum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ p : n.Partition, ∑ k ∈ Finset.Icc 1 n, k * p.parts.count k = n := by
    intro p
    have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun k hk ↦ by
      rw [Multiset.mem_toFinset] at hk
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hk, le_of_mem_parts hk⟩
    rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
      rw [Multiset.mem_toFinset] at hk
      rw [Multiset.count_eq_zero.mpr hk, mul_zero])]
    calc
      ∑ k ∈ p.parts.toFinset, k * p.parts.count k
          = ∑ k ∈ p.parts.toFinset, p.parts.count k • k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]
      _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
      _ = n := p.parts_sum
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Explicit Fine–Stanley pair bijection for `1 ≤ k`, exchanging `m` copies of `k` for `k` copies
of `m` between `{pm : n.Partition × ℕ // 1 ≤ pm.2 ∧ pm.2 ≤ pm.1.parts.count k}` and
`{pm : n.Partition × ℕ // pm.2 ∈ pm.1.parts.toFinset ∧ k ≤ pm.1.parts.count pm.2}`. -/
def fineStanleyEquiv {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    {pm : n.Partition × ℕ // 1 ≤ pm.2 ∧ pm.2 ≤ pm.1.parts.count k} ≃
      {pm : n.Partition × ℕ // pm.2 ∈ pm.1.parts.toFinset ∧ k ≤ pm.1.parts.count pm.2} where
  toFun pm :=
    let q : n.Partition :=
      { parts := pm.val.1.parts - Multiset.replicate pm.val.2 k + Multiset.replicate k pm.val.2
        parts_pos := fun hi ↦ by
          rcases Multiset.mem_add.mp hi with hsub | hrep
          · exact pm.val.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hsub)
          · have hxeq : _ = pm.val.2 := (Multiset.mem_replicate.mp hrep).2
            have hm1 := pm.property.1
            omega
        parts_sum := by
          have hle : Multiset.replicate pm.val.2 k ≤ pm.val.1.parts :=
            Multiset.le_count_iff_replicate_le.mp pm.property.2
          have hsum : (pm.val.1.parts - Multiset.replicate pm.val.2 k).sum + pm.val.2 * k = n := by
            simpa [pm.val.1.parts_sum] using congrArg Multiset.sum (Multiset.sub_add_cancel hle)
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm k pm.val.2]
          exact hsum }
    have hcnt : k ≤ q.parts.count pm.val.2 := by
      change k ≤ (pm.val.1.parts - Multiset.replicate pm.val.2 k +
        Multiset.replicate k pm.val.2).count
        pm.val.2
      simp
    have hmem : pm.val.2 ∈ q.parts.toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le hk hcnt))
    ⟨(q, pm.val.2), hmem, hcnt⟩
  invFun qm :=
    let p : n.Partition :=
      { parts := qm.val.1.parts - Multiset.replicate k qm.val.2 + Multiset.replicate qm.val.2 k
        parts_pos := fun hi ↦ by
          rcases Multiset.mem_add.mp hi with hsub | hrep
          · exact qm.val.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hsub)
          · have hxeq : _ = k := (Multiset.mem_replicate.mp hrep).2
            omega
        parts_sum := by
          have hle : Multiset.replicate k qm.val.2 ≤ qm.val.1.parts :=
            Multiset.le_count_iff_replicate_le.mp qm.property.2
          have hsum : (qm.val.1.parts - Multiset.replicate k qm.val.2).sum + k * qm.val.2 = n := by
            simpa [qm.val.1.parts_sum] using congrArg Multiset.sum (Multiset.sub_add_cancel hle)
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm qm.val.2 k]
          exact hsum }
    have hm1 : 1 ≤ qm.val.2 := qm.val.1.parts_pos (Multiset.mem_toFinset.mp qm.property.1)
    have hcnt : qm.val.2 ≤ p.parts.count k := by
      change qm.val.2 ≤
        (qm.val.1.parts - Multiset.replicate k qm.val.2 + Multiset.replicate qm.val.2 k).count k
      simp
    ⟨(p, qm.val.2), hm1, hcnt⟩
  left_inv pm := Subtype.ext <| Prod.ext
    (Nat.Partition.ext <| by
      change pm.val.1.parts - Multiset.replicate pm.val.2 k + Multiset.replicate k pm.val.2 -
          Multiset.replicate k pm.val.2 + Multiset.replicate pm.val.2 k = pm.val.1.parts
      rw [add_tsub_cancel_right,
        Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp pm.property.2)]) rfl
  right_inv qm := Subtype.ext <| Prod.ext
    (Nat.Partition.ext <| by
      change qm.val.1.parts - Multiset.replicate k qm.val.2 + Multiset.replicate qm.val.2 k -
          Multiset.replicate qm.val.2 k + Multiset.replicate k qm.val.2 = qm.val.1.parts
      rw [add_tsub_cancel_right,
        Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp qm.property.2)]) rfl

/-- Parts of the partition component produced by `fineStanleyEquiv`. -/
@[simp]
theorem fineStanleyEquiv_apply_fst_parts {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (pm : {pm : n.Partition × ℕ // 1 ≤ pm.2 ∧ pm.2 ≤ pm.1.parts.count k}) :
    (fineStanleyEquiv hk n pm).val.1.parts =
      pm.val.1.parts - Multiset.replicate pm.val.2 k + Multiset.replicate k pm.val.2 :=
  rfl

/-- Second component preserved by `fineStanleyEquiv`. -/
@[simp]
theorem fineStanleyEquiv_apply_snd {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (pm : {pm : n.Partition × ℕ // 1 ≤ pm.2 ∧ pm.2 ≤ pm.1.parts.count k}) :
    (fineStanleyEquiv hk n pm).val.2 = pm.val.2 :=
  rfl

/-- Parts of the partition component produced by `(fineStanleyEquiv hk n).symm`. -/
@[simp]
theorem fineStanleyEquiv_symm_apply_fst_parts {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (qm : {pm : n.Partition × ℕ // pm.2 ∈ pm.1.parts.toFinset ∧ k ≤ pm.1.parts.count pm.2}) :
    ((fineStanleyEquiv hk n).symm qm).val.1.parts =
      qm.val.1.parts - Multiset.replicate k qm.val.2 + Multiset.replicate qm.val.2 k :=
  rfl

/-- Second component preserved by `(fineStanleyEquiv hk n).symm`. -/
@[simp]
theorem fineStanleyEquiv_symm_apply_snd {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (qm : {pm : n.Partition × ℕ // pm.2 ∈ pm.1.parts.toFinset ∧ k ≤ pm.1.parts.count pm.2}) :
    ((fineStanleyEquiv hk n).symm qm).val.2 = qm.val.2 :=
  rfl

/-- The Fine–Stanley identity in multiset form: for `1 ≤ k`, the total number of occurrences of
part `k` across `n.Partition` equals the sum over `p : n.Partition` of the number of distinct part
sizes appearing at least `k` times in `p`. -/
theorem sum_count_parts_eq_sum_card_filter_count_ge {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∑ p : n.Partition, p.parts.count k) =
      ∑ p : n.Partition, #{m ∈ p.parts.toFinset | k ≤ p.parts.count m} := by
  let A : Finset (n.Partition × ℕ) :=
    Finset.univ.biUnion fun p : n.Partition ↦ (Finset.Icc 1 (p.parts.count k)).image (p, ·)
  let B : Finset (n.Partition × ℕ) :=
    Finset.univ.biUnion fun p : n.Partition ↦
      {m ∈ p.parts.toFinset | k ≤ p.parts.count m}.image (p, ·)
  have hmemA : ∀ pm : n.Partition × ℕ, pm ∈ A ↔ 1 ≤ pm.2 ∧ pm.2 ≤ pm.1.parts.count k := by
    rintro ⟨p, m⟩
    simp [A]
  have hmemB : ∀ pm : n.Partition × ℕ,
      pm ∈ B ↔ pm.2 ∈ pm.1.parts.toFinset ∧ k ≤ pm.1.parts.count pm.2 := by
    rintro ⟨p, m⟩
    simp [B]
  have hcardA : #A = ∑ p : n.Partition, p.parts.count k := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Nat.card_Icc]
      omega
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hcardB : #B = ∑ p : n.Partition, #{m ∈ p.parts.toFinset | k ≤ p.parts.count m} := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hequiv : A ≃ B :=
    (Equiv.subtypeEquivRight hmemA).trans
      ((fineStanleyEquiv hk n).trans (Equiv.subtypeEquivRight hmemB).symm)
  rw [← hcardA, ← hcardB]
  simpa only [Fintype.card_coe] using Fintype.card_congr hequiv

/-- The Fine–Stanley theorem: for `1 ≤ k` and every `n : ℕ`, the sum of `p.partCount k` across
`n.Partition` equals the sum of `p.frequentDistinctCount k`. -/
theorem sum_partCount_eq_sum_frequentDistinctCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∑ p : n.Partition, p.partCount k) = ∑ p : n.Partition, p.frequentDistinctCount k := by
  simp_rw [partCount_apply, frequentDistinctCount_def]
  exact sum_count_parts_eq_sum_card_filter_count_ge hk n

/-! ### Benchmark Evaluations -/

private lemma coe_sort_ge_of_pairwise :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (l : Multiset ℕ).sort (· ≥ ·) = l
  | [], _ => Multiset.sort_zero (· ≥ ·)
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [← Multiset.cons_coe, Multiset.sort_cons a l (· ≥ ·) (by simpa using h.1),
      coe_sort_ge_of_pairwise h.2]

private lemma mk_list_sort_eq {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n)
    (hpair : l.Pairwise (· ≥ ·)) :
    ({ parts := (l : Multiset ℕ)
       parts_pos := fun hi ↦ hpos _ (Multiset.mem_coe.mp hi)
       parts_sum := by simpa using hsum } : Nat.Partition n).parts.sort (· ≥ ·) = l :=
  coe_sort_ge_of_pairwise hpair

private lemma image_sort_parts_four :
    Finset.univ.image (fun μ : Nat.Partition 4 ↦ μ.parts.sort (· ≥ ·)) =
      ({[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} : Finset (List ℕ)) := by
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨μ, rfl⟩
    exact sort_parts_four μ
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, mk_list_sort_eq [4] (by decide) rfl (by decide)⟩
    · exact ⟨_, mk_list_sort_eq [3, 1] (by decide) rfl (by decide)⟩
    · exact ⟨_, mk_list_sort_eq [2, 2] (by decide) rfl (by decide)⟩
    · exact ⟨_, mk_list_sort_eq [2, 1, 1] (by decide) rfl (by decide)⟩
    · exact ⟨_, mk_list_sort_eq [1, 1, 1, 1] (by decide) rfl (by decide)⟩

/-- There are exactly `5` integer partitions of `4`: `[4]`, `[3, 1]`, `[2, 2]`, `[2, 1, 1]`, and
`[1, 1, 1, 1]`. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  have hcard : #(Finset.univ.image (fun μ : Nat.Partition 4 ↦ μ.parts.sort (· ≥ ·))) =
      Fintype.card (Nat.Partition 4) := by
    rw [Finset.card_image_of_injective _ sort_parts_injective, Finset.card_univ]
  rw [← hcard, image_sort_parts_four]
  decide

/-- Across the `5` partitions of `4`, part `1` appears with total multiplicity
`0 + 1 + 0 + 2 + 4 = 7`. -/
theorem partCountSum_one_four : partCountSum 1 4 = 7 := by
  rw [partCountSum_def]
  have hsum : (∑ l ∈ ({[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} : Finset (List ℕ)),
      l.count 1) = ∑ μ : Nat.Partition 4, μ.parts.count 1 := by
    rw [← image_sort_parts_four, Finset.sum_image fun _ _ _ _ h ↦ sort_parts_injective h]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Multiset.coe_count, Multiset.sort_eq]
  rw [← hsum]
  decide

end Nat.Partition

namespace Finset

/-! ### Cancellation Principle for Sign-Reversing Involutions -/

/-- Cancellation principle for sign-reversing involutions: if `ι` is an involution on a finite set
`S` such that `sgn s = 1` on fixed points `{s ∈ S | ι s = s}` and `sgn (ι s) = -sgn s` on
non-fixed points, then `∑ s ∈ S, sgn s` equals the number of fixed points `#{s ∈ S | ι s = s}`. -/
theorem sum_eq_card_fixedPoints_of_signReversing {α : Type*} [DecidableEq α]
    (S : Finset α) (sgn : α → ℤ) (ι : α → α)
    (hmem : ∀ s ∈ S, ι s ∈ S)
    (hinv : ∀ s ∈ S, ι (ι s) = s)
    (hfix : ∀ s ∈ S, ι s = s → sgn s = 1)
    (hrev : ∀ s ∈ S, ι s ≠ s → sgn (ι s) = -sgn s) :
    ∑ s ∈ S, sgn s = #{s ∈ S | ι s = s} := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun s ↦ ι s = s)]
  have hfix_sum : ∑ s ∈ {s ∈ S | ι s = s}, sgn s = #{s ∈ S | ι s = s} := by
    calc
      ∑ s ∈ {s ∈ S | ι s = s}, sgn s = ∑ _ ∈ {s ∈ S | ι s = s}, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_filter] at hs
        exact hfix s hs.1 hs.2
      _ = #{s ∈ S | ι s = s} := by simp
  set N := {s ∈ S | ¬ ι s = s}
  have hnonfix_sum : ∑ s ∈ N, sgn s = 0 := by
    have hbij : ∑ s ∈ N, sgn (ι s) = ∑ s ∈ N, sgn s := by
      refine Finset.sum_nbij ι ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s hs
        simp only [Finset.mem_filter, N] at hs ⊢
        refine ⟨hmem s hs.1, fun h ↦ hs.2 ?_⟩
        calc
          ι s = ι (ι s) := h.symm
          _ = s := hinv s hs.1
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_coe, Finset.mem_filter, N] at hs₁ hs₂
        calc
          s₁ = ι (ι s₁) := (hinv s₁ hs₁.1).symm
          _ = ι (ι s₂) := congrArg ι h
          _ = s₂ := hinv s₂ hs₂.1
      · intro s hs
        simp only [Finset.mem_coe, Set.mem_image, Finset.mem_filter, N] at hs ⊢
        refine ⟨ι s, ⟨hmem s hs.1, fun h ↦ hs.2 ?_⟩, hinv s hs.1⟩
        calc
          ι s = ι (ι s) := h.symm
          _ = s := hinv s hs.1
    have hneg : ∑ s ∈ N, sgn (ι s) = -∑ s ∈ N, sgn s := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      exact hrev s hs.1 hs.2
    omega
  rw [hfix_sum, hnonfix_sum, add_zero]

/-- If `ι` is a fixed-point-free sign-reversing involution on a finite set `S`, then
`∑ s ∈ S, sgn s = 0`. -/
theorem sum_eq_zero_of_fixedPointFree_signReversing {α : Type*}
    (S : Finset α) (sgn : α → ℤ) (ι : α → α)
    (hmem : ∀ s ∈ S, ι s ∈ S)
    (hinv : ∀ s ∈ S, ι (ι s) = s)
    (hfree : ∀ s ∈ S, ι s ≠ s)
    (hrev : ∀ s ∈ S, sgn (ι s) = -sgn s) :
    ∑ s ∈ S, sgn s = 0 := by
  classical
  rw [sum_eq_card_fixedPoints_of_signReversing S sgn ι hmem hinv
    (fun s hs h ↦ absurd h (hfree s hs)) (fun s hs _ ↦ hrev s hs)]
  have hempty : {s ∈ S | ι s = s} = ∅ :=
    Finset.filter_false_of_mem fun s hs ↦ hfree s hs
  simp [hempty]

end Finset

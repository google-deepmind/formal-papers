module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Fibonacci Partition Function

This module develops the foundational theory of the **Fibonacci partition function** $R(n)$
(OEIS A000119), counting representations of a natural number $n$ as a sum of distinct positive
Fibonacci numbers $x_1 < x_2 < \dots < x_s$ ($s \ge 0$). Since $F_0 = 0$ is excluded and
$F_1 = F_2 = 1$, the distinct positive Fibonacci values are $\{F_k : k \ge 2\}$, so representations
correspond bijectively to finite subsets $S \subseteq \mathbb{N}_{\ge 2}$ with
$\sum_{k \in S} F_k = n$.

## Main declarations

* `PaperLib.Nat.fibPartitions`, `PaperLib.Nat.fibPartition`: the finite set and count $R(n)$ of
  Fibonacci partitions of $n$, together with explicit equivalences
  `PaperLib.Nat.fibPartitionsEquivValueSets` (distinct positive Fibonacci value subsets) and
  `PaperLib.Nat.fibPartitionsEquivLists` (strictly increasing lists of positive Fibonacci numbers),
  plus `Nat.card` bridges and concrete small values $R(0), \dots, R(6)$.
* `PaperLib.Nat.fibPartitionsBelow`, `PaperLib.Nat.fibPartitionBelow`: Fibonacci partitions
  restricted to indices $k < M$, stabilization `PaperLib.Nat.fibPartitionBelow_eq_fibPartition` for
  $n < F_M$, vanishing above $F_{M+1} - 2$, and the one-step inclusion-exclusion recurrence
  `PaperLib.Nat.fibPartitionBelow_succ`.
* `PaperLib.Nat.sum_Ico_two_fib`: partial sum identity $\sum_{k=2}^{M-1} F_k = F_{M+1} - 2$ for
  $M \ge 2$.
* `PaperLib.Nat.fibPartition_pos`, `PaperLib.Nat.fibPartition_fib_sub_one`,
  `PaperLib.Nat.fibPartition_fib`: positivity $R(n) > 0$ via Zeckendorf representations,
  minimal-value realization $R(F_m - 1) = 1$, and Carlitz's identity
  $R(F_m) = \lfloor m / 2 \rfloor$
  for $m \ge 2$.
* `PaperLib.Nat.fibPartition_fib_add`, `PaperLib.Nat.fibPartition_fib_add_even`,
  `PaperLib.Nat.fibPartition_fib_add_of_modEq`: single-step, iterated, and same-parity shift
  recurrences expressing $R(F_m + t)$ in terms of $R(t)$ and $R(F_k + t)$.
* `PaperLib.Nat.fibPartitionSum`, `PaperLib.Nat.sum_fibPartitionBelow_range`,
  `PaperLib.Nat.fibPartitionSum_fib_sub_one_le`,
  `PaperLib.Nat.two_pow_le_fibPartitionSum_fib_sub_two`,
  `PaperLib.Nat.sum_Icc_one_fibPartition_fib_add`,
  `PaperLib.Nat.two_mul_sum_Icc_one_fibPartition_fib_add`: the summatory function
  $A(H) = \sum_{n=0}^{H} R(n)$, dyadic bracketing at Fibonacci cutoffs, and short-to-long sum
  comparison identities.

## References

* D. A. Klarner, *Partitions of $N$ into Distinct Fibonacci Numbers*, The Fibonacci Quarterly
  **6** (1968), no. 4, 235–244, `doi:10.1080/00150517.1968.12431215`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge Mathematical Library, Cambridge University
  Press, 1984, `doi:10.1017/cbo9780511608650`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* A. Knopfmacher, R. F. Tichy, S. Wagner, and V. Ziegler, *Graphs, partitions and Fibonacci
  numbers*, Discrete Applied Mathematics **155** (2007), no. 10, 1175–1187,
  `doi:10.1016/j.dam.2006.10.010`.
* A. V. Sills, *Compositions, Partitions, and Fibonacci Numbers*, The Fibonacci Quarterly **49**
  (2011), no. 4, 348–354, `doi:10.1080/00150517.2011.12428035`.
* Michel Dekking, Ad van Loon, *Counting base phi representations*, arXiv:2304.11387 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Canonical definitions and equivalences -/

/-- The finite set of index sets `S ⊆ ℕ` representing `n` as a sum of distinct positive Fibonacci
numbers `F_k` (`k ≥ 2`). Since `k ≤ F_k + 1` for all `k`, every valid index satisfies `k < n + 2`.
-/
def fibPartitions (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico 2 (n + 2)).powerset.filter (fun S ↦ S.sum fib = n)

theorem fibPartitions_def (n : ℕ) :
    fibPartitions n = (Finset.Ico 2 (n + 2)).powerset.filter (fun S ↦ S.sum fib = n) := by
  rfl

@[grind =]
theorem mem_fibPartitions_iff {n : ℕ} {S : Finset ℕ} :
    S ∈ fibPartitions n ↔ (∀ k ∈ S, 2 ≤ k) ∧ S.sum fib = n := by
  simp only [fibPartitions, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_Ico]
  refine ⟨fun ⟨hsub, hsum⟩ ↦ ⟨fun k hk ↦ (hsub hk).1, hsum⟩, fun ⟨h2, hsum⟩ ↦ ⟨?_, hsum⟩⟩
  intro k hk
  refine ⟨h2 k hk, ?_⟩
  have hle : fib k ≤ n := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
  have hkl : k ≤ fib k + 1 := le_fib_add_one k
  omega

@[simp]
theorem fibPartitions_zero : fibPartitions 0 = {∅} := by
  ext S
  simp only [mem_fibPartitions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h2, hsum⟩
    by_contra hne
    obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hpos : 0 < fib k := fib_pos.mpr (by have := h2 k hk; omega)
    have hle : fib k ≤ 0 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
    omega
  · rintro rfl
    simp

private lemma fib_greatestFib_eq_of_exists {x : ℕ} (hx : 0 < x) (hfib : ∃ k, x = fib k) :
    fib (greatestFib x) = x := by
  obtain ⟨k, rfl⟩ := hfib
  match k with
  | 0 => simp at hx
  | 1 =>
    have : greatestFib 1 = 2 := by
      simpa using (greatestFib_fib (n := 2) (by decide))
    simp [this]
  | k + 2 =>
    rw [greatestFib_fib (by omega)]

private lemma two_le_greatestFib_of_pos {x : ℕ} (hx : 0 < x) : 2 ≤ greatestFib x :=
  le_greatestFib.mpr (by rw [fib_two]; exact hx)

/-- Explicit bijection between Fibonacci partition index sets `S ⊆ ℕ_{≥ 2}` of `n` and finite sets
of distinct positive Fibonacci values summing to `n`. -/
def fibPartitionsEquivValueSets (n : ℕ) :
    { S // S ∈ fibPartitions n } ≃
      { T : Finset ℕ // (∀ x ∈ T, 0 < x ∧ ∃ k, x = fib k) ∧ T.sum id = n } where
  toFun S :=
    ⟨S.val.image fib, by
      have hS := mem_fibPartitions_iff.mp S.property
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨fib_pos.mpr (by have := hS.1 k hk; omega), k, rfl⟩
      · rw [Finset.sum_image]
        · exact hS.2
        · intro a ha b hb hab
          exact fib_strictMonoOn.injOn (hS.1 a ha) (hS.1 b hb) hab⟩
  invFun T :=
    ⟨T.val.image greatestFib, by
      rw [mem_fibPartitions_iff]
      refine ⟨?_, ?_⟩
      · intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        exact two_le_greatestFib_of_pos (T.property.1 x hx).1
      · rw [Finset.sum_image]
        · calc
            ∑ x ∈ T.val, fib (greatestFib x) = ∑ x ∈ T.val, x := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              exact fib_greatestFib_eq_of_exists (T.property.1 x hx).1 (T.property.1 x hx).2
            _ = n := T.property.2
        · intro x hx y hy hxy
          have hfx := fib_greatestFib_eq_of_exists (T.property.1 x hx).1 (T.property.1 x hx).2
          have hfy := fib_greatestFib_eq_of_exists (T.property.1 y hy).1 (T.property.1 y hy).2
          rw [← hfx, hxy, hfy]⟩
  left_inv S := by
    apply Subtype.ext
    have hS := mem_fibPartitions_iff.mp S.property
    ext k
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      rw [greatestFib_fib (by have := hS.1 j hj; omega)]
      exact hj
    · intro hk
      exact ⟨fib k, ⟨k, hk, rfl⟩, greatestFib_fib (by have := hS.1 k hk; omega)⟩
  right_inv T := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨k, ⟨y, hy, rfl⟩, rfl⟩
      rw [fib_greatestFib_eq_of_exists (T.property.1 y hy).1 (T.property.1 y hy).2]
      exact hy
    · intro hx
      exact ⟨greatestFib x, ⟨x, hx, rfl⟩, fib_greatestFib_eq_of_exists (T.property.1 x hx).1
        (T.property.1 x hx).2⟩

@[simp]
theorem coe_fibPartitionsEquivValueSets_apply (n : ℕ) (S : { S // S ∈ fibPartitions n }) :
    (fibPartitionsEquivValueSets n S : Finset ℕ) = S.val.image fib := by
  rfl

@[simp]
theorem coe_fibPartitionsEquivValueSets_symm_apply (n : ℕ)
    (T : { T : Finset ℕ // (∀ x ∈ T, 0 < x ∧ ∃ k, x = fib k) ∧ T.sum id = n }) :
    ((fibPartitionsEquivValueSets n).symm T : Finset ℕ) = T.val.image greatestFib := by
  rfl

/-- Explicit bijection between Fibonacci partition index sets of `n` and strictly increasing lists
of positive Fibonacci numbers summing to `n`. -/
def fibPartitionsEquivLists (n : ℕ) :
    { S // S ∈ fibPartitions n } ≃
      { l : List ℕ //
        l.Pairwise (· < ·) ∧ (∀ x ∈ l, 0 < x ∧ ∃ k, x = fib k) ∧ l.sum = n } where
  toFun S :=
    let T := fibPartitionsEquivValueSets n S
    ⟨T.val.sort (· ≤ ·), by
      refine ⟨T.val.sortedLT_sort.pairwise, ?_, ?_⟩
      · intro x hx
        exact T.property.1 x ((Finset.mem_sort (· ≤ ·)).mp hx)
      · calc
          (T.val.sort (· ≤ ·)).sum = (↑(T.val.sort (· ≤ ·)) : Multiset ℕ).sum := rfl
          _ = T.val.val.sum := by rw [Finset.sort_eq]
          _ = T.val.sum id := by simp only [Finset.sum_eq_multiset_sum, Multiset.map_id]
          _ = n := T.property.2⟩
  invFun l :=
    (fibPartitionsEquivValueSets n).symm
      ⟨l.val.toFinset, by
        refine ⟨fun x hx ↦ l.property.2.1 x (List.mem_toFinset.mp hx), ?_⟩
        have hnodup : l.val.Nodup := l.property.1.imp (fun h ↦ ne_of_lt h)
        rw [List.sum_toFinset _ hnodup, List.map_id]
        exact l.property.2.2⟩
  left_inv S := by
    apply Subtype.ext
    have hT : ((fibPartitionsEquivValueSets n S).val.sort (· ≤ ·)).toFinset =
        (fibPartitionsEquivValueSets n S).val := Finset.sort_toFinset _ _
    have hEq :
        (⟨((fibPartitionsEquivValueSets n S).val.sort (· ≤ ·)).toFinset, by
          refine ⟨fun x hx ↦ (fibPartitionsEquivValueSets n S).property.1 x
            ((Finset.mem_sort (· ≤ ·)).mp (List.mem_toFinset.mp hx)), ?_⟩
          rw [hT]
          exact (fibPartitionsEquivValueSets n S).property.2⟩ :
          { T : Finset ℕ // (∀ x ∈ T, 0 < x ∧ ∃ k, x = fib k) ∧ T.sum id = n }) =
        fibPartitionsEquivValueSets n S := Subtype.ext hT
    exact congrArg Subtype.val
      ((congrArg (fibPartitionsEquivValueSets n).symm hEq).trans
        ((fibPartitionsEquivValueSets n).symm_apply_apply S))
  right_inv l := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    have hnodup : l.val.Nodup := l.property.1.imp (fun h ↦ ne_of_lt h)
    have hle : l.val.Pairwise (· ≤ ·) := l.property.1.imp (fun h ↦ le_of_lt h)
    exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hle

@[simp]
theorem coe_fibPartitionsEquivLists_apply (n : ℕ) (S : { S // S ∈ fibPartitions n }) :
    (fibPartitionsEquivLists n S : List ℕ) = (S.val.image fib).sort (· ≤ ·) := by
  rfl

@[simp]
theorem coe_fibPartitionsEquivLists_symm_apply (n : ℕ)
    (l : { l : List ℕ //
      l.Pairwise (· < ·) ∧ (∀ x ∈ l, 0 < x ∧ ∃ k, x = fib k) ∧ l.sum = n }) :
    ((fibPartitionsEquivLists n).symm l : Finset ℕ) = l.val.toFinset.image greatestFib := by
  rfl

/-- The Fibonacci partition function $R(n)$ (OEIS A000119), counting representations of $n$ as a
sum of distinct positive Fibonacci numbers. -/
def fibPartition (n : ℕ) : ℕ :=
  (fibPartitions n).card

theorem fibPartition_def (n : ℕ) : fibPartition n = (fibPartitions n).card := by
  rfl

/-- `PaperLib.Nat.fibPartition n` equals the cardinality of finite sets of distinct positive
Fibonacci numbers summing to `n`. -/
theorem fibPartition_eq_natCard_valueSets (n : ℕ) :
    fibPartition n =
      Nat.card { T : Finset ℕ // (∀ x ∈ T, 0 < x ∧ ∃ k, x = fib k) ∧ T.sum id = n } := by
  rw [fibPartition_def, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (fibPartitionsEquivValueSets n)

/-- `PaperLib.Nat.fibPartition n` equals the cardinality of strictly increasing lists of positive
Fibonacci numbers summing to `n`. -/
theorem fibPartition_eq_natCard_lists (n : ℕ) :
    fibPartition n =
      Nat.card { l : List ℕ //
        l.Pairwise (· < ·) ∧ (∀ x ∈ l, 0 < x ∧ ∃ k, x = fib k) ∧ l.sum = n } := by
  rw [fibPartition_def, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (fibPartitionsEquivLists n)

@[simp]
theorem fibPartition_zero : fibPartition 0 = 1 := by
  simp [fibPartition_def]

@[simp]
theorem fibPartition_one : fibPartition 1 = 1 := by
  decide

/-- Concrete value $R(2) = 1$ (from $2 = F_3$). -/
theorem fibPartition_two : fibPartition 2 = 1 := by
  decide

/-- Concrete value $R(3) = 2$ (from $3 = F_4 = F_2 + F_3$), witnessing values strictly above $1$. -/
theorem fibPartition_three : fibPartition 3 = 2 := by
  decide

/-- Concrete value $R(4) = 1$ (from $4 = F_2 + F_4$), showing together with $R(3) = 2$ that
`PaperLib.Nat.fibPartition` is not monotone. -/
theorem fibPartition_four : fibPartition 4 = 1 := by
  decide

/-- Concrete value $R(5) = 2$ (from $5 = F_5 = F_3 + F_4$). -/
theorem fibPartition_five : fibPartition 5 = 2 := by
  decide

/-- Concrete value $R(6) = 2$ (from $6 = F_2 + F_5 = F_2 + F_3 + F_4$). -/
theorem fibPartition_six : fibPartition 6 = 2 := by
  decide

/-! ### Bounded-index Fibonacci partitions -/

/-- The finite set of Fibonacci partitions of `n` using only indices `k ∈ [2, M)`. -/
def fibPartitionsBelow (M n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico 2 M).powerset.filter (fun S ↦ S.sum fib = n)

/-- The number of Fibonacci partitions of `n` using only indices `k ∈ [2, M)`. -/
def fibPartitionBelow (M n : ℕ) : ℕ :=
  (fibPartitionsBelow M n).card

theorem fibPartitionsBelow_def (M n : ℕ) :
    fibPartitionsBelow M n = (Finset.Ico 2 M).powerset.filter (fun S ↦ S.sum fib = n) := by
  rfl

theorem fibPartitionBelow_def (M n : ℕ) :
    fibPartitionBelow M n = (fibPartitionsBelow M n).card := by
  rfl

@[grind =]
theorem mem_fibPartitionsBelow_iff {M n : ℕ} {S : Finset ℕ} :
    S ∈ fibPartitionsBelow M n ↔ (∀ k ∈ S, 2 ≤ k ∧ k < M) ∧ S.sum fib = n := by
  simp [fibPartitionsBelow, Finset.subset_iff]

@[simp]
theorem fibPartitionsBelow_zero (M : ℕ) : fibPartitionsBelow M 0 = {∅} := by
  ext S
  simp only [mem_fibPartitionsBelow_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h2, hsum⟩
    by_contra hne
    obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hpos : 0 < fib k := fib_pos.mpr (by have := (h2 k hk).1; omega)
    have hle : fib k ≤ 0 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
    omega
  · rintro rfl
    simp

@[simp]
theorem fibPartitionBelow_zero (M : ℕ) : fibPartitionBelow M 0 = 1 := by
  simp [fibPartitionBelow_def]

/-- Bounded-index Fibonacci partitions of `n` form a subset of all Fibonacci partitions of `n`. -/
theorem fibPartitionsBelow_subset_fibPartitions (M n : ℕ) :
    fibPartitionsBelow M n ⊆ fibPartitions n := by
  intro S hS
  rw [mem_fibPartitionsBelow_iff] at hS
  rw [mem_fibPartitions_iff]
  exact ⟨fun k hk ↦ (hS.1 k hk).1, hS.2⟩

/-- Restricting the allowed index set does not increase the number of Fibonacci partitions. -/
theorem fibPartitionBelow_le_fibPartition (M n : ℕ) :
    fibPartitionBelow M n ≤ fibPartition n :=
  Finset.card_le_card (fibPartitionsBelow_subset_fibPartitions M n)

/-- Every Fibonacci partition of `n < F_M` uses only indices strictly below `M`. -/
theorem fibPartitionsBelow_eq_fibPartitions {M n : ℕ} (h : n < fib M) :
    fibPartitionsBelow M n = fibPartitions n := by
  apply Finset.Subset.antisymm (fibPartitionsBelow_subset_fibPartitions M n)
  intro S hS
  rw [mem_fibPartitions_iff] at hS
  rw [mem_fibPartitionsBelow_iff]
  refine ⟨fun k hk ↦ ⟨hS.1 k hk, ?_⟩, hS.2⟩
  have hle : fib k ≤ n := hS.2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
  exact (fib_lt_fib (hS.1 k hk)).mp (lt_of_le_of_lt hle h)

/-- For `n < F_M`, the bounded-index partition count agrees with `PaperLib.Nat.fibPartition n`. -/
theorem fibPartitionBelow_eq_fibPartition {M n : ℕ} (h : n < fib M) :
    fibPartitionBelow M n = fibPartition n := by
  rw [fibPartitionBelow_def, fibPartition_def, fibPartitionsBelow_eq_fibPartitions h]

/-- One-step inclusion-exclusion recurrence for `PaperLib.Nat.fibPartitionBelow`: a partition of
`n` using indices in `[2, M + 1)` either omits `M` or includes `M` (which requires `F_M ≤ n`). -/
theorem fibPartitionBelow_succ {M n : ℕ} (hM : 2 ≤ M) :
    fibPartitionBelow (M + 1) n =
      fibPartitionBelow M n + if fib M ≤ n then fibPartitionBelow M (n - fib M) else 0 := by
  rw [fibPartitionBelow_def, ← Finset.card_filter_add_card_filter_not (fun S ↦ M ∉ S)]
  have hnot :
      (fibPartitionsBelow (M + 1) n).filter (fun S ↦ M ∉ S) = fibPartitionsBelow M n := by
    ext S
    simp only [Finset.mem_filter, mem_fibPartitionsBelow_iff]
    constructor
    · rintro ⟨⟨hbound, hsum⟩, hMnot⟩
      refine ⟨fun k hk ↦ ⟨(hbound k hk).1, ?_⟩, hsum⟩
      have hlt := (hbound k hk).2
      have hne : k ≠ M := fun heq ↦ hMnot (heq ▸ hk)
      omega
    · rintro ⟨hbound, hsum⟩
      exact ⟨⟨fun k hk ↦ ⟨(hbound k hk).1, Nat.lt_succ_of_lt (hbound k hk).2⟩, hsum⟩,
        fun hMin ↦ (lt_irrefl M) (hbound M hMin).2⟩
  rw [hnot, ← fibPartitionBelow_def]
  congr 1
  simp only [not_not]
  split_ifs with hle
  · rw [fibPartitionBelow_def]
    refine Finset.card_bij (fun S _ ↦ S.erase M) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_fibPartitionsBelow_iff] at hS ⊢
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · have hk' := Finset.mem_erase.mp hk
        have hb := hS.1.1 k hk'.2
        omega
      · have hsum : fib M + (S.erase M).sum fib = S.sum fib :=
          Finset.add_sum_erase S fib hS.2
        omega
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : M ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : M ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro T hT
      rw [mem_fibPartitionsBelow_iff] at hT
      have hMnot : M ∉ T := fun hMin ↦ (lt_irrefl M) (hT.1 M hMin).2
      refine ⟨insert M T, ?_, Finset.erase_insert hMnot⟩
      simp only [Finset.mem_filter, mem_fibPartitionsBelow_iff, Finset.mem_insert, true_or,
        and_true]
      refine ⟨?_, ?_⟩
      · intro k hk
        rcases hk with rfl | hkT
        · omega
        · exact ⟨(hT.1 k hkT).1, Nat.lt_succ_of_lt (hT.1 k hkT).2⟩
      · rw [Finset.sum_insert hMnot, hT.2]
        omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hMin
    rw [mem_fibPartitionsBelow_iff] at hS
    have hle' : fib M ≤ n := hS.2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hMin
    exact hle hle'

/-! ### Classical identities and shift recurrences -/

/-- Partial sum identity $\sum_{k=2}^{M-1} F_k = F_{M+1} - 2$ for every $M \ge 2$. -/
theorem sum_Ico_two_fib {M : ℕ} (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Ico 2 M, fib k = fib (M + 1) - 2 := by
  have hsum := fib_succ_eq_succ_sum M
  have hsplit : ∑ k ∈ Finset.range M, fib k =
      (∑ k ∈ Finset.range 2, fib k) + ∑ k ∈ Finset.Ico 2 M, fib k :=
    (Finset.sum_range_add_sum_Ico fib hM).symm
  have hr2 : ∑ k ∈ Finset.range 2, fib k = 1 := by decide
  omega

/-- No sum of distinct Fibonacci numbers with indices in `[2, M)` exceeds `F_{M+1} - 2`. -/
theorem fibPartitionBelow_eq_zero_of_lt {M n : ℕ} (hM : 2 ≤ M) (hn : fib (M + 1) - 2 < n) :
    fibPartitionBelow M n = 0 := by
  rw [fibPartitionBelow_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_fibPartitionsBelow_iff] at hS
  have hsub : S ⊆ Finset.Ico 2 M := by
    intro k hk
    exact Finset.mem_Ico.mpr (hS.1 k hk)
  have hle : n ≤ fib (M + 1) - 2 := by
    calc
      n = S.sum fib := hS.2.symm
      _ ≤ (Finset.Ico 2 M).sum fib := Finset.sum_le_sum_of_subset hsub
      _ = fib (M + 1) - 2 := sum_Ico_two_fib hM
  omega

/-- Every natural number admits at least one Fibonacci partition (via its Zeckendorf
representation). -/
theorem fibPartition_pos (n : ℕ) : 0 < fibPartition n := by
  rw [fibPartition_def, Finset.card_pos]
  refine ⟨n.zeckendorf.toFinset, ?_⟩
  rw [mem_fibPartitions_iff]
  refine ⟨fun k hk ↦ (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.mem_toFinset.mp hk), ?_⟩
  rw [List.sum_toFinset _ (isZeckendorfRep_zeckendorf n).nodup]
  exact sum_zeckendorf_fib n

private lemma fib_eq_fib_sub_two_add_fib_sub_one {n : ℕ} (hn : 2 ≤ n) :
    fib n = fib (n - 2) + fib (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [add_comm 2 k, fib_add_two]

/-- Minimal-value realization: $R(F_m - 1) = 1$ for every $m \ge 2$. -/
theorem fibPartition_fib_sub_one {m : ℕ} (hm : 2 ≤ m) :
    fibPartition (fib m - 1) = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => omega
    | 2 => simp
    | 3 =>
      have : fib 3 - 1 = 1 := by decide
      rw [this, fibPartition_one]
    | k + 4 =>
      have hlt : fib (k + 4) - 1 < fib (k + 4) :=
        Nat.sub_lt (fib_pos.mpr (by omega)) Nat.zero_lt_one
      rw [← fibPartitionBelow_eq_fibPartition hlt]
      rw [fibPartitionBelow_succ (M := k + 3) (by omega)]
      have hzero : fibPartitionBelow (k + 3) (fib (k + 4) - 1) = 0 := by
        apply fibPartitionBelow_eq_zero_of_lt (by omega)
        have hfib4 : 3 ≤ fib (k + 4) := by
          calc
            3 = fib 4 := by decide
            _ ≤ fib (k + 4) := fib_mono (by omega)
        change fib (k + 4) - 2 < fib (k + 4) - 1
        omega
      have hrec : fib (k + 4) = fib (k + 2) + fib (k + 3) := fib_add_two
      have hpos2 : 1 ≤ fib (k + 2) := fib_pos.mpr (by omega)
      have hle : fib (k + 3) ≤ fib (k + 4) - 1 := by omega
      have hsub : fib (k + 4) - 1 - fib (k + 3) = fib (k + 2) - 1 := by omega
      have hlt2 : fib (k + 2) - 1 < fib (k + 3) := by
        have : fib (k + 2) < fib (k + 3) := fib_lt_fib_succ (by omega)
        omega
      rw [hzero, zero_add, ite_eq_left hle, hsub, fibPartitionBelow_eq_fibPartition hlt2]
      exact ih (k + 2) (by omega) (by omega)

/-- Carlitz's theorem: $R(F_m) = \lfloor m / 2 \rfloor$ for every $m \ge 2$. -/
theorem fibPartition_fib {m : ℕ} (hm : 2 ≤ m) :
    fibPartition (fib m) = m / 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => omega
    | 2 => simp
    | 3 =>
      have : fib 3 = 2 := by decide
      rw [this, fibPartition_two]
    | k + 4 =>
      have hlt1 : fib (k + 4) < fib (k + 5) := fib_lt_fib_succ (by omega)
      rw [← fibPartitionBelow_eq_fibPartition hlt1]
      rw [fibPartitionBelow_succ (M := k + 4) (by omega)]
      rw [ite_eq_left le_rfl, Nat.sub_self, fibPartitionBelow_zero]
      rw [fibPartitionBelow_succ (M := k + 3) (by omega)]
      have hzero : fibPartitionBelow (k + 3) (fib (k + 4)) = 0 := by
        apply fibPartitionBelow_eq_zero_of_lt (by omega)
        have hfib4 : 3 ≤ fib (k + 4) := by
          calc
            3 = fib 4 := by decide
            _ ≤ fib (k + 4) := fib_mono (by omega)
        change fib (k + 4) - 2 < fib (k + 4)
        omega
      have hle : fib (k + 3) ≤ fib (k + 4) := fib_le_fib_succ
      have hsub : fib (k + 4) - fib (k + 3) = fib (k + 2) := fib_add_two_sub_fib_add_one
      have hlt2 : fib (k + 2) < fib (k + 3) := fib_lt_fib_succ (by omega)
      rw [hzero, zero_add, ite_eq_left hle, hsub, fibPartitionBelow_eq_fibPartition hlt2]
      rw [ih (k + 2) (by omega) (by omega)]
      omega

/-- Single-step shift recurrence for Fibonacci partitions: for $j \ge 5$ and $0 \le t < F_{j-3}$,
$R(F_j + t) = R(t) + R(F_{j-2} + t)$. -/
theorem fibPartition_fib_add {j t : ℕ} (hj : 5 ≤ j) (ht : t < fib (j - 3)) :
    fibPartition (fib j + t) = fibPartition t + fibPartition (fib (j - 2) + t) := by
  have hrec_j1 : fib (j + 1) = fib (j - 1) + fib j := by
    simpa [Nat.add_sub_cancel] using fib_eq_fib_sub_two_add_fib_sub_one (n := j + 1) (by omega)
  have hrec_j : fib j = fib (j - 2) + fib (j - 1) :=
    fib_eq_fib_sub_two_add_fib_sub_one (by omega)
  have hrec_j1' : fib (j - 1) = fib (j - 3) + fib (j - 2) := by
    simpa [Nat.sub_sub] using fib_eq_fib_sub_two_add_fib_sub_one (n := j - 1) (by omega)
  have hlt_j1 : fib j + t < fib (j + 1) := by
    have _hmono : fib (j - 3) ≤ fib (j - 1) := fib_mono (by omega)
    omega
  rw [← fibPartitionBelow_eq_fibPartition hlt_j1]
  rw [fibPartitionBelow_succ (M := j) (by omega)]
  rw [ite_eq_left (Nat.le_add_right _ _), add_tsub_cancel_left]
  have ht_lt_j : t < fib j := lt_of_lt_of_le ht (fib_mono (by omega))
  rw [fibPartitionBelow_eq_fibPartition ht_lt_j]
  have hj_eq : (j - 1) + 1 = j := by omega
  have hstep := fibPartitionBelow_succ (M := j - 1) (n := fib j + t) (by omega)
  rw [hj_eq] at hstep
  rw [hstep]
  have hzero : fibPartitionBelow (j - 1) (fib j + t) = 0 := by
    apply fibPartitionBelow_eq_zero_of_lt (by omega)
    rw [hj_eq]
    have hfib5 : 5 ≤ fib j := by
      calc
        5 = fib 5 := by decide
        _ ≤ fib j := fib_mono hj
    omega
  have hle : fib (j - 1) ≤ fib j + t := by omega
  have hsub : fib j + t - fib (j - 1) = fib (j - 2) + t := by omega
  have hlt_j1' : fib (j - 2) + t < fib (j - 1) := by omega
  rw [hzero, zero_add, ite_eq_left hle, hsub, fibPartitionBelow_eq_fibPartition hlt_j1', add_comm]

/-- Iterated shift recurrence: for $j \ge 5$, even $\ell \le j - 3$, and $0 \le t < F_{j-\ell-1}$,
$R(F_j + t) = (\ell / 2) R(t) + R(F_{j-\ell} + t)$. -/
theorem fibPartition_fib_add_even {j l t : ℕ} (hj : 5 ≤ j) (hl_even : Even l) (hl : l ≤ j - 3)
    (ht : t < fib (j - l - 1)) :
    fibPartition (fib j + t) = (l / 2) * fibPartition t + fibPartition (fib (j - l) + t) := by
  obtain ⟨r, rfl⟩ := even_iff_exists_two_mul.mp hl_even
  clear hl_even
  rw [Nat.mul_div_cancel_left r two_pos]
  induction r with
  | zero => simp
  | succ r ih =>
    have hr_le : 2 * r ≤ j - 3 := by omega
    have ht_prev : t < fib (j - 2 * r - 1) :=
      lt_of_lt_of_le ht (fib_mono (by omega))
    rw [ih hr_le ht_prev]
    have hstep := fibPartition_fib_add (j := j - 2 * r) (t := t) (by omega)
      (by
        have heq : j - 2 * r - 3 = j - 2 * (r + 1) - 1 := by omega
        rwa [heq])
    have heq2 : j - 2 * r - 2 = j - 2 * (r + 1) := by omega
    rw [hstep, heq2]
    ring

/-- Same-parity shift recurrence: for $3 \le k \le m$ with $m \equiv k \pmod 2$ and
$0 \le t < F_{k-1}$, $R(F_m + t) = \frac{m - k}{2} R(t) + R(F_k + t)$. -/
theorem fibPartition_fib_add_of_modEq {m k t : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    (hpar : m % 2 = k % 2) (ht : t < fib (k - 1)) :
    fibPartition (fib m + t) = ((m - k) / 2) * fibPartition t + fibPartition (fib k + t) := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · simp
  · have hm5 : 5 ≤ m := by omega
    have hl_even : Even (m - k) := Nat.even_iff.mpr (by omega)
    have hl_le : m - k ≤ m - 3 := by omega
    have hsub : m - (m - k) = k := by omega
    have ht' : t < fib (m - (m - k) - 1) := by rwa [hsub]
    simpa [hsub] using fibPartition_fib_add_even hm5 hl_even hl_le ht'

/-! ### Summatory function and short-to-long sum comparisons -/

/-- The summatory Fibonacci partition function $A(H) = \sum_{n=0}^{H} R(n)$. -/
def fibPartitionSum (H : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (H + 1), fibPartition n

theorem fibPartitionSum_def (H : ℕ) :
    fibPartitionSum H = ∑ n ∈ Finset.range (H + 1), fibPartition n := by
  rfl

@[simp]
theorem fibPartitionSum_zero : fibPartitionSum 0 = 1 := by
  simp [fibPartitionSum_def]

/-- One-step recurrence $A(H + 1) = A(H) + R(H + 1)$. -/
theorem fibPartitionSum_succ (H : ℕ) :
    fibPartitionSum (H + 1) = fibPartitionSum H + fibPartition (H + 1) := by
  simp [fibPartitionSum_def, Finset.sum_range_succ]

/-- The summatory Fibonacci partition function `PaperLib.Nat.fibPartitionSum` is monotone. -/
theorem fibPartitionSum_mono : Monotone fibPartitionSum :=
  monotone_nat_of_le_succ fun H ↦ by
    rw [fibPartitionSum_succ]
    exact Nat.le_add_right _ _

/-- The summatory Fibonacci partition function is strictly positive for every `H : ℕ`. -/
theorem fibPartitionSum_pos (H : ℕ) : 0 < fibPartitionSum H :=
  calc
    0 < 1 := Nat.zero_lt_one
    _ = fibPartitionSum 0 := fibPartitionSum_zero.symm
    _ ≤ fibPartitionSum H := fibPartitionSum_mono (Nat.zero_le H)

/-- Separating the $n = 0$ term yields $\sum_{t=1}^{H} R(t) = A(H) - 1$. -/
theorem sum_Icc_one_fibPartition (H : ℕ) :
    ∑ t ∈ Finset.Icc 1 H, fibPartition t = fibPartitionSum H - 1 := by
  have hset : Finset.range (H + 1) = insert 0 (Finset.Icc 1 H) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 H := by simp
  have hsum : fibPartitionSum H = 1 + ∑ t ∈ Finset.Icc 1 H, fibPartition t := by
    rw [fibPartitionSum_def, hset, Finset.sum_insert h0, fibPartition_zero]
  omega

/-- Counting all subsets of `[2, M)` fiberwise by their Fibonacci sum gives
$\sum_{n=0}^{F_{M+1} - 2} R_M(n) = 2^{M - 2}$ for every $M \ge 2$. -/
theorem sum_fibPartitionBelow_range {M : ℕ} (hM : 2 ≤ M) :
    ∑ n ∈ Finset.range (fib (M + 1) - 1), fibPartitionBelow M n = 2 ^ (M - 2) := by
  have hmaps : ∀ S ∈ (Finset.Ico 2 M).powerset,
      S.sum fib ∈ Finset.range (fib (M + 1) - 1) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_range]
    have hle : S.sum fib ≤ fib (M + 1) - 2 := by
      calc
        S.sum fib ≤ (Finset.Ico 2 M).sum fib := Finset.sum_le_sum_of_subset hS
        _ = fib (M + 1) - 2 := sum_Ico_two_fib hM
    have hfib3 : 2 ≤ fib (M + 1) := by
      calc
        2 = fib 3 := by decide
        _ ≤ fib (M + 1) := fib_mono (by omega)
    omega
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_powerset, Nat.card_Ico] at hcard
  simpa [fibPartitionBelow_def, fibPartitionsBelow_def] using hcard.symm

/-- Upper dyadic bound $A(F_M - 1) \le 2^{M - 2}$ for every $M \ge 2$. -/
theorem fibPartitionSum_fib_sub_one_le {M : ℕ} (hM : 2 ≤ M) :
    fibPartitionSum (fib M - 1) ≤ 2 ^ (M - 2) := by
  have hposM : 1 ≤ fib M := fib_pos.mpr (by omega)
  have hadd : fib M - 1 + 1 = fib M := by omega
  have hrec : fib (M + 1) = fib (M - 1) + fib M := by
    simpa [Nat.add_sub_cancel] using fib_eq_fib_sub_two_add_fib_sub_one (n := M + 1) (by omega)
  have hposM1 : 1 ≤ fib (M - 1) := fib_pos.mpr (by omega)
  have hsub : Finset.range (fib M) ⊆ Finset.range (fib (M + 1) - 1) := by
    intro n hn
    rw [Finset.mem_range] at hn ⊢
    omega
  calc
    fibPartitionSum (fib M - 1) = ∑ n ∈ Finset.range (fib M), fibPartition n := by
      rw [fibPartitionSum_def, hadd]
    _ = ∑ n ∈ Finset.range (fib M), fibPartitionBelow M n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      exact (fibPartitionBelow_eq_fibPartition (Finset.mem_range.mp hn)).symm
    _ ≤ ∑ n ∈ Finset.range (fib (M + 1) - 1), fibPartitionBelow M n :=
      Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ (M - 2) := sum_fibPartitionBelow_range hM

/-- Lower dyadic bound $2^{M - 2} \le A(F_{M+1} - 2)$ for every $M \ge 2$. -/
theorem two_pow_le_fibPartitionSum_fib_sub_two {M : ℕ} (hM : 2 ≤ M) :
    2 ^ (M - 2) ≤ fibPartitionSum (fib (M + 1) - 2) := by
  have hfib3 : 2 ≤ fib (M + 1) := by
    calc
      2 = fib 3 := by decide
      _ ≤ fib (M + 1) := fib_mono (by omega)
  have hadd : fib (M + 1) - 2 + 1 = fib (M + 1) - 1 := by omega
  calc
    2 ^ (M - 2) = ∑ n ∈ Finset.range (fib (M + 1) - 1), fibPartitionBelow M n :=
      (sum_fibPartitionBelow_range hM).symm
    _ ≤ ∑ n ∈ Finset.range (fib (M + 1) - 1), fibPartition n :=
      Finset.sum_le_sum fun n _ ↦ fibPartitionBelow_le_fibPartition M n
    _ = fibPartitionSum (fib (M + 1) - 2) := by
      rw [fibPartitionSum_def, hadd]

/-- Short-to-long sum comparison identity: for $3 \le k \le m$ with $m \equiv k \pmod 2$ and
$H < F_{k-1}$,
$\sum_{t=1}^{H} R(F_m + t) = \frac{m - k}{2}(A(H) - 1) + \sum_{t=1}^{H} R(F_k + t)$. -/
theorem sum_Icc_one_fibPartition_fib_add {m k H : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    (hpar : m % 2 = k % 2) (hH : H < fib (k - 1)) :
    ∑ t ∈ Finset.Icc 1 H, fibPartition (fib m + t) =
      ((m - k) / 2) * (fibPartitionSum H - 1) +
        ∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) := by
  calc
    ∑ t ∈ Finset.Icc 1 H, fibPartition (fib m + t) =
        ∑ t ∈ Finset.Icc 1 H,
          (((m - k) / 2) * fibPartition t + fibPartition (fib k + t)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      exact fibPartition_fib_add_of_modEq hk hkm hpar
        (lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 hH)
    _ = (∑ t ∈ Finset.Icc 1 H, ((m - k) / 2) * fibPartition t) +
          ∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) := Finset.sum_add_distrib
    _ = ((m - k) / 2) * (∑ t ∈ Finset.Icc 1 H, fibPartition t) +
          ∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) := by rw [← Finset.mul_sum]
    _ = ((m - k) / 2) * (fibPartitionSum H - 1) +
          ∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) := by rw [sum_Icc_one_fibPartition]

/-- Division-free form of `PaperLib.Nat.sum_Icc_one_fibPartition_fib_add`:
$2 \sum_{t=1}^{H} R(F_m + t) = (m - k)(A(H) - 1) + 2 \sum_{t=1}^{H} R(F_k + t)$. -/
theorem two_mul_sum_Icc_one_fibPartition_fib_add {m k H : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    (hpar : m % 2 = k % 2) (hH : H < fib (k - 1)) :
    2 * ∑ t ∈ Finset.Icc 1 H, fibPartition (fib m + t) =
      (m - k) * (fibPartitionSum H - 1) +
        2 * ∑ t ∈ Finset.Icc 1 H, fibPartition (fib k + t) := by
  rw [sum_Icc_one_fibPartition_fib_add hk hkm hpar hH, mul_add, ← mul_assoc]
  have h2 : 2 * ((m - k) / 2) = m - k := by omega
  rw [h2]

end PaperLib.Nat

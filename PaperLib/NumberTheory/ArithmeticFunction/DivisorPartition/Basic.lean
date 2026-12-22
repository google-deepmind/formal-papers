module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Multiset.Sort
public import Mathlib.NumberTheory.Divisors

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisor-Chain Integer Partitions

Combinatorial theory of divisor-chain integer partitions and their counting and summatory
functions under standard Lean axioms:
- **Divisor-chain predicates**: `Nat.Partition.IsDivisorChain` ($a_{i+1} \mid a_i$ in descending
  order) and `Nat.Partition.IsDistinctDivisorChain` ($a_{i+1} \mid a_i$ and $a_{i+1} < a_i$).
- **Partition finsets, counts, and partial sums**: `Nat.divisorChainPartitions`,
  `Nat.distinctDivisorChainPartitions`, `Nat.strictDivisorChainPartitions`,
  `Nat.divisorChainCount` ($f(n)$), `Nat.distinctDivisorChainCount` ($a(n)$),
  `Nat.strictDivisorChainCount` ($b(n)$, without part $1$), `Nat.distinctDivisorChainSum`
  ($A(x)$), and `Nat.strictDivisorChainSum` ($B(x)$).
- **Exact recurrences and monotonicity**: $a(n) = b(n) + b(n - 1)$,
  $A(x) = B(x) + B(x - 1) + 1$ ($x \ge 1$), divisor recurrences for $f(n)$, $b(n)$, and $a(n)$,
  prime evaluation $b(p) = 1$, positivity and strict monotonicity of $f(n)$ for $n \ge 1$, and
  nonnegativity and monotonicity of $A(x)$ and $B(x)$.

## Main declarations

`Nat.Partition.IsDivisorChain`, `Nat.Partition.isDivisorChain_def`,
`Nat.Partition.isDivisorChain_iff`, `Nat.Partition.instDecidablePredIsDivisorChain`,
`Nat.Partition.isDivisorChain_zero`, `Nat.Partition.isDivisorChain_one`,
`Nat.Partition.isDivisorChain_indiscrete`, `Nat.Partition.isDivisorChain_iff_exists_list`,
`Nat.Partition.IsDistinctDivisorChain`, `Nat.Partition.isDistinctDivisorChain_def`,
`Nat.Partition.isDistinctDivisorChain_iff`,
`Nat.Partition.instDecidablePredIsDistinctDivisorChain`,
`Nat.Partition.isDistinctDivisorChain_zero`, `Nat.Partition.isDistinctDivisorChain_one`,
`Nat.Partition.isDistinctDivisorChain_indiscrete`,
`Nat.Partition.isDistinctDivisorChain_iff_isChain_lt`,
`Nat.Partition.isDistinctDivisorChain_iff_exists_list`,
`Nat.divisorChainPartitions`, `Nat.divisorChainPartitions_def`,
`Nat.distinctDivisorChainPartitions`, `Nat.distinctDivisorChainPartitions_def`,
`Nat.strictDivisorChainPartitions`, `Nat.strictDivisorChainPartitions_def`,
`Nat.mem_divisorChainPartitions`, `Nat.mem_distinctDivisorChainPartitions`,
`Nat.mem_strictDivisorChainPartitions`, `Nat.divisorChainCount`, `Nat.divisorChainCount_def`,
`Nat.distinctDivisorChainCount`, `Nat.distinctDivisorChainCount_def`,
`Nat.strictDivisorChainCount`, `Nat.strictDivisorChainCount_def`,
`Nat.distinctDivisorChainSum`, `Nat.distinctDivisorChainSum_def`,
`Nat.strictDivisorChainSum`, `Nat.strictDivisorChainSum_def`,
`Nat.divisorChainCount_zero`, `Nat.divisorChainCount_one`, `Nat.divisorChainCount_two`,
`Nat.distinctDivisorChainCount_zero`, `Nat.distinctDivisorChainCount_one`,
`Nat.distinctDivisorChainCount_two`, `Nat.strictDivisorChainCount_zero`,
`Nat.strictDivisorChainCount_one`, `Nat.strictDivisorChainCount_two`,
`Nat.strictDivisorChainSum_of_lt_one`, `Nat.distinctDivisorChainSum_of_lt_one`,
`Nat.strictDivisorChainSum_natCast`, `Nat.distinctDivisorChainSum_natCast`,
`Nat.strictDivisorChainSum_nonneg`, `Nat.strictDivisorChainSum_mono`,
`Nat.distinctDivisorChainSum_nonneg`, `Nat.distinctDivisorChainSum_mono`,
`Nat.distinctDivisorChainCount_eq_add`, `Nat.distinctDivisorChainSum_eq_strict`,
`Nat.divisorChainCount_eq_sum_divisors`, `Nat.strictDivisorChainCount_eq_sum_divisors`,
`Nat.distinctDivisorChainCount_eq_sum_divisors_strict`, `Nat.strictDivisorChainCount_prime`,
`Nat.divisorChainCount_pos`, `Nat.divisorChainCount_monotone`, `Nat.divisorChainCount_lt_succ`,
`Nat.divisorChainCount_strictMono_of_one_lt`.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### 1. Divisor-chain predicates on `Nat.Partition` -/

namespace Nat.Partition

private lemma isChain_dvd_pairwise_ge {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hc : l.IsChain fun a b ↦ b ∣ a) : l.Pairwise (· ≥ ·) := by
  rw [← List.isChain_iff_pairwise]
  exact hc.imp_of_mem_imp fun a _ ha _ hdvd ↦ Nat.le_of_dvd (hpos a ha) hdvd

private lemma sort_ge_eq_of_pairwise_ge {l : List ℕ} {s : Multiset ℕ} (hs : (l : Multiset ℕ) = s)
    (hpair : l.Pairwise (· ≥ ·)) : s.sort (· ≥ ·) = l :=
  (Multiset.coe_eq_coe.1 (by rw [Multiset.sort_eq, hs])).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hpair

private lemma parts_ne_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) (p : Partition n) :
    p.parts ≠ 0 := fun h0 ↦ by have h := p.parts_sum; rw [h0, Multiset.sum_zero] at h; omega

private lemma sort_parts_ne_nil_of_one_le {n : ℕ} (hn : 1 ≤ n) (p : Partition n) :
    p.parts.sort (· ≥ ·) ≠ [] := fun h0 ↦ parts_ne_zero_of_one_le hn p (by
  rw [← Multiset.sort_eq p.parts (· ≥ ·)]
  exact congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) h0)

/-- A partition `p : Nat.Partition n` is a *divisor-chain partition* if its parts sorted in
descending order `a₁ ≥ a₂ ≥ ... ≥ aᵣ` satisfy `aᵢ₊₁ ∣ aᵢ` at every step. -/
def IsDivisorChain {n : ℕ} (p : Nat.Partition n) : Prop :=
  (p.parts.sort (· ≥ ·)).IsChain fun a b ↦ b ∣ a

/-- Unfolded equality for `Nat.Partition.IsDivisorChain`. -/
theorem isDivisorChain_def {n : ℕ} (p : Nat.Partition n) :
    p.IsDivisorChain = ((p.parts.sort (· ≥ ·)).IsChain fun a b ↦ b ∣ a) := by rfl

/-- Characterization of `Nat.Partition.IsDivisorChain` via `Multiset.sort (· ≥ ·)`. -/
theorem isDivisorChain_iff {n : ℕ} {p : Nat.Partition n} :
    p.IsDivisorChain ↔ (p.parts.sort (· ≥ ·)).IsChain fun a b ↦ b ∣ a := by rfl

/-- Decidability of `Nat.Partition.IsDivisorChain`. -/
instance instDecidablePredIsDivisorChain {n : ℕ} :
    DecidablePred (IsDivisorChain (n := n)) := fun p ↦
  decidable_of_iff
    (∀ i : Fin ((p.parts.sort (· ≥ ·)).length - 1),
      (p.parts.sort (· ≥ ·))[i.val + 1] ∣ (p.parts.sort (· ≥ ·))[i.val])
    (by
      rw [isDivisorChain_iff, List.isChain_iff_getElem]
      exact ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.val (by omega)⟩)

/-- The unique partition of `0` is a divisor-chain partition. -/
@[simp] theorem isDivisorChain_zero (p : Nat.Partition 0) : p.IsDivisorChain := by
  rw [isDivisorChain_iff, p.partition_zero_parts, Multiset.sort_zero]; exact .nil

/-- The unique partition of `1` is a divisor-chain partition. -/
@[simp] theorem isDivisorChain_one (p : Nat.Partition 1) : p.IsDivisorChain := by
  rw [isDivisorChain_iff, p.partition_one_parts, Multiset.sort_singleton]; exact .singleton 1

/-- Every indiscrete partition `{n}` is a divisor-chain partition. -/
@[simp] theorem isDivisorChain_indiscrete (n : ℕ) : (indiscrete n).IsDivisorChain := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact isDivisorChain_zero _
  · rw [isDivisorChain_iff, indiscrete_parts hn, Multiset.sort_singleton]; exact .singleton n

/-- A partition `p` is a divisor-chain partition if and only if there exists a list `l`
representing `p.parts` whose consecutive entries satisfy `b ∣ a`. -/
theorem isDivisorChain_iff_exists_list {n : ℕ} {p : Nat.Partition n} :
    p.IsDivisorChain ↔
      ∃ l : List ℕ, (l : Multiset ℕ) = p.parts ∧ l.IsChain fun a b ↦ b ∣ a := by
  constructor
  · intro hp; exact ⟨p.parts.sort (· ≥ ·), Multiset.sort_eq _ _, hp⟩
  · rintro ⟨l, hl, hchain⟩
    have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ p.parts_pos (hl ▸ Multiset.mem_coe.2 hx)
    rw [isDivisorChain_iff, sort_ge_eq_of_pairwise_ge hl (isChain_dvd_pairwise_ge hpos hchain)]
    exact hchain

/-- A partition `p : Nat.Partition n` is a *distinct divisor-chain partition* if its parts are
pairwise distinct (`p.parts.Nodup`) and form a divisor chain. -/
def IsDistinctDivisorChain {n : ℕ} (p : Nat.Partition n) : Prop :=
  p.parts.Nodup ∧ p.IsDivisorChain

/-- Unfolded equality for `Nat.Partition.IsDistinctDivisorChain`. -/
theorem isDistinctDivisorChain_def {n : ℕ} (p : Nat.Partition n) :
    p.IsDistinctDivisorChain = (p.parts.Nodup ∧ p.IsDivisorChain) := by rfl

/-- Characterization of `Nat.Partition.IsDistinctDivisorChain`. -/
theorem isDistinctDivisorChain_iff {n : ℕ} {p : Nat.Partition n} :
    p.IsDistinctDivisorChain ↔ p.parts.Nodup ∧ p.IsDivisorChain := by rfl

/-- Decidability of `Nat.Partition.IsDistinctDivisorChain`. -/
instance instDecidablePredIsDistinctDivisorChain {n : ℕ} :
    DecidablePred (IsDistinctDivisorChain (n := n)) := fun p ↦
  decidable_of_iff (p.parts.Nodup ∧ p.IsDivisorChain) isDistinctDivisorChain_iff.symm

/-- The unique partition of `0` is a distinct divisor-chain partition. -/
@[simp] theorem isDistinctDivisorChain_zero (p : Nat.Partition 0) : p.IsDistinctDivisorChain :=
  ⟨by simp, isDivisorChain_zero p⟩

/-- The unique partition of `1` is a distinct divisor-chain partition. -/
@[simp] theorem isDistinctDivisorChain_one (p : Nat.Partition 1) : p.IsDistinctDivisorChain :=
  ⟨by simp, isDivisorChain_one p⟩

/-- Every indiscrete partition `{n}` is a distinct divisor-chain partition. -/
@[simp] theorem isDistinctDivisorChain_indiscrete (n : ℕ) :
    (indiscrete n).IsDistinctDivisorChain := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact isDistinctDivisorChain_zero _
  · exact ⟨by simp [indiscrete_parts hn], isDivisorChain_indiscrete n⟩

private lemma isChain_dvd_and_lt_iff_nodup_of_pairwise_ge :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) →
      ((l.IsChain fun a b ↦ b ∣ a ∧ b < a) ↔ l.Nodup ∧ l.IsChain fun a b ↦ b ∣ a)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hpair => by
    have hpair_bt := (List.pairwise_cons.1 hpair).2
    have hge : b ≤ a := (List.pairwise_cons.1 hpair).1 b List.mem_cons_self
    rw [List.isChain_cons_cons, List.isChain_cons_cons,
      isChain_dvd_and_lt_iff_nodup_of_pairwise_ge hpair_bt]
    constructor
    · rintro ⟨⟨hdvd, hlt⟩, hnod_bt, hc_bt⟩
      refine ⟨List.nodup_cons.2 ⟨fun ha_mem ↦ ?_, hnod_bt⟩, hdvd, hc_bt⟩
      rcases List.mem_cons.1 ha_mem with rfl | ha_t
      · omega
      · have hba := (List.pairwise_cons.1 hpair_bt).1 a ha_t; omega
    · rintro ⟨hnod, hdvd, hc_bt⟩
      have hnod' := List.nodup_cons.1 hnod
      have hne : a ≠ b := fun heq ↦ hnod'.1 (heq ▸ List.mem_cons_self)
      exact ⟨⟨hdvd, lt_of_le_of_ne hge (Ne.symm hne)⟩, hnod'.2, hc_bt⟩

/-- A partition `p` is a distinct divisor-chain partition if and only if its descending sorted
parts form a chain under `b ∣ a ∧ b < a`. -/
theorem isDistinctDivisorChain_iff_isChain_lt {n : ℕ} {p : Nat.Partition n} :
    p.IsDistinctDivisorChain ↔
      (p.parts.sort (· ≥ ·)).IsChain fun a b ↦ b ∣ a ∧ b < a := by
  have hnod : p.parts.Nodup ↔ (p.parts.sort (· ≥ ·)).Nodup := by
    nth_rw 1 [← Multiset.sort_eq p.parts (· ≥ ·)]; exact Multiset.coe_nodup
  rw [isDistinctDivisorChain_iff, hnod,
    isChain_dvd_and_lt_iff_nodup_of_pairwise_ge (Multiset.pairwise_sort _ _)]; rfl

/-- A partition `p` is a distinct divisor-chain partition if and only if there exists a list `l`
representing `p.parts` whose consecutive entries satisfy `b ∣ a ∧ b < a`. -/
theorem isDistinctDivisorChain_iff_exists_list {n : ℕ} {p : Nat.Partition n} :
    p.IsDistinctDivisorChain ↔
      ∃ l : List ℕ, (l : Multiset ℕ) = p.parts ∧ l.IsChain fun a b ↦ b ∣ a ∧ b < a := by
  constructor
  · intro hp; exact ⟨p.parts.sort (· ≥ ·), Multiset.sort_eq _ _,
      isDistinctDivisorChain_iff_isChain_lt.1 hp⟩
  · rintro ⟨l, hl, hchain⟩
    have hpair : l.Pairwise (· ≥ ·) := by
      rw [← List.isChain_iff_pairwise]; exact hchain.imp fun _ _ h ↦ h.2.le
    rw [isDistinctDivisorChain_iff_isChain_lt, sort_ge_eq_of_pairwise_ge hl hpair]; exact hchain

end Nat.Partition

/-! ### 2. Partition finsets, counting functions, and partial sums -/

namespace Nat

open Nat.Partition

/-- The finset of divisor-chain partitions of `n : ℕ`. -/
def divisorChainPartitions (n : ℕ) : Finset (Partition n) :=
  Finset.univ.filter Partition.IsDivisorChain

/-- Unfolded equality for `Nat.divisorChainPartitions`. -/
theorem divisorChainPartitions_def (n : ℕ) :
    divisorChainPartitions n = Finset.univ.filter Partition.IsDivisorChain := by rfl

/-- The finset of distinct divisor-chain partitions of `n : ℕ`. -/
def distinctDivisorChainPartitions (n : ℕ) : Finset (Partition n) :=
  Finset.univ.filter Partition.IsDistinctDivisorChain

/-- Unfolded equality for `Nat.distinctDivisorChainPartitions`. -/
theorem distinctDivisorChainPartitions_def (n : ℕ) :
    distinctDivisorChainPartitions n =
      Finset.univ.filter Partition.IsDistinctDivisorChain := by rfl

/-- The finset of strict divisor-chain partitions of `n : ℕ` (without part `1`). -/
def strictDivisorChainPartitions (n : ℕ) : Finset (Partition n) :=
  (distinctDivisorChainPartitions n).filter fun p ↦ 1 ∉ p.parts

/-- Unfolded equality for `Nat.strictDivisorChainPartitions`. -/
theorem strictDivisorChainPartitions_def (n : ℕ) :
    strictDivisorChainPartitions n =
      (distinctDivisorChainPartitions n).filter fun p ↦ 1 ∉ p.parts := by rfl

/-- Membership characterization for `Nat.divisorChainPartitions`. -/
@[simp] theorem mem_divisorChainPartitions {n : ℕ} {p : Partition n} :
    p ∈ divisorChainPartitions n ↔ p.IsDivisorChain := by simp [divisorChainPartitions]

/-- Membership characterization for `Nat.distinctDivisorChainPartitions`. -/
@[simp] theorem mem_distinctDivisorChainPartitions {n : ℕ} {p : Partition n} :
    p ∈ distinctDivisorChainPartitions n ↔ p.IsDistinctDivisorChain := by
  simp [distinctDivisorChainPartitions]

/-- Membership characterization for `Nat.strictDivisorChainPartitions`. -/
@[simp] theorem mem_strictDivisorChainPartitions {n : ℕ} {p : Partition n} :
    p ∈ strictDivisorChainPartitions n ↔ p.IsDistinctDivisorChain ∧ 1 ∉ p.parts := by
  simp [strictDivisorChainPartitions]

/-- The number `f(n)` of divisor-chain partitions of `n : ℕ`. -/
def divisorChainCount (n : ℕ) : ℕ := #(divisorChainPartitions n)

/-- Unfolded equality for `Nat.divisorChainCount`. -/
theorem divisorChainCount_def (n : ℕ) :
    divisorChainCount n = #(divisorChainPartitions n) := by rfl

/-- The number `a(n)` of distinct divisor-chain partitions of `n : ℕ`. -/
def distinctDivisorChainCount (n : ℕ) : ℕ := #(distinctDivisorChainPartitions n)

/-- Unfolded equality for `Nat.distinctDivisorChainCount`. -/
theorem distinctDivisorChainCount_def (n : ℕ) :
    distinctDivisorChainCount n = #(distinctDivisorChainPartitions n) := by rfl

/-- The number `b(n)` of distinct divisor-chain partitions of `n : ℕ` without part `1`. -/
def strictDivisorChainCount (n : ℕ) : ℕ := #(strictDivisorChainPartitions n)

/-- Unfolded equality for `Nat.strictDivisorChainCount`. -/
theorem strictDivisorChainCount_def (n : ℕ) :
    strictDivisorChainCount n = #(strictDivisorChainPartitions n) := by rfl

/-- Partial sum `A(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} a(n)` of distinct divisor-chain counts. -/
noncomputable def distinctDivisorChainSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (distinctDivisorChainCount n : ℝ)

/-- Unfolded equality for `Nat.distinctDivisorChainSum`. -/
theorem distinctDivisorChainSum_def (x : ℝ) :
    distinctDivisorChainSum x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (distinctDivisorChainCount n : ℝ) := by rfl

/-- Partial sum `B(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} b(n)` of strict divisor-chain counts. -/
noncomputable def strictDivisorChainSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (strictDivisorChainCount n : ℝ)

/-- Unfolded equality for `Nat.strictDivisorChainSum`. -/
theorem strictDivisorChainSum_def (x : ℝ) :
    strictDivisorChainSum x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (strictDivisorChainCount n : ℝ) := by rfl

private lemma card_eq_one_of_unique_mem {α : Type*} [Unique α] {s : Finset α}
    (hs : ∀ x, x ∈ s) : #s = 1 := by
  have : s = {default} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hs default, fun x _ ↦ Unique.eq_default x⟩
  rw [this, Finset.card_singleton]

/-- Base value `divisorChainCount 0 = 1`. -/
@[simp] theorem divisorChainCount_zero : divisorChainCount 0 = 1 :=
  card_eq_one_of_unique_mem fun p ↦ mem_divisorChainPartitions.2 (isDivisorChain_zero p)

/-- Base value `divisorChainCount 1 = 1`. -/
@[simp] theorem divisorChainCount_one : divisorChainCount 1 = 1 :=
  card_eq_one_of_unique_mem fun p ↦ mem_divisorChainPartitions.2 (isDivisorChain_one p)

/-- Base value `distinctDivisorChainCount 0 = 1`. -/
@[simp] theorem distinctDivisorChainCount_zero : distinctDivisorChainCount 0 = 1 :=
  card_eq_one_of_unique_mem fun p ↦
    mem_distinctDivisorChainPartitions.2 (isDistinctDivisorChain_zero p)

/-- Base value `distinctDivisorChainCount 1 = 1`. -/
@[simp] theorem distinctDivisorChainCount_one : distinctDivisorChainCount 1 = 1 :=
  card_eq_one_of_unique_mem fun p ↦
    mem_distinctDivisorChainPartitions.2 (isDistinctDivisorChain_one p)

/-- Base value `strictDivisorChainCount 0 = 1`. -/
@[simp] theorem strictDivisorChainCount_zero : strictDivisorChainCount 0 = 1 :=
  card_eq_one_of_unique_mem fun p ↦ by simp

/-- Base value `strictDivisorChainCount 1 = 0`. -/
@[simp] theorem strictDivisorChainCount_one : strictDivisorChainCount 1 = 0 := by
  have hemp : strictDivisorChainPartitions 1 = ∅ := by ext p; simp
  rw [strictDivisorChainCount_def, hemp, Finset.card_empty]

/-- For `x < 1`, the partial sum `strictDivisorChainSum x` vanishes. -/
@[simp] theorem strictDivisorChainSum_of_lt_one {x : ℝ} (hx : x < 1) :
    strictDivisorChainSum x = 0 := by
  rw [strictDivisorChainSum_def, Nat.floor_eq_zero.2 hx, Icc_eq_empty (by omega), sum_empty]

/-- For `x < 1`, the partial sum `distinctDivisorChainSum x` vanishes. -/
@[simp] theorem distinctDivisorChainSum_of_lt_one {x : ℝ} (hx : x < 1) :
    distinctDivisorChainSum x = 0 := by
  rw [distinctDivisorChainSum_def, Nat.floor_eq_zero.2 hx, Icc_eq_empty (by omega), sum_empty]

/-- Evaluation of `strictDivisorChainSum` at a natural number. -/
@[simp] theorem strictDivisorChainSum_natCast (n : ℕ) :
    strictDivisorChainSum (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (strictDivisorChainCount k : ℝ) := by
  rw [strictDivisorChainSum_def, Nat.floor_natCast]

/-- Evaluation of `distinctDivisorChainSum` at a natural number. -/
@[simp] theorem distinctDivisorChainSum_natCast (n : ℕ) :
    distinctDivisorChainSum (n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (distinctDivisorChainCount k : ℝ) := by
  rw [distinctDivisorChainSum_def, Nat.floor_natCast]

/-- `strictDivisorChainSum` is everywhere nonnegative. -/
theorem strictDivisorChainSum_nonneg (x : ℝ) : 0 ≤ strictDivisorChainSum x := by
  rw [strictDivisorChainSum_def]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `strictDivisorChainSum` is monotone increasing on `ℝ`. -/
theorem strictDivisorChainSum_mono : Monotone strictDivisorChainSum := fun _ _ hxy ↦ by
  rw [strictDivisorChainSum_def, strictDivisorChainSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) fun _ _ _ ↦ Nat.cast_nonneg _

/-- `distinctDivisorChainSum` is everywhere nonnegative. -/
theorem distinctDivisorChainSum_nonneg (x : ℝ) : 0 ≤ distinctDivisorChainSum x := by
  rw [distinctDivisorChainSum_def]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `distinctDivisorChainSum` is monotone increasing on `ℝ`. -/
theorem distinctDivisorChainSum_mono : Monotone distinctDivisorChainSum := fun _ _ hxy ↦ by
  rw [distinctDivisorChainSum_def, distinctDivisorChainSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) fun _ _ _ ↦ Nat.cast_nonneg _

/-! ### 3. Exact structural recurrences and monotonicity -/

private lemma sort_cons_one_of_partition {m : ℕ} (q : Partition m) :
    (1 ::ₘ q.parts).sort (· ≥ ·) = q.parts.sort (· ≥ ·) ++ [1] := by
  refine sort_ge_eq_of_pairwise_ge ?_ ?_
  · simp only [← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_singleton]
    rw [add_comm, Multiset.singleton_add]
  · rw [List.pairwise_append]
    refine ⟨Multiset.pairwise_sort _ _, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.1 hy]; exact q.parts_pos ((Multiset.mem_sort _).1 hx)

private lemma isChain_dvd_append_one_iff {l : List ℕ} :
    ((l ++ [1]).IsChain fun a b ↦ b ∣ a) ↔ l.IsChain fun a b ↦ b ∣ a := by
  rw [List.isChain_append]; simp

/-- **1-part decomposition**: for `1 ≤ n`, `a(n) = b(n) + b(n - 1)`. -/
theorem distinctDivisorChainCount_eq_add {n : ℕ} (hn : 1 ≤ n) :
    distinctDivisorChainCount n =
      strictDivisorChainCount n + strictDivisorChainCount (n - 1) := by
  rw [distinctDivisorChainCount_def, strictDivisorChainCount_def, strictDivisorChainCount_def]
  have hsplit : #(distinctDivisorChainPartitions n) =
      #((distinctDivisorChainPartitions n).filter fun p ↦ 1 ∉ p.parts) +
      #((distinctDivisorChainPartitions n).filter fun p ↦ 1 ∈ p.parts) := by
    simpa [add_comm] using
      (Finset.card_filter_add_card_filter_not (s := distinctDivisorChainPartitions n)
        (p := fun p ↦ 1 ∈ p.parts)).symm
  rw [hsplit]; congr 1
  refine Finset.card_nbij'
    (fun p ↦ if hp : 1 ∈ p.parts then partitionWithPartEquiv (by decide) hn ⟨p, hp⟩ else default)
    (fun q ↦ ((partitionWithPartEquiv (by decide) hn).symm q).val) ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_filter.1 (mem_coe.1 hp) with ⟨hp_dist, hp1⟩
    dsimp only; rw [dite_eq_left hp1, mem_coe, mem_strictDivisorChainPartitions]
    set q := partitionWithPartEquiv (by decide : 1 ≤ 1) hn ⟨p, hp1⟩
    have hparts : p.parts = 1 ::ₘ q.parts := (Multiset.cons_erase hp1).symm
    have hnod : p.parts.Nodup ↔ 1 ∉ q.parts ∧ q.parts.Nodup := by rw [hparts, Multiset.nodup_cons]
    have hc : p.IsDivisorChain ↔ q.IsDivisorChain := by
      rw [isDivisorChain_iff, isDivisorChain_iff, hparts, sort_cons_one_of_partition,
        isChain_dvd_append_one_iff]
    rw [mem_distinctDivisorChainPartitions, isDistinctDivisorChain_iff] at hp_dist
    exact ⟨⟨(hnod.1 hp_dist.1).2, hc.1 hp_dist.2⟩, (hnod.1 hp_dist.1).1⟩
  · intro q hq; rw [mem_coe, mem_strictDivisorChainPartitions] at hq
    set p := ((partitionWithPartEquiv (by decide : 1 ≤ 1) hn).symm q).val
    have hp1 : 1 ∈ p.parts := ((partitionWithPartEquiv (by decide : 1 ≤ 1) hn).symm q).property
    have hparts : p.parts = 1 ::ₘ q.parts := by simp [p]
    dsimp only; rw [mem_coe, mem_filter, mem_distinctDivisorChainPartitions,
      isDistinctDivisorChain_iff]
    refine ⟨⟨?_, ?_⟩, hp1⟩
    · rw [hparts, Multiset.nodup_cons]; exact ⟨hq.2, hq.1.1⟩
    · rw [isDivisorChain_iff, hparts, sort_cons_one_of_partition, isChain_dvd_append_one_iff]
      exact hq.1.2
  · intro p hp; have hp1 : 1 ∈ p.parts := (mem_filter.1 (mem_coe.1 hp)).2
    dsimp only; rw [dite_eq_left hp1]
    exact congrArg Subtype.val ((partitionWithPartEquiv (by decide : 1 ≤ 1) hn).left_inv ⟨p, hp1⟩)
  · intro q _
    have hp1 : 1 ∈ ((partitionWithPartEquiv (by decide : 1 ≤ 1) hn).symm q).val.parts :=
      ((partitionWithPartEquiv (by decide : 1 ≤ 1) hn).symm q).property
    dsimp only; rw [dite_eq_left hp1]
    exact (partitionWithPartEquiv (by decide : 1 ≤ 1) hn).right_inv q

private lemma floor_sub_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : ⌊x - 1⌋₊ = ⌊x⌋₊ - 1 := by
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  refine le_antisymm ?_ ?_
  · rw [← Nat.lt_succ_iff, Nat.floor_lt (sub_nonneg.2 hx)]
    have hlt := Nat.lt_floor_add_one x
    have hcast : ((⌊x⌋₊ - 1 + 1 : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) := by rw [Nat.sub_add_cancel h1]
    linarith
  · rw [Nat.le_floor_iff (sub_nonneg.2 hx), Nat.cast_sub h1, Nat.cast_one]
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ x)]

/-- **Partial-sum relation**: for `1 ≤ x`, `A(x) = B(x) + B(x - 1) + 1`. -/
theorem distinctDivisorChainSum_eq_strict {x : ℝ} (hx : 1 ≤ x) :
    distinctDivisorChainSum x = strictDivisorChainSum x + strictDivisorChainSum (x - 1) + 1 := by
  set N := ⌊x⌋₊; have hN : 1 ≤ N := (Nat.one_le_floor_iff x).2 hx
  rw [distinctDivisorChainSum_def, strictDivisorChainSum_def, strictDivisorChainSum_def,
    floor_sub_one_of_one_le hx]
  have hcongr : ∑ n ∈ Icc 1 N, (distinctDivisorChainCount n : ℝ) =
      ∑ n ∈ Icc 1 N, ((strictDivisorChainCount n : ℝ) +
        (strictDivisorChainCount (n - 1) : ℝ)) :=
    sum_congr rfl fun n hn ↦ by exact_mod_cast distinctDivisorChainCount_eq_add (mem_Icc.1 hn).1
  rw [hcongr, sum_add_distrib]
  have hnb : ∑ n ∈ Icc 1 N, (strictDivisorChainCount (n - 1) : ℝ) =
      ∑ m ∈ Icc 0 (N - 1), (strictDivisorChainCount m : ℝ) :=
    sum_nbij' (· - 1) (· + 1)
      (fun n hn ↦ mem_Icc.2 ⟨by omega, by have := mem_Icc.1 hn; omega⟩)
      (fun m hm ↦ mem_Icc.2 ⟨by omega, by have := mem_Icc.1 hm; omega⟩)
      (fun n hn ↦ by have := mem_Icc.1 hn; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  rw [hnb, ← add_sum_erase _ _ (mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩)]
  have herase : (Icc 0 (N - 1)).erase 0 = Icc 1 (N - 1) := by
    ext m; simp only [mem_erase, mem_Icc]; omega
  rw [herase, strictDivisorChainCount_zero, Nat.cast_one]; linarith

private lemma isChain_dvd_all_dvd_getLast :
    ∀ {l : List ℕ} (hne : l ≠ []), l.IsChain (fun a b ↦ b ∣ a) → ∀ x ∈ l, l.getLast hne ∣ x
  | [a], _, _, x, hx => by rw [List.mem_singleton.1 hx]; simp
  | _ :: b :: t, _, hc, x, hx => by
    have hbt := List.isChain_cons_cons.1 hc
    have ih := isChain_dvd_all_dvd_getLast (List.cons_ne_nil b t) hbt.2
    rw [List.getLast_cons (List.cons_ne_nil b t)]
    exact (List.mem_cons.1 hx).elim (fun h ↦ h ▸ (ih b List.mem_cons_self).trans hbt.1) (ih x)

private lemma chain_mul_sort_eq {q_parts : Multiset ℕ} {d : ℕ} (hpos : ∀ x ∈ q_parts, 0 < x) :
    (d ::ₘ q_parts.map (d * ·)).sort (· ≥ ·) = (q_parts.sort (· ≥ ·)).map (d * ·) ++ [d] := by
  refine sort_ge_eq_of_pairwise_ge ?_ ?_
  · rw [← Multiset.coe_add, ← Multiset.map_coe, Multiset.sort_eq, Multiset.coe_singleton,
      add_comm, Multiset.singleton_add]
  · rw [List.pairwise_append]
    refine ⟨(Multiset.pairwise_sort q_parts (· ≥ ·)).map _
      (fun _ _ h ↦ Nat.mul_le_mul_left d h), List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.1 hy]; rcases List.mem_map.1 hx with ⟨z, hz, rfl⟩
    exact Nat.le_mul_of_pos_right d (hpos z ((Multiset.mem_sort _).1 hz))

private lemma isChain_dvd_mul_append_iff {d : ℕ} (hd : 0 < d) :
    ∀ l : List ℕ, ((l.map (d * ·) ++ [d]).IsChain fun a b ↦ b ∣ a) ↔
      l.IsChain fun a b ↦ b ∣ a
  | [] => by simp
  | [_] => by simp
  | _ :: y :: t => by
    have ih := isChain_dvd_mul_append_iff hd (y :: t)
    simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at ih ⊢
    rw [Nat.mul_dvd_mul_iff_left hd, ih]

private def chainPushDivisor {n d : ℕ} (hd : d ∈ n.divisors) (q : Partition (n / d - 1)) :
    Partition n where
  parts := d ::ₘ q.parts.map (d * ·)
  parts_pos hx := (Multiset.mem_cons.1 hx).elim (fun h ↦ h ▸ Nat.pos_of_mem_divisors hd)
    fun hx' ↦ by rcases Multiset.mem_map.1 hx' with ⟨y, hy, rfl⟩
                 exact Nat.mul_pos (Nat.pos_of_mem_divisors hd) (q.parts_pos hy)
  parts_sum := by
    obtain ⟨hd_dvd, hn0⟩ := Nat.mem_divisors.1 hd
    have hd_pos := Nat.pos_of_mem_divisors hd
    have hq_sum : (q.parts.map (d * ·)).sum = d * (n / d - 1) := by
      rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum]
    have hquot : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd) hd_pos
    rw [Multiset.sum_cons, hq_sum]
    calc d + d * (n / d - 1) = d * (1 + (n / d - 1)) := by ring
      _ = d * (n / d) := by rw [Nat.add_sub_cancel' hquot]
      _ = n := Nat.mul_div_cancel' hd_dvd

private def chainPopDivisor {n : ℕ} (hn : 1 ≤ n) (p : Partition n)
    (hc : p.IsDivisorChain) : Σ d : ℕ, Partition (n / d - 1) :=
  let l := p.parts.sort (· ≥ ·)
  have hl_ne : l ≠ [] := sort_parts_ne_nil_of_one_le hn p
  let d := l.getLast hl_ne
  have hd_mem : d ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).1 (List.getLast_mem hl_ne)
  have hd_pos : 0 < d := p.parts_pos hd_mem
  have hd_all : ∀ x ∈ p.parts, d ∣ x := fun x hx ↦
    isChain_dvd_all_dvd_getLast hl_ne hc x ((Multiset.mem_sort (· ≥ ·)).2 hx)
  ⟨d, {
    parts := (p.parts.erase d).map (· / d)
    parts_pos := fun hy ↦ by
      rcases Multiset.mem_map.1 hy with ⟨x, hx, rfl⟩
      have hx_mem := Multiset.mem_of_mem_erase hx
      exact Nat.div_pos (Nat.le_of_dvd (p.parts_pos hx_mem) (hd_all x hx_mem)) hd_pos
    parts_sum := by
      have herase : (p.parts.erase d).sum + d = n := by
        have hsum := congrArg Multiset.sum (Multiset.cons_erase hd_mem)
        rw [Multiset.sum_cons, p.parts_sum] at hsum; omega
      have hmul : ((p.parts.erase d).map (· / d)).map (d * ·) = p.parts.erase d := by
        rw [Multiset.map_map]
        exact (Multiset.map_congr rfl fun x hx ↦
          Nat.mul_div_cancel' (hd_all x (Multiset.mem_of_mem_erase hx))).trans (Multiset.map_id _)
      have hsum_er : (p.parts.erase d).sum = n - d := by omega
      have hsum_mul : d * ((p.parts.erase d).map (· / d)).sum = n - d := by
        have h1 := congrArg Multiset.sum hmul
        rw [Multiset.sum_map_mul_left, Multiset.map_id'] at h1; rw [h1, hsum_er]
      have hd_dvd : d ∣ n := p.parts_sum ▸ Multiset.dvd_sum hd_all
      have hnd : n - d = d * (n / d - 1) := by
        calc n - d = d * (n / d) - d := by rw [Nat.mul_div_cancel' hd_dvd]
          _ = d * (n / d - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hnd] at hsum_mul; exact Nat.eq_of_mul_eq_mul_left hd_pos hsum_mul
  }⟩

private lemma chainPopDivisor_fst_mem_divisors {n : ℕ} (hn : 1 ≤ n) (p : Partition n)
    (hc : p.IsDivisorChain) : (chainPopDivisor hn p hc).1 ∈ n.divisors := by
  dsimp only [chainPopDivisor]
  have hdvd : (p.parts.sort (· ≥ ·)).getLast (sort_parts_ne_nil_of_one_le hn p) ∣ n := by
    have hsum : (p.parts.sort (· ≥ ·)).getLast (sort_parts_ne_nil_of_one_le hn p) ∣ p.parts.sum :=
      Multiset.dvd_sum fun x hx ↦
        isChain_dvd_all_dvd_getLast _ hc x ((Multiset.mem_sort (· ≥ ·)).2 hx)
    rwa [p.parts_sum] at hsum
  exact Nat.mem_divisors.2 ⟨hdvd, by omega⟩

private lemma chainPushDivisor_isDivisorChain {n d : ℕ} (hd : d ∈ n.divisors)
    {q : Partition (n / d - 1)} (hq : q.IsDivisorChain) :
    (chainPushDivisor hd q).IsDivisorChain := by
  rw [isDivisorChain_iff, show (chainPushDivisor hd q).parts = d ::ₘ q.parts.map (d * ·) from rfl,
    chain_mul_sort_eq (fun _ h ↦ q.parts_pos h),
    isChain_dvd_mul_append_iff (Nat.pos_of_mem_divisors hd)]
  exact hq

private lemma chainPopDivisor_isDivisorChain {n : ℕ} (hn : 1 ≤ n) (p : Partition n)
    (hc : p.IsDivisorChain) : (chainPopDivisor hn p hc).2.IsDivisorChain := by
  set l := p.parts.sort (· ≥ ·); have hl_ne := sort_parts_ne_nil_of_one_le hn p
  set d := l.getLast hl_ne
  have hd_pos := p.parts_pos ((Multiset.mem_sort _).1 (List.getLast_mem hl_ne))
  have hl_split : l.dropLast ++ [d] = l := List.dropLast_append_getLast hl_ne
  have herase_coe : (l.dropLast : Multiset ℕ) = p.parts.erase d := by
    have hcons : d ::ₘ (l.dropLast : Multiset ℕ) = p.parts := by
      rw [← Multiset.sort_eq p.parts (· ≥ ·)]
      change d ::ₘ (l.dropLast : Multiset ℕ) = (l : Multiset ℕ)
      nth_rw 2 [← hl_split]
      rw [← Multiset.singleton_add, add_comm, ← Multiset.coe_singleton, ← Multiset.coe_add]
    rw [← hcons, Multiset.erase_cons_head]
  have hdl_chain : (l.dropLast.map (· / d)).IsChain fun a b ↦ b ∣ a := by
    rw [List.isChain_map]
    refine (hc.prefix l.dropLast_prefix).imp_of_mem_imp fun a b ha hb hdvd ↦ ?_
    have ha_dvd := isChain_dvd_all_dvd_getLast hl_ne hc a (l.dropLast_subset ha)
    have hb_dvd := isChain_dvd_all_dvd_getLast hl_ne hc b (l.dropLast_subset hb)
    exact (Nat.mul_dvd_mul_iff_left hd_pos).1
      (by rwa [Nat.mul_div_cancel' ha_dvd, Nat.mul_div_cancel' hb_dvd])
  refine isDivisorChain_iff_exists_list.2 ⟨l.dropLast.map (· / d), ?_, hdl_chain⟩
  have hparts : (chainPopDivisor hn p hc).2.parts = (p.parts.erase d).map (· / d) := rfl
  rw [hparts, ← herase_coe, Multiset.map_coe]

private lemma sigma_partition_ext {f : ℕ → ℕ} {a b : Σ d : ℕ, Partition (f d)}
    (h1 : a.1 = b.1) (h2 : a.2.parts = b.2.parts) : a = b := by
  rcases a with ⟨d₁, p₁⟩; rcases b with ⟨d₂, p₂⟩; dsimp only at h1 h2; subst h1
  exact congrArg (Sigma.mk d₁) (Partition.ext h2)

private lemma chainPopDivisor_push {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (hd : d ∈ n.divisors)
    (q : Partition (n / d - 1)) (hq : q.IsDivisorChain) :
    chainPopDivisor hn (chainPushDivisor hd q) (chainPushDivisor_isDivisorChain hd hq) =
      ⟨d, q⟩ := by
  have hd_pos := Nat.pos_of_mem_divisors hd; set p := chainPushDivisor hd q
  have hsort : p.parts.sort (· ≥ ·) = (q.parts.sort (· ≥ ·)).map (d * ·) ++ [d] :=
    chain_mul_sort_eq (fun _ h ↦ q.parts_pos h)
  have hd_eq : (chainPopDivisor hn p (chainPushDivisor_isDivisorChain hd hq)).1 = d := by
    dsimp only [chainPopDivisor]
    exact Option.some.inj (by rw [← List.getLast?_eq_some_getLast, hsort, List.getLast?_concat])
  refine sigma_partition_ext hd_eq ?_
  dsimp only [chainPopDivisor] at hd_eq ⊢; rw [hd_eq]
  change ((d ::ₘ q.parts.map (d * ·)).erase d).map (· / d) = q.parts
  rw [Multiset.erase_cons_head, Multiset.map_map]
  exact (Multiset.map_congr rfl fun x _ ↦
    Nat.mul_div_cancel_left x hd_pos).trans (Multiset.map_id _)

private lemma chainPushDivisor_pop {n : ℕ} (hn : 1 ≤ n) (p : Partition n)
    (hc : p.IsDivisorChain) :
    chainPushDivisor (chainPopDivisor_fst_mem_divisors hn p hc)
      (chainPopDivisor hn p hc).2 = p := by
  set l := p.parts.sort (· ≥ ·); have hl_ne := sort_parts_ne_nil_of_one_le hn p
  set d := l.getLast hl_ne
  have hd_mem : d ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).1 (List.getLast_mem hl_ne)
  have hd_all : ∀ x ∈ p.parts, d ∣ x := fun x hx ↦
    isChain_dvd_all_dvd_getLast hl_ne hc x ((Multiset.mem_sort (· ≥ ·)).2 hx)
  ext : 1; dsimp only [chainPushDivisor, chainPopDivisor]; rw [Multiset.map_map]
  have hmap : (p.parts.erase d).map ((d * ·) ∘ (· / d)) = p.parts.erase d :=
    (Multiset.map_congr rfl fun x hx ↦
      Nat.mul_div_cancel' (hd_all x (Multiset.mem_of_mem_erase hx))).trans (Multiset.map_id _)
  rw [hmap, Multiset.cons_erase hd_mem]

/-- **Divisor recurrence for `f(n)`**: for `1 ≤ n`,
`divisorChainCount n = ∑ d ∈ n.divisors, divisorChainCount (n / d - 1)`. -/
theorem divisorChainCount_eq_sum_divisors {n : ℕ} (hn : 1 ≤ n) :
    divisorChainCount n = ∑ d ∈ n.divisors, divisorChainCount (n / d - 1) := by
  rw [divisorChainCount_def]; simp_rw [divisorChainCount_def]; rw [← Finset.card_sigma]
  refine Finset.card_nbij'
    (fun p ↦ if hc : p.IsDivisorChain then chainPopDivisor hn p hc else ⟨0, default⟩)
    (fun x ↦ if hx : x.1 ∈ n.divisors then chainPushDivisor hx x.2 else default) ?_ ?_ ?_ ?_
  · intro p hp; have hc := mem_divisorChainPartitions.1 (mem_coe.1 hp)
    dsimp only; rw [dite_eq_left hc, mem_coe, mem_sigma, mem_divisorChainPartitions]
    exact ⟨chainPopDivisor_fst_mem_divisors hn p hc, chainPopDivisor_isDivisorChain hn p hc⟩
  · intro x hx; rcases mem_sigma.1 (mem_coe.1 hx) with ⟨hd, hq⟩
    dsimp only; rw [dite_eq_left hd, mem_coe, mem_divisorChainPartitions]
    exact chainPushDivisor_isDivisorChain hd (mem_divisorChainPartitions.1 hq)
  · intro p hp; have hc := mem_divisorChainPartitions.1 (mem_coe.1 hp)
    dsimp only; rw [dite_eq_left hc, dite_eq_left (chainPopDivisor_fst_mem_divisors hn p hc)]
    exact chainPushDivisor_pop hn p hc
  · intro x hx; rcases mem_sigma.1 (mem_coe.1 hx) with ⟨hd, hq⟩
    have hc_push := chainPushDivisor_isDivisorChain hd (mem_divisorChainPartitions.1 hq)
    dsimp only; rw [dite_eq_left hd, dite_eq_left hc_push]
    exact chainPopDivisor_push hn x.1 hd x.2 (mem_divisorChainPartitions.1 hq)

/-- **Divisor recurrence for `b(n)`**: for `1 ≤ n`,
`strictDivisorChainCount n = ∑ d ∈ n.divisors.erase 1, strictDivisorChainCount (n / d - 1)`. -/
theorem strictDivisorChainCount_eq_sum_divisors {n : ℕ} (hn : 1 ≤ n) :
    strictDivisorChainCount n =
      ∑ d ∈ n.divisors.erase 1, strictDivisorChainCount (n / d - 1) := by
  rw [strictDivisorChainCount_def]; simp_rw [strictDivisorChainCount_def]
  rw [← Finset.card_sigma]
  refine Finset.card_nbij'
    (fun p ↦ if hc : p.IsDivisorChain then chainPopDivisor hn p hc else ⟨0, default⟩)
    (fun x ↦ if hx : x.1 ∈ n.divisors then chainPushDivisor hx x.2 else default) ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_strictDivisorChainPartitions.1 (mem_coe.1 hp) with ⟨⟨hp_nod, hc⟩, hp1⟩
    dsimp only; rw [dite_eq_left hc, mem_coe, mem_sigma, mem_strictDivisorChainPartitions]
    set l := p.parts.sort (· ≥ ·); have hl_ne := sort_parts_ne_nil_of_one_le hn p
    set d := l.getLast hl_ne
    have hd_mem : d ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).1 (List.getLast_mem hl_ne)
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hp1 (h1 ▸ hd_mem)
    have hq_nod : ((p.parts.erase d).map (· / d)).Nodup :=
      (hp_nod.erase d).map_on fun x hx y hy hxy ↦ by
        have hx' := isChain_dvd_all_dvd_getLast hl_ne hc x
          ((Multiset.mem_sort (· ≥ ·)).2 (Multiset.mem_of_mem_erase hx))
        have hy' := isChain_dvd_all_dvd_getLast hl_ne hc y
          ((Multiset.mem_sort (· ≥ ·)).2 (Multiset.mem_of_mem_erase hy))
        rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', hxy]
    have hq_not1 : 1 ∉ (p.parts.erase d).map (· / d) := fun h1 ↦ by
      rcases Multiset.mem_map.1 h1 with ⟨x, hx, hxdiv⟩
      have hd_dvd := isChain_dvd_all_dvd_getLast hl_ne hc x
        ((Multiset.mem_sort (· ≥ ·)).2 (Multiset.mem_of_mem_erase hx))
      have hx_eq : x = d := by
        calc x = d * (x / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d := by rw [hxdiv, mul_one]
      rw [hx_eq] at hx
      have hcnt1 := Multiset.count_pos.2 hx; rw [Multiset.count_erase_self] at hcnt1
      have hcnt2 := Multiset.count_pos.2 hd_mem
      have hle := Multiset.nodup_iff_count_le_one.1 hp_nod d; omega
    exact ⟨mem_erase.2 ⟨hd_ne1, chainPopDivisor_fst_mem_divisors hn p hc⟩,
      ⟨hq_nod, chainPopDivisor_isDivisorChain hn p hc⟩, hq_not1⟩
  · intro x hx; rcases mem_sigma.1 (mem_coe.1 hx) with ⟨hd_er, hq_mem⟩
    obtain ⟨hd_ne1, hd⟩ := mem_erase.1 hd_er
    obtain ⟨⟨hq_nod, hq_c⟩, hq1⟩ := mem_strictDivisorChainPartitions.1 hq_mem
    have hd_pos := Nat.pos_of_mem_divisors hd
    dsimp only; rw [dite_eq_left hd, mem_coe, mem_strictDivisorChainPartitions,
      isDistinctDivisorChain_iff]
    refine ⟨⟨?_, chainPushDivisor_isDivisorChain hd hq_c⟩, ?_⟩
    · change (x.1 ::ₘ x.2.parts.map (x.1 * ·)).Nodup; rw [Multiset.nodup_cons]
      refine ⟨fun hmem ↦ ?_, hq_nod.map fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h⟩
      rcases Multiset.mem_map.1 hmem with ⟨y, hy, hdy⟩
      exact hq1 (Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hdy : x.1 * y = x.1 * 1) ▸ hy)
    · change 1 ∉ x.1 ::ₘ x.2.parts.map (x.1 * ·); rw [Multiset.mem_cons]
      rintro (h1 | hmem)
      · exact hd_ne1 h1.symm
      · rcases Multiset.mem_map.1 hmem with ⟨y, _, hdy⟩
        exact hd_ne1 (Nat.eq_one_of_dvd_one ⟨y, hdy.symm⟩)
  · intro p hp; have hc := (mem_strictDivisorChainPartitions.1 (mem_coe.1 hp)).1.2
    dsimp only; rw [dite_eq_left hc, dite_eq_left (chainPopDivisor_fst_mem_divisors hn p hc)]
    exact chainPushDivisor_pop hn p hc
  · intro x hx; rcases mem_sigma.1 (mem_coe.1 hx) with ⟨hd_er, hq_mem⟩
    have hd := (mem_erase.1 hd_er).2
    have hq_c := (mem_strictDivisorChainPartitions.1 hq_mem).1.2
    dsimp only; rw [dite_eq_left hd, dite_eq_left (chainPushDivisor_isDivisorChain hd hq_c)]
    exact chainPopDivisor_push hn x.1 hd x.2 hq_c

/-- **Divisor recurrence for `a(n)` in terms of `b`**: for `1 ≤ n`,
`distinctDivisorChainCount n = ∑ d ∈ n.divisors, strictDivisorChainCount (n / d - 1)`. -/
theorem distinctDivisorChainCount_eq_sum_divisors_strict {n : ℕ} (hn : 1 ≤ n) :
    distinctDivisorChainCount n =
      ∑ d ∈ n.divisors, strictDivisorChainCount (n / d - 1) := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.2 (by omega)
  rw [distinctDivisorChainCount_eq_add hn, strictDivisorChainCount_eq_sum_divisors hn,
    ← Finset.add_sum_erase _ _ h1, Nat.div_one, add_comm]

/-- For every prime `p`, `strictDivisorChainCount p = 1` (witnessed by `{p}`). -/
theorem strictDivisorChainCount_prime {p : ℕ} (hp : p.Prime) :
    strictDivisorChainCount p = 1 := by
  rw [strictDivisorChainCount_eq_sum_divisors hp.one_le, hp.divisors,
    erase_insert (by simp [hp.ne_one.symm]), sum_singleton, Nat.div_self hp.pos,
    Nat.sub_self, strictDivisorChainCount_zero]

/-- Base value `strictDivisorChainCount 2 = 1`. -/
@[simp] theorem strictDivisorChainCount_two : strictDivisorChainCount 2 = 1 :=
  strictDivisorChainCount_prime Nat.prime_two

/-- Base value `distinctDivisorChainCount 2 = 1`. -/
@[simp] theorem distinctDivisorChainCount_two : distinctDivisorChainCount 2 = 1 := by
  rw [distinctDivisorChainCount_eq_add (by decide : 1 ≤ 2), strictDivisorChainCount_two,
    show 2 - 1 = 1 by rfl, strictDivisorChainCount_one]

/-- Base value `divisorChainCount 2 = 2`. -/
@[simp] theorem divisorChainCount_two : divisorChainCount 2 = 2 := by
  rw [divisorChainCount_eq_sum_divisors (by decide : 1 ≤ 2),
    Nat.prime_two.divisors, sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp

/-- Positivity of `divisorChainCount n` for all `n : ℕ`. -/
theorem divisorChainCount_pos (n : ℕ) : 0 < divisorChainCount n := by
  rw [divisorChainCount_def]
  exact Finset.card_pos.2
    ⟨indiscrete n, mem_divisorChainPartitions.2 (isDivisorChain_indiscrete n)⟩

private def consOnePartition {n : ℕ} (p : Partition n) : Partition (n + 1) where
  parts := 1 ::ₘ p.parts
  parts_pos hx := (Multiset.mem_cons.1 hx).elim (· ▸ Nat.zero_lt_one) p.parts_pos
  parts_sum := by simp [p.parts_sum, add_comm]

private lemma consOnePartition_inj {n : ℕ} : Function.Injective (consOnePartition (n := n)) :=
  fun _ _ h ↦ Partition.ext <| (Multiset.cons_inj_right (a := 1)).1 <| congrArg Partition.parts h

private lemma consOnePartition_isDivisorChain {n : ℕ} {p : Partition n}
    (hp : p.IsDivisorChain) : (consOnePartition p).IsDivisorChain := by
  rw [isDivisorChain_iff]
  change ((1 ::ₘ p.parts).sort (· ≥ ·)).IsChain fun a b ↦ b ∣ a
  rw [sort_cons_one_of_partition, isChain_dvd_append_one_iff]; exact hp

private lemma divisorChainCount_le_succ (n : ℕ) :
    divisorChainCount n ≤ divisorChainCount (n + 1) := by
  rw [divisorChainCount_def, divisorChainCount_def]
  exact Finset.card_le_card_of_injOn consOnePartition
    (fun p hp ↦ mem_coe.2 (mem_divisorChainPartitions.2
      (consOnePartition_isDivisorChain (mem_divisorChainPartitions.1 (mem_coe.1 hp)))))
    fun _ _ _ _ h ↦ consOnePartition_inj h

/-- Monotonicity of `divisorChainCount` on `ℕ`. -/
theorem divisorChainCount_monotone : Monotone divisorChainCount :=
  monotone_nat_of_le_succ divisorChainCount_le_succ

/-- Strict step inequality: `divisorChainCount n < divisorChainCount (n + 1)` for `1 ≤ n`. -/
theorem divisorChainCount_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    divisorChainCount n < divisorChainCount (n + 1) := by
  rw [divisorChainCount_def, divisorChainCount_def,
    ← Finset.card_image_of_injective (divisorChainPartitions n) consOnePartition_inj]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro q hq; rcases mem_image.1 hq with ⟨p, hp, rfl⟩
    exact mem_divisorChainPartitions.2
      (consOnePartition_isDivisorChain (mem_divisorChainPartitions.1 hp))
  · intro heq
    have hind : indiscrete (n + 1) ∈ (divisorChainPartitions n).image consOnePartition := by
      rw [heq]; exact mem_divisorChainPartitions.2 (isDivisorChain_indiscrete (n + 1))
    rcases mem_image.1 hind with ⟨p, _, hp⟩
    have h1 : 1 ∈ (indiscrete (n + 1)).parts := by rw [← hp]; exact Multiset.mem_cons_self _ _
    rw [indiscrete_parts (by omega), Multiset.mem_singleton] at h1; omega

/-- Strict monotonicity of `divisorChainCount` on `{n : ℕ | 1 ≤ n}`. -/
theorem divisorChainCount_strictMono_of_one_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    divisorChainCount m < divisorChainCount n :=
  lt_of_lt_of_le (divisorChainCount_lt_succ hm) (divisorChainCount_monotone hmn)

end Nat

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Extremal Partition Statistics and Alternating Binomial Finite Differences

This module develops basic extremal and distinct-part statistics on integer partitions
`Nat.Partition n`, proves their conjugation symmetries via Young diagrams, and establishes
alternating binomial finite-difference identities over arbitrary commutative rings:

- **Extremal and distinct-part statistics (`Nat.Partition`)**:
  Defines `Nat.Partition.smallestPart`, `Nat.Partition.largestPart`,
  `Nat.Partition.numDistinctParts`, and `Nat.Partition.distinctPartSizes` directly on
  `Nat.Partition n`. Establishes positivity, membership, extremal characterizations, evaluations on
  `Nat.Partition.indiscrete` and `TauCeti.Nat.Partition.ones`, and the characterization of
  single-part-size partitions `distinctPartSizes n 1` via `Nat.divisors` and
  `ArithmeticFunction.sigma 1`.
- **Conjugation symmetry (`Nat.Partition`)**:
  Identifies `p.largestPart` with `(YoungDiagram.ofPartition p).rowLen 0`, deduces
  `p.conjugate.largestPart = p.parts.card` and `p.conjugate.parts.card = p.largestPart`, and
  proves `p.conjugate.numDistinctParts = p.numDistinctParts` via the corner-cell bijection of a
  Young diagram.
- **Alternating binomial finite-difference identities (`Nat`, `Polynomial`)**:
  Proves the backward-difference binomial identity
  $\sum_{m=0}^{v} (-1)^m \binom{v}{m} \binom{y - m}{k} = \mathbf{1}_{v \le k} \binom{y - v}{k - v}$
  for $v \le y$ over any commutative ring $R$, together with vanishing of the $v$-th alternating
  binomial difference on polynomials of degree strictly less than $v$.

## Main declarations

- `Nat.Partition.smallestPart`, `Nat.Partition.smallestPart_def`,
  `Nat.Partition.smallestPart_zero`, `Nat.Partition.smallestPart_eq_zero_iff`,
  `Nat.Partition.smallestPart_pos`, `Nat.Partition.smallestPart_mem_parts`,
  `Nat.Partition.smallestPart_le_of_mem`, `Nat.Partition.smallestPart_le`,
  `Nat.Partition.smallestPart_eq_iff`, `Nat.Partition.smallestPart_indiscrete`,
  `Nat.Partition.smallestPart_ones`: smallest part of an integer partition.
- `Nat.Partition.largestPart`, `Nat.Partition.largestPart_def`, `Nat.Partition.largestPart_zero`,
  `Nat.Partition.largestPart_eq_zero_iff`, `Nat.Partition.largestPart_pos`,
  `Nat.Partition.largestPart_mem_parts`, `Nat.Partition.le_largestPart_of_mem`,
  `Nat.Partition.largestPart_le`, `Nat.Partition.smallestPart_le_largestPart`,
  `Nat.Partition.largestPart_eq_iff`, `Nat.Partition.largestPart_eq_sup`,
  `Nat.Partition.largestPart_eq_rowLen_zero`, `Nat.Partition.largestPart_conjugate`,
  `Nat.Partition.largestPart_indiscrete`, `Nat.Partition.largestPart_ones`: largest part and
  conjugation duality with the number of parts.
- `Nat.Partition.numDistinctParts`, `Nat.Partition.numDistinctParts_def`,
  `Nat.Partition.numDistinctParts_zero`, `Nat.Partition.numDistinctParts_eq_zero_iff`,
  `Nat.Partition.numDistinctParts_pos`, `Nat.Partition.numDistinctParts_le_card_parts`,
  `Nat.Partition.numDistinctParts_le_largestPart`,
  `Nat.Partition.numDistinctParts_eq_card_parts_of_mem_distincts`,
  `Nat.Partition.numDistinctParts_conjugate`, `Nat.Partition.numDistinctParts_indiscrete`,
  `Nat.Partition.numDistinctParts_ones`: number of distinct part sizes and conjugation invariance.
- `Nat.Partition.distinctPartSizes`, `Nat.Partition.distinctPartSizes_def`,
  `Nat.Partition.mem_distinctPartSizes`, `Nat.Partition.mem_distinctPartSizes_one_iff`,
  `Nat.Partition.card_distinctPartSizes_one`,
  `Nat.Partition.sum_largestPart_distinctPartSizes_one`,
  `Nat.Partition.partition_stats_witnesses`: partitions with a fixed number of distinct part sizes,
  divisor evaluations at $k = 1$, and nontrivial witnesses.
- `Nat.sum_neg_one_pow_choose_mul_choose_sub`, `Polynomial.sum_neg_one_pow_choose_mul_eval_sub`,
  `Polynomial.sum_neg_one_pow_choose_mul_eval`,
  `Polynomial.sum_neg_one_pow_choose_mul_eval_of_natDegree_lt`,
  `Polynomial.sum_neg_one_pow_choose_mul_eval_sub_of_natDegree_lt`,
  `Nat.alternating_choose_witnesses`, `Polynomial.alternating_eval_witnesses`: alternating
  binomial finite-difference identities and sharpness witnesses.

## References

* Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex
  Identity*, arXiv:2203.04267 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Polynomial

/-! ### Section 1: Extremal and Distinct-Part Statistics on Integer Partitions -/

namespace Nat.Partition

private theorem parts_toFinset_nonempty_iff {n : ℕ} (p : n.Partition) :
    p.parts.toFinset.Nonempty ↔ 0 < n := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, Multiset.toFinset_eq_empty]
  constructor
  · intro hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact (p.parts_pos ha).trans_le (p.le_of_mem_parts ha)
  · intro hn hzero
    have := p.parts_sum
    rw [hzero, Multiset.sum_zero] at this
    omega

/-- The smallest part of an integer partition `p`, equal to `0` when `p` is the empty partition
of `0`. -/
def smallestPart {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.toFinset.min.getD 0

/-- Definitional unfolding of `Nat.Partition.smallestPart`. -/
theorem smallestPart_def {n : ℕ} (p : n.Partition) :
    p.smallestPart = p.parts.toFinset.min.getD 0 :=
  rfl

private theorem smallestPart_eq_min' {n : ℕ} {p : n.Partition} (hn : 0 < n) :
    p.smallestPart = p.parts.toFinset.min' ((parts_toFinset_nonempty_iff p).mpr hn) := by
  have hne := (parts_toFinset_nonempty_iff p).mpr hn
  rw [smallestPart_def, ← Finset.coe_min' hne]
  rfl

@[simp]
theorem smallestPart_zero (p : Partition 0) : p.smallestPart = 0 := by
  simp only [smallestPart_def, partition_zero_parts, Multiset.toFinset_zero, Finset.min_empty]
  rfl

theorem smallestPart_mem_parts {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    p.smallestPart ∈ p.parts := by
  rw [smallestPart_eq_min' hn]
  exact Multiset.mem_toFinset.mp (Finset.min'_mem _ _)

theorem smallestPart_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < p.smallestPart :=
  p.parts_pos (smallestPart_mem_parts hn p)

theorem smallestPart_eq_zero_iff {n : ℕ} {p : n.Partition} : p.smallestPart = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (smallestPart_pos (Nat.pos_of_ne_zero hn) p).ne' h
  · rintro rfl
    exact smallestPart_zero p

theorem smallestPart_le_of_mem {n : ℕ} {p : n.Partition} {a : ℕ} (ha : a ∈ p.parts) :
    p.smallestPart ≤ a := by
  have hn : 0 < n := (p.parts_pos ha).trans_le (p.le_of_mem_parts ha)
  rw [smallestPart_eq_min' hn]
  exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr ha)

theorem smallestPart_le {n : ℕ} (p : n.Partition) : p.smallestPart ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact p.le_of_mem_parts (smallestPart_mem_parts hn p)

/-- Characterization of `p.smallestPart = m` for positive `m`: `m` occurs as a part of `p` and is
a lower bound for every part of `p`. -/
theorem smallestPart_eq_iff {n m : ℕ} (hm : 0 < m) {p : n.Partition} :
    p.smallestPart = m ↔ m ∈ p.parts ∧ ∀ a ∈ p.parts, m ≤ a := by
  constructor
  · intro h
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      rw [smallestPart_zero] at h
      omega
    refine ⟨h ▸ smallestPart_mem_parts hn p, fun a ha ↦ h ▸ smallestPart_le_of_mem ha⟩
  · rintro ⟨hm_mem, hle⟩
    have hn : 0 < n := hm.trans_le (p.le_of_mem_parts hm_mem)
    exact le_antisymm (smallestPart_le_of_mem hm_mem) (hle _ (smallestPart_mem_parts hn p))

@[simp]
theorem smallestPart_indiscrete (n : ℕ) : (indiscrete n).smallestPart = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [smallestPart_eq_iff hn, indiscrete_parts hn.ne']
    simp

theorem smallestPart_ones {n : ℕ} (hn : 0 < n) :
    (TauCeti.Nat.Partition.ones n).smallestPart = 1 := by
  rw [smallestPart_eq_iff Nat.one_pos, TauCeti.Nat.Partition.ones_parts]
  refine ⟨Multiset.mem_replicate.mpr ⟨hn.ne', rfl⟩, fun a ha ↦ ?_⟩
  rw [(Multiset.mem_replicate.mp ha).2]

/-- The largest part of an integer partition `p`, equal to `0` when `p` is the empty partition
of `0`. -/
def largestPart {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.toFinset.max.getD 0

/-- Definitional unfolding of `Nat.Partition.largestPart`. -/
theorem largestPart_def {n : ℕ} (p : n.Partition) :
    p.largestPart = p.parts.toFinset.max.getD 0 :=
  rfl

private theorem largestPart_eq_max' {n : ℕ} {p : n.Partition} (hn : 0 < n) :
    p.largestPart = p.parts.toFinset.max' ((parts_toFinset_nonempty_iff p).mpr hn) := by
  have hne := (parts_toFinset_nonempty_iff p).mpr hn
  rw [largestPart_def, ← Finset.coe_max' hne]
  rfl

@[simp]
theorem largestPart_zero (p : Partition 0) : p.largestPart = 0 := by
  simp only [largestPart_def, partition_zero_parts, Multiset.toFinset_zero, Finset.max_empty]
  rfl

theorem largestPart_mem_parts {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    p.largestPart ∈ p.parts := by
  rw [largestPart_eq_max' hn]
  exact Multiset.mem_toFinset.mp (Finset.max'_mem _ _)

theorem largestPart_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < p.largestPart :=
  p.parts_pos (largestPart_mem_parts hn p)

theorem largestPart_eq_zero_iff {n : ℕ} {p : n.Partition} : p.largestPart = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (largestPart_pos (Nat.pos_of_ne_zero hn) p).ne' h
  · rintro rfl
    exact largestPart_zero p

theorem le_largestPart_of_mem {n : ℕ} {p : n.Partition} {a : ℕ} (ha : a ∈ p.parts) :
    a ≤ p.largestPart := by
  have hn : 0 < n := (p.parts_pos ha).trans_le (p.le_of_mem_parts ha)
  rw [largestPart_eq_max' hn]
  exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr ha)

theorem largestPart_le {n : ℕ} (p : n.Partition) : p.largestPart ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact p.le_of_mem_parts (largestPart_mem_parts hn p)

theorem smallestPart_le_largestPart {n : ℕ} (p : n.Partition) :
    p.smallestPart ≤ p.largestPart := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact smallestPart_le_of_mem (largestPart_mem_parts hn p)

/-- Characterization of `p.largestPart = m` for positive `m`: `m` occurs as a part of `p` and is
an upper bound for every part of `p`. -/
theorem largestPart_eq_iff {n m : ℕ} (hm : 0 < m) {p : n.Partition} :
    p.largestPart = m ↔ m ∈ p.parts ∧ ∀ a ∈ p.parts, a ≤ m := by
  constructor
  · intro h
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := by omega
      subst h0'
      rw [largestPart_zero] at h
      omega
    refine ⟨h ▸ largestPart_mem_parts hn p, fun a ha ↦ h ▸ le_largestPart_of_mem ha⟩
  · rintro ⟨hm_mem, hle⟩
    have hn : 0 < n := hm.trans_le (p.le_of_mem_parts hm_mem)
    exact le_antisymm (hle _ (largestPart_mem_parts hn p)) (le_largestPart_of_mem hm_mem)

/-- The largest part of `p` equals the length of row `0` of its Young diagram. -/
theorem largestPart_eq_rowLen_zero {n : ℕ} (p : n.Partition) :
    p.largestPart = (YoungDiagram.ofPartition p).rowLen 0 := by
  have hlt : ∀ j : ℕ, j < p.largestPart ↔ j < (YoungDiagram.ofPartition p).rowLen 0 := by
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_ofPartition, Multiset.card_pos_iff_exists_mem]
    constructor
    · intro hj
      have hn : 0 < n := by
        by_contra h0
        have h0' : n = 0 := by omega
        subst h0'
        rw [largestPart_zero] at hj
        omega
      exact ⟨p.largestPart, Multiset.mem_filter.mpr ⟨largestPart_mem_parts hn p, hj⟩⟩
    · rintro ⟨a, ha⟩
      obtain ⟨ha_mem, hja⟩ := Multiset.mem_filter.mp ha
      exact hja.trans_le (le_largestPart_of_mem ha_mem)
  exact le_antisymm
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hlt _).mp h))
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hlt _).mpr h))

/-- The largest part of the conjugate partition equals the number of parts of `p`. -/
@[simp]
theorem largestPart_conjugate {n : ℕ} (p : n.Partition) :
    p.conjugate.largestPart = p.parts.card := by
  rw [largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition]

/-- The largest part of `p` equals `p.parts.sup`. -/
theorem largestPart_eq_sup {n : ℕ} (p : n.Partition) :
    p.largestPart = p.parts.sup := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [partition_zero_parts]
  · exact le_antisymm
      (Multiset.le_sup (largestPart_mem_parts hn p))
      (Multiset.sup_le.mpr fun a ha ↦ le_largestPart_of_mem ha)

@[simp]
theorem largestPart_indiscrete (n : ℕ) : (indiscrete n).largestPart = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [largestPart_eq_iff hn, indiscrete_parts hn.ne']
    simp

theorem largestPart_ones {n : ℕ} (hn : 0 < n) :
    (TauCeti.Nat.Partition.ones n).largestPart = 1 := by
  rw [largestPart_eq_iff Nat.one_pos, TauCeti.Nat.Partition.ones_parts]
  refine ⟨Multiset.mem_replicate.mpr ⟨hn.ne', rfl⟩, fun a ha ↦ ?_⟩
  rw [(Multiset.mem_replicate.mp ha).2]

/-- The number of distinct part sizes occurring in an integer partition `p`. -/
def numDistinctParts {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.toFinset.card

/-- Definitional unfolding of `Nat.Partition.numDistinctParts`. -/
theorem numDistinctParts_def {n : ℕ} (p : n.Partition) :
    p.numDistinctParts = p.parts.toFinset.card :=
  rfl

@[simp]
theorem numDistinctParts_zero (p : Partition 0) : p.numDistinctParts = 0 := by
  simp [numDistinctParts_def]

theorem numDistinctParts_eq_zero_iff {n : ℕ} {p : n.Partition} :
    p.numDistinctParts = 0 ↔ n = 0 := by
  rw [numDistinctParts_def, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty,
    parts_toFinset_nonempty_iff]
  omega

theorem numDistinctParts_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    0 < p.numDistinctParts := by
  rw [numDistinctParts_def, Finset.card_pos]
  exact (parts_toFinset_nonempty_iff p).mpr hn

theorem numDistinctParts_le_card_parts {n : ℕ} (p : n.Partition) :
    p.numDistinctParts ≤ p.parts.card :=
  Multiset.toFinset_card_le p.parts

theorem numDistinctParts_le_largestPart {n : ℕ} (p : n.Partition) :
    p.numDistinctParts ≤ p.largestPart := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 p.largestPart := by
    intro a ha
    have hamem := Multiset.mem_toFinset.mp ha
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hamem, le_largestPart_of_mem hamem⟩
  calc p.numDistinctParts = p.parts.toFinset.card := rfl
    _ ≤ (Finset.Icc 1 p.largestPart).card := Finset.card_le_card hsub
    _ = p.largestPart := by simp

theorem numDistinctParts_eq_card_parts_of_mem_distincts {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) : p.numDistinctParts = p.parts.card := by
  rw [distincts, Finset.mem_filter] at hp
  exact Multiset.toFinset_card_of_nodup hp.2

private def diagramCorners (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c ↦ (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ

private theorem card_diagramCorners_transpose (μ : YoungDiagram) :
    (diagramCorners μ.transpose).card = (diagramCorners μ).card := by
  refine Finset.card_equiv (Equiv.prodComm ℕ ℕ) fun c ↦ ?_
  simp only [diagramCorners, Finset.mem_filter, YoungDiagram.mem_cells,
    YoungDiagram.mem_transpose, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Prod.swap_prod_mk]
  tauto

private theorem card_rowLens_toFinset_eq_card_diagramCorners (μ : YoungDiagram) :
    μ.rowLens.toFinset.card = (diagramCorners μ).card := by
  symm
  refine Finset.card_bij (fun c _ ↦ c.2 + 1) ?_ ?_ ?_
  · intro c hc
    simp only [diagramCorners, Finset.mem_filter, YoungDiagram.mem_cells] at hc
    obtain ⟨hmem, _, hright⟩ := hc
    have hrow : μ.rowLen c.1 = c.2 + 1 := by
      have hlt : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have hge : ¬ c.2 + 1 < μ.rowLen c.1 := fun h ↦
        hright (YoungDiagram.mem_iff_lt_rowLen.mpr h)
      omega
    have hi : c.1 < μ.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hmem
    rw [List.mem_toFinset, ← hrow, YoungDiagram.rowLens, List.mem_map]
    exact ⟨c.1, List.mem_range.mpr hi, rfl⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [diagramCorners, Finset.mem_filter, YoungDiagram.mem_cells] at hc₁ hc₂
    have hj : c₁.2 = c₂.2 := Nat.succ.inj heq
    have hi : c₁.1 = c₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hc₁.2.1 (μ.up_left_mem hlt (by omega) hc₂.1)
      · exact hc₂.2.1 (μ.up_left_mem hgt (by omega) hc₁.1)
    exact Prod.ext hi hj
  · intro r hr
    rw [List.mem_toFinset, YoungDiagram.rowLens, List.mem_map] at hr
    obtain ⟨i₀, hi₀, rfl⟩ := hr
    have hi₀' : i₀ < μ.colLen 0 := List.mem_range.mp hi₀
    have hrpos : 0 < μ.rowLen i₀ :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi₀')
    set j := μ.rowLen i₀ - 1
    have hj : j + 1 = μ.rowLen i₀ := Nat.sub_add_cancel hrpos
    have hi₀j : (i₀, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hcolpos : 0 < μ.colLen j :=
      (Nat.zero_le i₀).trans_lt (YoungDiagram.mem_iff_lt_colLen.mp hi₀j)
    set i := μ.colLen j - 1
    have hi : i + 1 = μ.colLen j := Nat.sub_add_cancel hcolpos
    refine ⟨(i, j), ?_, hj⟩
    simp only [diagramCorners, Finset.mem_filter, YoungDiagram.mem_cells]
    refine ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), ?_, ?_⟩
    · intro hdown
      have := YoungDiagram.mem_iff_lt_colLen.mp hdown
      omega
    · intro hright
      have hi₀_le : i₀ ≤ i := by
        have := YoungDiagram.mem_iff_lt_colLen.mp hi₀j
        omega
      have hi₀_right : (i₀, j + 1) ∈ μ := μ.up_left_mem hi₀_le le_rfl hright
      have := YoungDiagram.mem_iff_lt_rowLen.mp hi₀_right
      omega

private theorem parts_toFinset_eq_rowLens_toFinset {n : ℕ} (p : n.Partition) :
    p.parts.toFinset = (YoungDiagram.ofPartition p).rowLens.toFinset := by
  ext a
  rw [Multiset.mem_toFinset, List.mem_toFinset, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.mem_sort]

/-- Conjugation preserves the number of distinct part sizes of a partition. -/
@[simp]
theorem numDistinctParts_conjugate {n : ℕ} (p : n.Partition) :
    p.conjugate.numDistinctParts = p.numDistinctParts := by
  rw [numDistinctParts_def, numDistinctParts_def,
    parts_toFinset_eq_rowLens_toFinset p.conjugate, parts_toFinset_eq_rowLens_toFinset p,
    YoungDiagram.ofPartition_conjugate, card_rowLens_toFinset_eq_card_diagramCorners,
    card_rowLens_toFinset_eq_card_diagramCorners, card_diagramCorners_transpose]

theorem numDistinctParts_indiscrete {n : ℕ} (hn : 0 < n) :
    (indiscrete n).numDistinctParts = 1 := by
  rw [numDistinctParts_def, indiscrete_parts hn.ne']
  simp

theorem numDistinctParts_ones {n : ℕ} (hn : 0 < n) :
    (TauCeti.Nat.Partition.ones n).numDistinctParts = 1 := by
  rw [numDistinctParts_def, TauCeti.Nat.Partition.ones_parts]
  have h : (Multiset.replicate n 1).toFinset = {1} := by
    ext a
    simp [hn.ne']
  rw [h, Finset.card_singleton]

/-- The finset of partitions of `n` having exactly `k` distinct part sizes. -/
def distinctPartSizes (n k : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ p.numDistinctParts = k

/-- Definitional unfolding of `Nat.Partition.distinctPartSizes`. -/
theorem distinctPartSizes_def (n k : ℕ) :
    distinctPartSizes n k = Finset.univ.filter fun p ↦ p.numDistinctParts = k :=
  rfl

@[simp, grind =]
theorem mem_distinctPartSizes {n k : ℕ} {p : n.Partition} :
    p ∈ distinctPartSizes n k ↔ p.numDistinctParts = k := by
  simp [distinctPartSizes_def]

/-- A partition of `n` has exactly one distinct part size if and only if all its parts equal a
single divisor `d` of `n` repeated `n / d` times. -/
theorem mem_distinctPartSizes_one_iff {n : ℕ} {p : n.Partition} :
    p ∈ distinctPartSizes n 1 ↔ ∃ d ∈ n.divisors, p.parts = Multiset.replicate (n / d) d := by
  rw [mem_distinctPartSizes]
  constructor
  · intro hcard
    have hn : n ≠ 0 := fun h0 ↦ by
      have := (numDistinctParts_eq_zero_iff (p := p)).mpr h0
      omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    have hd_mem : d ∈ p.parts := Multiset.mem_toFinset.mp (hd ▸ Finset.mem_singleton_self d)
    have hrep : p.parts = Multiset.replicate p.parts.card d :=
      Multiset.eq_replicate_card.mpr fun a ha ↦
        Finset.mem_singleton.mp (hd ▸ Multiset.mem_toFinset.mpr ha)
    have hsum : p.parts.card * d = n := by
      have := congrArg Multiset.sum hrep
      simpa [p.parts_sum] using this.symm
    have hd_pos : 0 < d := p.parts_pos hd_mem
    have hdiv : d ∣ n := ⟨p.parts.card, by rw [mul_comm, hsum]⟩
    have hq : p.parts.card = n / d := by
      rw [← Nat.mul_div_cancel p.parts.card hd_pos, hsum]
    exact ⟨d, Nat.mem_divisors.mpr ⟨hdiv, hn⟩, hq ▸ hrep⟩
  · rintro ⟨d, hd, hparts⟩
    obtain ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos
    rw [numDistinctParts_def, hparts]
    have hfin : (Multiset.replicate (n / d) d).toFinset = {d} := by
      ext a
      simp [hq_pos.ne']
    rw [hfin, Finset.card_singleton]

private theorem largestPart_eq_of_parts_replicate {n d : ℕ} {p : n.Partition}
    (hd : d ∈ n.divisors) (hparts : p.parts = Multiset.replicate (n / d) d) :
    p.largestPart = d := by
  obtain ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos
  rw [largestPart_eq_iff hd_pos, hparts]
  refine ⟨Multiset.mem_replicate.mpr ⟨hq_pos.ne', rfl⟩, fun a ha ↦ ?_⟩
  rw [(Multiset.mem_replicate.mp ha).2]

private theorem image_largestPart_distinctPartSizes_one (n : ℕ) :
    (distinctPartSizes n 1).image largestPart = n.divisors := by
  ext d
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨d', hd', hparts⟩ := mem_distinctPartSizes_one_iff.mp hp
    rwa [largestPart_eq_of_parts_replicate hd' hparts]
  · intro hd
    obtain ⟨hd_dvd, hn⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
    let p : n.Partition :=
      { parts := Multiset.replicate (n / d) d
        parts_pos := fun ha ↦ (Multiset.mem_replicate.mp ha).2 ▸ hd_pos
        parts_sum := by
          rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hd_dvd] }
    exact ⟨p, mem_distinctPartSizes_one_iff.mpr ⟨d, hd, rfl⟩,
      largestPart_eq_of_parts_replicate hd rfl⟩

private theorem injOn_largestPart_distinctPartSizes_one (n : ℕ) :
    Set.InjOn (largestPart (n := n)) (distinctPartSizes n 1) := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨d₁, hd₁, hparts₁⟩ := mem_distinctPartSizes_one_iff.mp hp₁
  obtain ⟨d₂, hd₂, hparts₂⟩ := mem_distinctPartSizes_one_iff.mp hp₂
  rw [largestPart_eq_of_parts_replicate hd₁ hparts₁,
    largestPart_eq_of_parts_replicate hd₂ hparts₂] at heq
  subst heq
  exact Nat.Partition.ext (hparts₁.trans hparts₂.symm)

/-- The number of partitions of `n` with exactly one distinct part size equals the number of
divisors of `n`. -/
theorem card_distinctPartSizes_one (n : ℕ) :
    (distinctPartSizes n 1).card = n.divisors.card := by
  rw [← image_largestPart_distinctPartSizes_one,
    Finset.card_image_of_injOn (injOn_largestPart_distinctPartSizes_one n)]

/-- The sum of the largest part over all partitions of `n` with one distinct part size equals the
sum of divisors $\sigma_1(n)$. -/
theorem sum_largestPart_distinctPartSizes_one (n : ℕ) :
    ∑ p ∈ distinctPartSizes n 1, p.largestPart = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply, ← image_largestPart_distinctPartSizes_one,
    Finset.sum_image (injOn_largestPart_distinctPartSizes_one n)]
  simp

/-- Non-vacuity witnesses on partitions of `3`, demonstrating that `smallestPart`, `largestPart`,
`numDistinctParts`, and `distinctPartSizes` separate distinct partition shapes. -/
theorem partition_stats_witnesses :
    (∃ p : (3 : ℕ).Partition,
      p.numDistinctParts = 1 ∧ p.smallestPart = 3 ∧ p.largestPart = 3) ∧
    (∃ p : (3 : ℕ).Partition,
      p.numDistinctParts = 1 ∧ p.smallestPart = 1 ∧ p.largestPart = 1) ∧
    (∃ p : (3 : ℕ).Partition,
      p.numDistinctParts = 2 ∧ p.smallestPart = 1 ∧ p.largestPart = 2) ∧
    (distinctPartSizes 3 1).card = 2 ∧
    ∑ p ∈ distinctPartSizes 3 1, p.largestPart = 4 := by
  refine ⟨⟨indiscrete 3, numDistinctParts_indiscrete (by omega),
      smallestPart_indiscrete 3, largestPart_indiscrete 3⟩,
    ⟨TauCeti.Nat.Partition.ones 3, numDistinctParts_ones (by omega),
      smallestPart_ones (by omega), largestPart_ones (by omega)⟩,
    ⟨TauCeti.Nat.Partition.singletonSecondRow 1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [numDistinctParts_def, TauCeti.Nat.Partition.singletonSecondRow_parts]
    decide
  · rw [smallestPart_eq_iff Nat.one_pos, TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  · rw [largestPart_eq_iff (by omega), TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  · rw [card_distinctPartSizes_one]
    decide
  · rw [sum_largestPart_distinctPartSizes_one, ArithmeticFunction.sigma_apply]
    decide

end Nat.Partition

/-! ### Section 2: Alternating Binomial Finite-Difference Identities -/

private theorem sum_range_neg_one_pow_choose_succ {R : Type*} [CommRing R]
    (v : ℕ) (f : ℕ → R) :
    ∑ m ∈ Finset.range (v + 2), (-1 : R) ^ m * ((v + 1).choose m : R) * f m =
      (∑ m ∈ Finset.range (v + 1), (-1 : R) ^ m * (v.choose m : R) * f m) -
        ∑ m ∈ Finset.range (v + 1), (-1 : R) ^ m * (v.choose m : R) * f (m + 1) := by
  conv_lhs =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
  conv_rhs =>
    rw [Finset.sum_range_succ' (fun m ↦ (-1 : R) ^ m * (v.choose m : R) * f m) v,
      Finset.sum_range_succ (fun m ↦ (-1 : R) ^ m * (v.choose m : R) * f (m + 1)) v]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
  have hmid :
      ∑ m ∈ Finset.range v, (-1 : R) ^ (m + 1) * ((v + 1).choose (m + 1) : R) * f (m + 1) =
        (∑ m ∈ Finset.range v, (-1 : R) ^ (m + 1) * (v.choose (m + 1) : R) * f (m + 1)) -
          ∑ m ∈ Finset.range v, (-1 : R) ^ m * (v.choose m : R) * f (m + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  rw [hmid, pow_succ]
  ring

namespace Nat

/-- **Backward-difference binomial identity**: over any commutative ring `R`, for `v ≤ y` and any
`k : ℕ`,
$\sum_{m=0}^{v} (-1)^m \binom{v}{m} \binom{y - m}{k} = \binom{y - v}{k - v}$ when $v \le k$,
and $0$ when $v > k$. -/
theorem sum_neg_one_pow_choose_mul_choose_sub {R : Type*} [CommRing R]
    {v y : ℕ} (hvy : v ≤ y) (k : ℕ) :
    ∑ m ∈ Finset.range (v + 1),
        (-1 : R) ^ m * (v.choose m : R) * ((y - m).choose k : R) =
      if v ≤ k then ((y - v).choose (k - v) : R) else 0 := by
  induction v generalizing y with
  | zero =>
    simp
  | succ v ih =>
    rw [sum_range_neg_one_pow_choose_succ v (fun m ↦ ((y - m).choose k : R))]
    have hshift :
        ∑ m ∈ Finset.range (v + 1),
            (-1 : R) ^ m * (v.choose m : R) * ((y - (m + 1)).choose k : R) =
          ∑ m ∈ Finset.range (v + 1),
            (-1 : R) ^ m * (v.choose m : R) * (((y - 1) - m).choose k : R) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.sub_sub, add_comm]
    rw [hshift, ih (by omega), ih (by omega)]
    by_cases hvk : v + 1 ≤ k
    · have hvk' : v ≤ k := by omega
      simp only [hvk, hvk', ↓reduceIte]
      have hy : y - v = (y - 1 - v) + 1 := by omega
      have hk : k - v = (k - (v + 1)) + 1 := by omega
      have hsub : y - (v + 1) = y - 1 - v := by omega
      rw [hy, hk, Nat.choose_succ_succ, Nat.cast_add, hsub]
      ring
    · by_cases hvk' : v ≤ k
      · have heq : k = v := by omega
        subst heq
        simp
      · simp [hvk, hvk']

/-- Concrete evaluation and sharpness counterexample for
`Nat.sum_neg_one_pow_choose_mul_choose_sub`: the guard `v ≤ y` is sharp because natural-number
subtraction clamps at `0` for `v = 3, y = 2, k = 1`. -/
theorem alternating_choose_witnesses :
    (∑ m ∈ Finset.range 3,
      (-1 : ℤ) ^ m * ((2).choose m : ℤ) * ((4 - m).choose 3 : ℤ) = 2) ∧
    (∑ m ∈ Finset.range 4,
      (-1 : ℤ) ^ m * ((3).choose m : ℤ) * ((4 - m).choose 2 : ℤ) = 0) ∧
    (∑ m ∈ Finset.range 4,
      (-1 : ℤ) ^ m * ((3).choose m : ℤ) * ((2 - m).choose 1 : ℤ) = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using sum_neg_one_pow_choose_mul_choose_sub (R := ℤ) (v := 2) (y := 4) (by omega) 3
  · simpa using sum_neg_one_pow_choose_mul_choose_sub (R := ℤ) (v := 3) (y := 4) (by omega) 2
  · decide

end Nat

namespace Polynomial

private theorem degree_X_pow_sub_X_sub_one_pow_lt {R : Type*} [CommRing R] (n : ℕ) :
    ((X : R[X]) ^ n - (X - 1 : R[X]) ^ n).degree < (n : WithBot ℕ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hdecomp :
        (X : R[X]) ^ (n + 1) - (X - 1 : R[X]) ^ (n + 1) =
          (X - 1) * (X ^ n - (X - 1) ^ n) + X ^ n := by
      ring
    rw [hdecomp]
    have hmul : ((X - 1 : R[X]) * (X ^ n - (X - 1) ^ n)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      rcases eq_or_ne (X - 1 : R[X]) 0 with h0 | h0
      · simp [h0]
      · have hdeg1 : (X - 1 : R[X]).degree ≤ (1 : WithBot ℕ) :=
          (degree_sub_le _ _).trans (max_le degree_X_le (degree_one_le.trans (by norm_cast)))
        have hbot : (X - 1 : R[X]).degree ≠ ⊥ := by
          rwa [ne_eq, degree_eq_bot]
        calc ((X - 1 : R[X]) * (X ^ n - (X - 1) ^ n)).degree
            ≤ (X - 1 : R[X]).degree + ((X : R[X]) ^ n - (X - 1 : R[X]) ^ n).degree :=
              degree_mul_le _ _
          _ < (1 : WithBot ℕ) + (n : WithBot ℕ) :=
              WithBot.add_lt_add_of_le_of_lt hbot hdeg1 ih
          _ = ((n + 1 : ℕ) : WithBot ℕ) := by
              rw [Nat.cast_add, Nat.cast_one, add_comm]
    have hpow : ((X : R[X]) ^ n).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
      (degree_X_pow_le n).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    exact (degree_add_le _ _).trans_lt (max_lt hmul hpow)

private theorem degree_sub_comp_X_sub_one_lt {R : Type*} [CommRing R]
    (P : R[X]) {v : ℕ} (hP : P.degree < ((v + 1 : ℕ) : WithBot ℕ)) :
    (P - P.comp (X - 1)).degree < (v : WithBot ℕ) := by
  rcases eq_or_ne P 0 with rfl | hne
  · simp
  · have hnat : P.natDegree < v + 1 := by
      rw [degree_eq_natDegree hne] at hP
      exact WithBot.coe_lt_coe.mp hP
    have hasSum : P = ∑ i ∈ Finset.range (v + 1), C (P.coeff i) * X ^ i := by
      simpa [C_mul_X_pow_eq_monomial] using P.as_sum_range' (v + 1) hnat
    have hcomp : P.comp (X - 1) =
        ∑ i ∈ Finset.range (v + 1), C (P.coeff i) * (X - 1) ^ i := by
      conv_lhs => rw [hasSum]
      simp [sum_comp, mul_comp, C_comp, pow_comp]
    have hdiff : P - P.comp (X - 1) =
        ∑ i ∈ Finset.range (v + 1), C (P.coeff i) * (X ^ i - (X - 1) ^ i) := by
      calc P - P.comp (X - 1)
          = (∑ i ∈ Finset.range (v + 1), C (P.coeff i) * X ^ i) -
              ∑ i ∈ Finset.range (v + 1), C (P.coeff i) * (X - 1) ^ i := by
            rw [← hasSum, ← hcomp]
        _ = ∑ i ∈ Finset.range (v + 1), C (P.coeff i) * (X ^ i - (X - 1) ^ i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    rw [hdiff]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe v)).mpr fun i hi ↦ ?_
    have hiv : i ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases eq_or_ne (P.coeff i) 0 with hc | hc
    · simp [hc]
    · have hbot : (C (P.coeff i)).degree ≠ ⊥ := by
        rw [ne_eq, degree_eq_bot, C_eq_zero]
        exact hc
      calc (C (P.coeff i) * ((X : R[X]) ^ i - (X - 1 : R[X]) ^ i)).degree
          ≤ (C (P.coeff i)).degree + ((X : R[X]) ^ i - (X - 1 : R[X]) ^ i).degree :=
            degree_mul_le _ _
        _ < (0 : WithBot ℕ) + (i : WithBot ℕ) :=
            WithBot.add_lt_add_of_le_of_lt hbot degree_C_le
              (degree_X_pow_sub_X_sub_one_pow_lt i)
        _ = (i : WithBot ℕ) := zero_add _
        _ ≤ (v : WithBot ℕ) := WithBot.coe_le_coe.mpr hiv

/-- **Alternating backward finite-difference vanishing for polynomials**: over any commutative
ring `R`, if `P.degree < v`, then the `v`-th alternating binomial backward difference of `P`
evaluated at `a - j` vanishes. -/
theorem sum_neg_one_pow_choose_mul_eval_sub {R : Type*} [CommRing R]
    (P : R[X]) {v : ℕ} (h : P.degree < (v : WithBot ℕ)) (a : R) :
    ∑ j ∈ Finset.range (v + 1), (-1 : R) ^ j * (v.choose j : R) * P.eval (a - j) = 0 := by
  induction v generalizing P with
  | zero =>
    have hP : P = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at h
      have : P.natDegree < 0 := WithBot.coe_lt_coe.mp h
      omega
    subst hP
    simp
  | succ v ih =>
    rw [sum_range_neg_one_pow_choose_succ v (fun j ↦ P.eval (a - j)), ← Finset.sum_sub_distrib]
    have hstep :
        ∑ j ∈ Finset.range (v + 1),
            ((-1 : R) ^ j * (v.choose j : R) * P.eval (a - j) -
              (-1 : R) ^ j * (v.choose j : R) * P.eval (a - (j + 1 : ℕ))) =
          ∑ j ∈ Finset.range (v + 1),
            (-1 : R) ^ j * (v.choose j : R) * (P - P.comp (X - 1)).eval (a - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heval : (P - P.comp (X - 1)).eval (a - j) =
          P.eval (a - j) - P.eval (a - (j + 1 : ℕ)) := by
        simp only [eval_sub, eval_comp, eval_X, eval_one, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      rw [heval]
      ring
    rw [hstep]
    exact ih (P - P.comp (X - 1)) (degree_sub_comp_X_sub_one_lt P h)

/-- **Alternating binomial finite-difference vanishing for polynomials**: over any commutative
ring `R`, if `P.degree < v`, then $\sum_{j=0}^{v} (-1)^j \binom{v}{j} P(j) = 0$. -/
theorem sum_neg_one_pow_choose_mul_eval {R : Type*} [CommRing R]
    (P : R[X]) {v : ℕ} (h : P.degree < (v : WithBot ℕ)) :
    ∑ j ∈ Finset.range (v + 1), (-1 : R) ^ j * (v.choose j : R) * P.eval (j : R) = 0 := by
  let Q : R[X] := P.comp (-X)
  have hQ : Q.degree < (v : WithBot ℕ) := by
    rcases eq_or_ne P 0 with rfl | hne
    · simp [Q]
    · have hnat : Q.natDegree ≤ P.natDegree := by
        calc Q.natDegree ≤ P.natDegree * (-X : R[X]).natDegree := natDegree_comp_le
          _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ (by
              rw [natDegree_neg]
              exact natDegree_X_le)
          _ = P.natDegree := mul_one _
      calc Q.degree ≤ (Q.natDegree : WithBot ℕ) := degree_le_natDegree
        _ ≤ (P.natDegree : WithBot ℕ) := WithBot.coe_le_coe.mpr hnat
        _ = P.degree := (degree_eq_natDegree hne).symm
        _ < (v : WithBot ℕ) := h
  have hsum := sum_neg_one_pow_choose_mul_eval_sub Q hQ 0
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Q, eval_comp]

/-- `natDegree` form of `Polynomial.sum_neg_one_pow_choose_mul_eval`: if `P.natDegree < v`, then
$\sum_{j=0}^{v} (-1)^j \binom{v}{j} P(j) = 0$. -/
theorem sum_neg_one_pow_choose_mul_eval_of_natDegree_lt {R : Type*} [CommRing R]
    {P : R[X]} {v : ℕ} (h : P.natDegree < v) :
    ∑ j ∈ Finset.range (v + 1), (-1 : R) ^ j * (v.choose j : R) * P.eval (j : R) = 0 :=
  sum_neg_one_pow_choose_mul_eval P (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h))

/-- `natDegree` form of `Polynomial.sum_neg_one_pow_choose_mul_eval_sub`: if `P.natDegree < v`,
then $\sum_{j=0}^{v} (-1)^j \binom{v}{j} P(a - j) = 0$. -/
theorem sum_neg_one_pow_choose_mul_eval_sub_of_natDegree_lt {R : Type*} [CommRing R]
    {P : R[X]} {v : ℕ} (h : P.natDegree < v) (a : R) :
    ∑ j ∈ Finset.range (v + 1), (-1 : R) ^ j * (v.choose j : R) * P.eval (a - j) = 0 :=
  sum_neg_one_pow_choose_mul_eval_sub P
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)) a

/-- Non-vacuity and sharpness witnesses for `Polynomial.sum_neg_one_pow_choose_mul_eval`: at
`P = X`, the `v = 2` alternating difference vanishes while the `v = 1` difference is `-1 ≠ 0`. -/
theorem alternating_eval_witnesses :
    (∑ j ∈ Finset.range 3,
      (-1 : ℤ) ^ j * ((2).choose j : ℤ) * (X : ℤ[X]).eval (j : ℤ) = 0) ∧
    (∑ j ∈ Finset.range 2,
      (-1 : ℤ) ^ j * ((1).choose j : ℤ) * (X : ℤ[X]).eval (j : ℤ) = -1) := by
  refine ⟨?_, ?_⟩
  · exact sum_neg_one_pow_choose_mul_eval_of_natDegree_lt (R := ℤ) (P := X) (v := 2) (by simp)
  · simp [Finset.sum_range_succ]

end Polynomial

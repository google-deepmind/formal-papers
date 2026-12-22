module

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

import Mathlib.Data.Int.Interval
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Dyson's Crank and the Hopkins--Sellers--Yee Durfee Characterization

This module develops Dyson's crank statistic on Young diagrams (`YoungDiagram`) and integer
partitions (`Nat.Partition`), the Andrews--Garvan signed crank counts `C(m, n)`, unit-step
properties of the shifted Frobenius critical index `YoungDiagram.frobeniusCritIdx`, and the
Hopkins--Sellers--Yee combinatorial equivalence `crank(λ) ≤ -j ↔ ω(λ) ≥ d_j(λ) + j`.

## Main declarations

- `YoungDiagram.onesCount`, `YoungDiagram.gtOnesCount`, `YoungDiagram.crank`:
  the count $\omega(\mu)$ of parts equal to $1$, the count $\eta(\mu)$ of parts strictly exceeding
  $\omega(\mu)$, and Dyson's crank $\mathrm{crank}(\mu) \in \mathbb{Z}$, with bounds
  `-μ.card ≤ μ.crank ≤ μ.card` and column-length identity `μ.gtOnesCount = μ.colLen μ.onesCount`.
- `YoungDiagram.frobeniusCritIdx_sub_succ_le_one`, `YoungDiagram.frobeniusCritIdx_eq_or_eq_succ`,
  `YoungDiagram.monotone_frobeniusCritIdx_add`:
  unit-step difference `d_j - d_{j + 1} ∈ {0, 1}` and monotonicity of `j ↦ d_j + j`.
- `YoungDiagram.crank_le_neg_iff_frobeniusCritIdx`,
  `YoungDiagram.crank_eq_neg_iff_lt_and_le`,
  `YoungDiagram.crank_eq_neg_iff_frobeniusCritIdx`:
  the Hopkins--Sellers--Yee characterization of `μ.crank ≤ -j` and `μ.crank = -j`.
- `Nat.Partition.onesCount`, `Nat.Partition.gtOnesCount`, `Nat.Partition.crank`,
  `Nat.Partition.crankCount`:
  graded integer-partition crank statistics, Andrews--Garvan signed crank counts $C(m, n)$, bridge
  lemmas to `YoungDiagram.ofPartition`, and concrete witnesses.

## References

* Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex
  Identity*, arXiv:2203.04267 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace YoungDiagram

/-! ### Dyson's Crank Statistics on Young Diagrams -/

/-- Number of parts equal to `1` in the Young diagram `μ`, denoted `ω(μ)`. -/
@[expose] def onesCount (μ : YoungDiagram) : ℕ := μ.rowMult 1

/-- Definitional unfolding of `YoungDiagram.onesCount`. -/
theorem onesCount_def (μ : YoungDiagram) : μ.onesCount = μ.rowMult 1 := rfl

@[simp, grind =]
theorem onesCount_bot : (⊥ : YoungDiagram).onesCount = 0 := by
  simp [onesCount_def]

/-- `μ.onesCount` equals the count of `1` in `μ.rowLens`. -/
theorem onesCount_eq_count_rowLens (μ : YoungDiagram) : μ.onesCount = μ.rowLens.count 1 := by
  rw [onesCount_def, rowMult_eq_count_rowLens]
  simp

/-- `μ.onesCount` is bounded above by the number of rows `μ.colLen 0`. -/
theorem onesCount_le_colLen_zero (μ : YoungDiagram) : μ.onesCount ≤ μ.colLen 0 := by
  rw [onesCount_def, rowMult_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `μ.onesCount` is bounded above by the size `μ.card`. -/
theorem onesCount_le_card (μ : YoungDiagram) : μ.onesCount ≤ μ.card :=
  μ.onesCount_le_colLen_zero.trans (μ.colLen_le_card 0)

/-- Number of parts of `μ` strictly exceeding `μ.onesCount`, denoted `η(μ)`. -/
@[expose] def gtOnesCount (μ : YoungDiagram) : ℕ :=
  #{i ∈ Finset.range (μ.colLen 0) | μ.onesCount < μ.rowLen i}

/-- Definitional unfolding of `YoungDiagram.gtOnesCount`. -/
theorem gtOnesCount_def (μ : YoungDiagram) :
    μ.gtOnesCount = #{i ∈ Finset.range (μ.colLen 0) | μ.onesCount < μ.rowLen i} := rfl

@[simp, grind =]
theorem gtOnesCount_bot : (⊥ : YoungDiagram).gtOnesCount = 0 := by
  simp [gtOnesCount_def]

/-- `μ.gtOnesCount` equals the column length `μ.colLen μ.onesCount`. -/
theorem gtOnesCount_eq_colLen (μ : YoungDiagram) :
    μ.gtOnesCount = μ.colLen μ.onesCount := by
  rw [gtOnesCount_def]
  have hset : {i ∈ Finset.range (μ.colLen 0) | μ.onesCount < μ.rowLen i} =
      Finset.range (μ.colLen μ.onesCount) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, ← mem_iff_lt_rowLen, ← mem_iff_lt_colLen]
    exact ⟨And.right, fun h ↦ ⟨μ.up_left_mem le_rfl (Nat.zero_le _) h, h⟩⟩
  rw [hset, Finset.card_range]

/-- `μ.gtOnesCount` is bounded above by `μ.colLen 0`. -/
theorem gtOnesCount_le_colLen_zero (μ : YoungDiagram) : μ.gtOnesCount ≤ μ.colLen 0 := by
  rw [gtOnesCount_eq_colLen]
  exact μ.colLen_anti 0 μ.onesCount (Nat.zero_le _)

/-- `μ.gtOnesCount + μ.onesCount ≤ μ.colLen 0`. -/
theorem gtOnesCount_add_onesCount_le_colLen_zero (μ : YoungDiagram) :
    μ.gtOnesCount + μ.onesCount ≤ μ.colLen 0 := by
  have hones : μ.onesCount = #{i ∈ Finset.range (μ.colLen 0) | μ.rowLen i = 1} := by
    rw [onesCount_def, rowMult_def]
  have hdisj : Disjoint
      ({i ∈ Finset.range (μ.colLen 0) | μ.onesCount < μ.rowLen i})
      ({i ∈ Finset.range (μ.colLen 0) | μ.rowLen i = 1}) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
    have hpos : 0 < μ.onesCount := by
      rw [onesCount_def, rowMult_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2.1, hi2.2⟩⟩
    omega
  have hunion :
      ({i ∈ Finset.range (μ.colLen 0) | μ.onesCount < μ.rowLen i} ∪
        {i ∈ Finset.range (μ.colLen 0) | μ.rowLen i = 1}) ⊆ Finset.range (μ.colLen 0) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard :
      #({i ∈ Finset.range (μ.colLen 0) | μ.onesCount < μ.rowLen i}) +
        #({i ∈ Finset.range (μ.colLen 0) | μ.rowLen i = 1}) ≤ μ.colLen 0 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hunion).trans (by simp)
  simpa only [gtOnesCount_def, hones] using hcard

/-- Dyson's crank of a Young diagram `μ`: `μ.rowLen 0` when `μ.onesCount = 0`, and
`μ.gtOnesCount - μ.onesCount` when `0 < μ.onesCount` (with `(⊥ : YoungDiagram).crank = 0`). -/
@[expose] def crank (μ : YoungDiagram) : ℤ :=
  if μ.onesCount = 0 then (μ.rowLen 0 : ℤ) else (μ.gtOnesCount : ℤ) - (μ.onesCount : ℤ)

/-- Definitional unfolding of `YoungDiagram.crank`. -/
theorem crank_def (μ : YoungDiagram) :
    μ.crank =
      if μ.onesCount = 0 then (μ.rowLen 0 : ℤ) else (μ.gtOnesCount : ℤ) - (μ.onesCount : ℤ) := rfl

@[simp, grind =]
theorem crank_bot : (⊥ : YoungDiagram).crank = 0 := by
  simp [crank_def]

/-- Evaluation of `μ.crank` when `μ.onesCount = 0`. -/
theorem crank_of_onesCount_eq_zero {μ : YoungDiagram} (h : μ.onesCount = 0) :
    μ.crank = (μ.rowLen 0 : ℤ) := by
  rw [crank_def, ite_eq_left h]

/-- Evaluation of `μ.crank` when `0 < μ.onesCount`. -/
theorem crank_of_onesCount_pos {μ : YoungDiagram} (h : 0 < μ.onesCount) :
    μ.crank = (μ.gtOnesCount : ℤ) - (μ.onesCount : ℤ) := by
  rw [crank_def, ite_eq_right h.ne']

/-- Lower bound `-(μ.card : ℤ) ≤ μ.crank`. -/
theorem neg_card_le_crank (μ : YoungDiagram) : -(μ.card : ℤ) ≤ μ.crank := by
  by_cases h0 : μ.onesCount = 0
  · rw [crank_of_onesCount_eq_zero h0]; omega
  · rw [crank_of_onesCount_pos (Nat.pos_of_ne_zero h0)]
    have h1 := μ.onesCount_le_card
    omega

/-- Upper bound `μ.crank ≤ μ.card`. -/
theorem crank_le_card (μ : YoungDiagram) : μ.crank ≤ μ.card := by
  by_cases h0 : μ.onesCount = 0
  · rw [crank_of_onesCount_eq_zero h0]
    exact_mod_cast rowLen_le_card μ 0
  · rw [crank_of_onesCount_pos (Nat.pos_of_ne_zero h0)]
    have hadd := gtOnesCount_add_onesCount_le_colLen_zero μ
    have hcol := μ.colLen_le_card 0
    omega

/-! ### Unit-Step Differences of the Shifted Frobenius Critical Index and Hopkins--Sellers--Yee -/

/-- `μ.frobeniusCritIdx j - μ.frobeniusCritIdx (j + 1) ≤ 1`. -/
theorem frobeniusCritIdx_sub_succ_le_one (μ : YoungDiagram) (j : ℕ) :
    μ.frobeniusCritIdx j - μ.frobeniusCritIdx (j + 1) ≤ 1 := by
  by_contra! hgt
  have hmem : (μ.frobeniusCritIdx (j + 1) + 1, μ.frobeniusCritIdx (j + 1) + 1 + j) ∈ μ :=
    lt_frobeniusCritIdx_iff.mp (by omega)
  have hmem' : (μ.frobeniusCritIdx (j + 1), μ.frobeniusCritIdx (j + 1) + (j + 1)) ∈ μ :=
    μ.up_left_mem (Nat.le_succ _) (by omega) hmem
  exact lt_irrefl _ (lt_frobeniusCritIdx_iff.mpr hmem')

/-- For every `j : ℕ`, `μ.frobeniusCritIdx j` equals `μ.frobeniusCritIdx (j + 1)` or
`μ.frobeniusCritIdx (j + 1) + 1`. -/
theorem frobeniusCritIdx_eq_or_eq_succ (μ : YoungDiagram) (j : ℕ) :
    μ.frobeniusCritIdx j = μ.frobeniusCritIdx (j + 1) ∨
      μ.frobeniusCritIdx j = μ.frobeniusCritIdx (j + 1) + 1 := by
  have hanti : μ.frobeniusCritIdx (j + 1) ≤ μ.frobeniusCritIdx j :=
    μ.frobeniusCritIdx_anti (Nat.le_succ j)
  have hsub := μ.frobeniusCritIdx_sub_succ_le_one j
  omega

/-- The shifted critical-index sequence `j ↦ μ.frobeniusCritIdx j + j` is monotone
non-decreasing. -/
theorem monotone_frobeniusCritIdx_add (μ : YoungDiagram) :
    Monotone (fun j ↦ μ.frobeniusCritIdx j + j) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have hsub := μ.frobeniusCritIdx_sub_succ_le_one j
  omega

/-- **Hopkins--Sellers--Yee crank--Durfee lemma**: `μ.crank ≤ -j` if and only if
`μ.frobeniusCritIdx j + j ≤ μ.onesCount`. -/
theorem crank_le_neg_iff_frobeniusCritIdx (μ : YoungDiagram) (j : ℕ) :
    μ.crank ≤ -(j : ℤ) ↔ μ.frobeniusCritIdx j + j ≤ μ.onesCount := by
  by_cases hμ : μ = ⊥
  · subst hμ
    simp only [crank_bot, frobeniusCritIdx_bot, zero_add, onesCount_bot]
    omega
  · have hd0 : 0 < μ.durfee := Nat.pos_of_ne_zero (mt durfee_eq_zero_iff.mp hμ)
    have hdj_pos : 0 < μ.frobeniusCritIdx j + j := by
      have hmono := μ.monotone_frobeniusCritIdx_add (Nat.zero_le j)
      dsimp only at hmono
      rw [frobeniusCritIdx_zero, add_zero] at hmono
      exact hd0.trans_le hmono
    constructor
    · intro hcrank
      by_contra! hlt
      by_cases h0 : μ.onesCount = 0
      · rw [crank_of_onesCount_eq_zero h0] at hcrank
        have hr0 : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (lt_durfee_iff.mp hd0)
        omega
      · rw [crank_of_onesCount_pos (Nat.pos_of_ne_zero h0)] at hcrank
        have hgt : μ.frobeniusCritIdx j ≤ μ.gtOnesCount := by
          rw [gtOnesCount_eq_colLen]
          rcases Nat.eq_zero_or_pos (μ.frobeniusCritIdx j) with hdj0 | hdj_gt
          · rw [hdj0]; exact Nat.zero_le _
          · have hrow := lt_frobeniusCritIdx_iff_le_rowLen.mp (Nat.sub_lt hdj_gt Nat.one_pos)
            have hmem : (μ.frobeniusCritIdx j - 1, μ.onesCount) ∈ μ :=
              mem_iff_lt_rowLen.mpr (by omega)
            have hcol := mem_iff_lt_colLen.mp hmem
            omega
        omega
    · intro hle
      have h0 : 0 < μ.onesCount := hdj_pos.trans_le hle
      rw [crank_of_onesCount_pos h0]
      have hgt : μ.gtOnesCount ≤ μ.frobeniusCritIdx j := by
        rw [gtOnesCount_eq_colLen]
        by_contra! hlt
        have hmem : (μ.frobeniusCritIdx j, μ.onesCount) ∈ μ := mem_iff_lt_colLen.mpr hlt
        have hmem' : (μ.frobeniusCritIdx j, μ.frobeniusCritIdx j + j) ∈ μ :=
          μ.up_left_mem le_rfl hle hmem
        exact lt_irrefl _ (lt_frobeniusCritIdx_iff.mpr hmem')
      omega

/-- Interval characterization of exact crank `-j` via the shifted Frobenius critical index. -/
theorem crank_eq_neg_iff_lt_and_le (μ : YoungDiagram) (j : ℕ) :
    μ.crank = -(j : ℤ) ↔
      μ.frobeniusCritIdx j + j ≤ μ.onesCount ∧
        μ.onesCount < μ.frobeniusCritIdx (j + 1) + j + 1 := by
  have h1 := μ.crank_le_neg_iff_frobeniusCritIdx j
  have h2 := μ.crank_le_neg_iff_frobeniusCritIdx (j + 1)
  omega

/-- Exact crank characterization: `μ.crank = -j` if and only if
`μ.onesCount = d_j(μ) + j`, `μ.gtOnesCount = d_j(μ)`, and `d_{j + 1}(μ) = d_j(μ)`. -/
theorem crank_eq_neg_iff_frobeniusCritIdx (μ : YoungDiagram) (j : ℕ) :
    μ.crank = -(j : ℤ) ↔
      μ.onesCount = μ.frobeniusCritIdx j + j ∧
        μ.gtOnesCount = μ.frobeniusCritIdx j ∧
        μ.frobeniusCritIdx (j + 1) = μ.frobeniusCritIdx j := by
  rw [crank_eq_neg_iff_lt_and_le]
  have hstep := μ.frobeniusCritIdx_eq_or_eq_succ j
  constructor
  · rintro ⟨hle, hlt⟩
    have hdj_eq : μ.frobeniusCritIdx (j + 1) = μ.frobeniusCritIdx j := by omega
    have hones : μ.onesCount = μ.frobeniusCritIdx j + j := by omega
    refine ⟨hones, ?_, hdj_eq⟩
    by_cases h0 : μ.onesCount = 0
    · have hj0 : j = 0 := by omega
      subst hj0
      have hdj0 : μ.frobeniusCritIdx 0 = 0 := by omega
      have hbot : μ = ⊥ := durfee_eq_zero_iff.mp (by simpa using hdj0)
      subst hbot; simp
    · have hcr : μ.crank = -(j : ℤ) := by
        rw [crank_eq_neg_iff_lt_and_le]; exact ⟨hle, hlt⟩
      rw [crank_of_onesCount_pos (Nat.pos_of_ne_zero h0), hones] at hcr
      omega
  · rintro ⟨hones, _, hdj_eq⟩
    omega

end YoungDiagram

namespace Nat.Partition

/-! ### Dyson's Crank and Signed Crank Counts on `Nat.Partition` -/

/-- Number of parts equal to `1` in a partition `p : n.Partition`, denoted `ω(p)`. -/
@[expose] def onesCount {n : ℕ} (p : n.Partition) : ℕ := p.parts.count 1

/-- Definitional unfolding of `Nat.Partition.onesCount`. -/
theorem onesCount_def {n : ℕ} (p : n.Partition) : p.onesCount = p.parts.count 1 := rfl

@[simp, grind =]
theorem onesCount_zero (p : Partition 0) : p.onesCount = 0 := by
  simp [onesCount_def]

@[simp, grind =]
theorem onesCount_one (p : Partition 1) : p.onesCount = 1 := by
  rw [onesCount_def, partition_one_parts p]
  simp

/-- Number of ones in `indiscrete n`: `1` when `n = 1`, and `0` otherwise. -/
@[simp, grind =]
theorem onesCount_indiscrete (n : ℕ) :
    (indiscrete n).onesCount = if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [onesCount_def, indiscrete_parts hn0, hn1, hn1.symm]

/-- The all-ones partition `ones n` has `n` ones. -/
@[simp, grind =]
theorem onesCount_ones (n : ℕ) : (TauCeti.Nat.Partition.ones n).onesCount = n := by
  simp [onesCount_def, TauCeti.Nat.Partition.ones_parts]

/-- `p.onesCount` is bounded above by the number of parts `p.parts.card`. -/
theorem onesCount_le_card_parts {n : ℕ} (p : n.Partition) : p.onesCount ≤ p.parts.card :=
  Multiset.count_le_card 1 p.parts

/-- `p.onesCount` is bounded above by the weight `n`. -/
theorem onesCount_le {n : ℕ} (p : n.Partition) : p.onesCount ≤ n :=
  p.onesCount_le_card_parts.trans p.card_parts_le

/-- `p.onesCount` agrees with `(YoungDiagram.ofPartition p).onesCount`. -/
@[simp, grind =]
theorem onesCount_ofPartition {n : ℕ} (p : n.Partition) :
    (YoungDiagram.ofPartition p).onesCount = p.onesCount := by
  rw [YoungDiagram.onesCount_def, YoungDiagram.rowMult_ofPartition, onesCount_def]

/-- `(μ.toPartition h).onesCount` agrees with `μ.onesCount`. -/
@[simp, grind =]
theorem onesCount_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    (μ.toPartition h).onesCount = μ.onesCount := by
  rw [← onesCount_ofPartition, YoungDiagram.ofPartition_toPartition]

/-- Number of parts of `p : n.Partition` strictly exceeding `p.onesCount`, denoted `η(p)`. -/
@[expose] def gtOnesCount {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (p.onesCount < ·)).card

/-- Definitional unfolding of `Nat.Partition.gtOnesCount`. -/
theorem gtOnesCount_def {n : ℕ} (p : n.Partition) :
    p.gtOnesCount = (p.parts.filter (p.onesCount < ·)).card := rfl

@[simp, grind =]
theorem gtOnesCount_zero (p : Partition 0) : p.gtOnesCount = 0 := by
  simp [gtOnesCount_def]

@[simp, grind =]
theorem gtOnesCount_one (p : Partition 1) : p.gtOnesCount = 0 := by
  rw [gtOnesCount_def, onesCount_one, partition_one_parts p]
  simp

/-- `gtOnesCount` of `indiscrete n`: `0` when `n ≤ 1`, and `1` when `n ≥ 2`. -/
@[simp, grind =]
theorem gtOnesCount_indiscrete (n : ℕ) :
    (indiscrete n).gtOnesCount = if n ≤ 1 then 0 else 1 := by
  rcases le_or_gt n 1 with hle | hgt
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp
  · have hn0 : n ≠ 0 := by omega
    have h1 : (indiscrete n).onesCount = 0 := by simp [show n ≠ 1 by omega]
    simp [gtOnesCount_def, h1, indiscrete_parts hn0, Multiset.filter_singleton,
      show ¬ n ≤ 1 by omega, show 0 < n by omega]

/-- The all-ones partition `ones n` has no parts strictly exceeding `n`. -/
@[simp, grind =]
theorem gtOnesCount_ones (n : ℕ) : (TauCeti.Nat.Partition.ones n).gtOnesCount = 0 := by
  rw [gtOnesCount_def, onesCount_ones, TauCeti.Nat.Partition.ones_parts,
    Multiset.filter_eq_nil.mpr (fun a ha ↦ by
      have ⟨hn, ha1⟩ := Multiset.mem_replicate.mp ha
      omega),
    Multiset.card_zero]

/-- `p.gtOnesCount` agrees with `(YoungDiagram.ofPartition p).gtOnesCount`. -/
@[simp, grind =]
theorem gtOnesCount_ofPartition {n : ℕ} (p : n.Partition) :
    (YoungDiagram.ofPartition p).gtOnesCount = p.gtOnesCount := by
  rw [YoungDiagram.gtOnesCount_eq_colLen, onesCount_ofPartition, YoungDiagram.colLen_ofPartition,
    gtOnesCount_def]

/-- `(μ.toPartition h).gtOnesCount` agrees with `μ.gtOnesCount`. -/
@[simp, grind =]
theorem gtOnesCount_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    (μ.toPartition h).gtOnesCount = μ.gtOnesCount := by
  rw [← gtOnesCount_ofPartition, YoungDiagram.ofPartition_toPartition]

/-- Dyson's crank of a partition `p : n.Partition`: `p.largestPart` when `p.onesCount = 0`, and
`p.gtOnesCount - p.onesCount` when `0 < p.onesCount`. -/
@[expose] def crank {n : ℕ} (p : n.Partition) : ℤ :=
  if p.onesCount = 0 then (p.largestPart : ℤ) else (p.gtOnesCount : ℤ) - (p.onesCount : ℤ)

/-- Definitional unfolding of `Nat.Partition.crank`. -/
theorem crank_def {n : ℕ} (p : n.Partition) :
    p.crank = if p.onesCount = 0 then (p.largestPart : ℤ)
      else (p.gtOnesCount : ℤ) - (p.onesCount : ℤ) := rfl

/-- Evaluation of `p.crank` when `p.onesCount = 0`. -/
theorem crank_of_onesCount_eq_zero {n : ℕ} {p : n.Partition} (h : p.onesCount = 0) :
    p.crank = (p.largestPart : ℤ) := by
  simp [crank_def, h]

/-- Evaluation of `p.crank` when `0 < p.onesCount`. -/
theorem crank_of_onesCount_pos {n : ℕ} {p : n.Partition} (h : 0 < p.onesCount) :
    p.crank = (p.gtOnesCount : ℤ) - (p.onesCount : ℤ) := by
  simp [crank_def, h.ne']

/-- `p.crank` agrees with `(YoungDiagram.ofPartition p).crank`. -/
@[simp, grind =]
theorem crank_ofPartition {n : ℕ} (p : n.Partition) :
    (YoungDiagram.ofPartition p).crank = p.crank := by
  rw [YoungDiagram.crank_def, crank_def, onesCount_ofPartition, gtOnesCount_ofPartition,
    largestPart_eq_rowLen_zero]

/-- `(μ.toPartition h).crank` agrees with `μ.crank`. -/
@[simp, grind =]
theorem crank_toPartition {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    (μ.toPartition h).crank = μ.crank := by
  rw [← crank_ofPartition, YoungDiagram.ofPartition_toPartition]

@[simp, grind =]
theorem crank_zero (p : Partition 0) : p.crank = 0 := by
  rw [crank_def, onesCount_zero, ite_eq_left rfl, largestPart_zero]
  rfl

@[simp, grind =]
theorem crank_one (p : Partition 1) : p.crank = -1 := by
  simp [crank_def]

/-- Crank of the indiscrete partition `(n)`: `0` at `n = 0`, `-1` at `n = 1`, and `n` for
`n ≥ 2`. -/
@[simp]
theorem crank_indiscrete (n : ℕ) :
    (indiscrete n).crank = if n = 0 then 0 else if n = 1 then -1 else (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne']
    rcases eq_or_ne n 1 with rfl | hn1
    · have hones : (indiscrete 1).onesCount = 1 := by
        rw [onesCount_def, indiscrete_parts one_ne_zero, Multiset.count_singleton, ite_eq_left rfl]
      have hgt : (indiscrete 1).gtOnesCount = 0 := by
        rw [gtOnesCount_def, hones, indiscrete_parts one_ne_zero]
        simp
      rw [ite_eq_left rfl, crank_def, hones, hgt, ite_eq_right one_ne_zero]
      simp
    · have hones : (indiscrete n).onesCount = 0 := by
        rw [onesCount_def, indiscrete_parts hn.ne', Multiset.count_singleton,
          ite_eq_right hn1.symm]
      rw [ite_eq_right hn1, crank_def, hones, ite_eq_left rfl, largestPart_indiscrete]

/-- Crank of the all-ones partition `(1^n)` equals `-(n : ℤ)`. -/
@[simp]
theorem crank_ones (n : ℕ) : (TauCeti.Nat.Partition.ones n).crank = -(n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hones : (TauCeti.Nat.Partition.ones n).onesCount = n := by
      rw [onesCount_def, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate,
        ite_eq_left rfl]
    have hflt : (Multiset.replicate n 1).filter (n < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by
        rw [(Multiset.mem_replicate.mp hx).2]; omega
    rw [crank_def, hones, ite_eq_right hn.ne', gtOnesCount_def, hones,
      TauCeti.Nat.Partition.ones_parts, hflt]
    simp

/-- Lower bound `-(n : ℤ) ≤ p.crank` for every `p : n.Partition`. -/
theorem neg_le_crank {n : ℕ} (p : n.Partition) : -(n : ℤ) ≤ p.crank := by
  simpa only [crank_ofPartition, YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition p).neg_card_le_crank

/-- Upper bound `p.crank ≤ n` for every `p : n.Partition`. -/
theorem crank_le {n : ℕ} (p : n.Partition) : p.crank ≤ n := by
  simpa only [crank_ofPartition, YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition p).crank_le_card

/-- Absolute value bound `p.crank.natAbs ≤ n` for every `p : n.Partition`. -/
theorem natAbs_crank_le {n : ℕ} (p : n.Partition) : p.crank.natAbs ≤ n := by
  have hlo := p.neg_le_crank
  have hhi := p.crank_le
  omega

/-- **Hopkins--Sellers--Yee crank--Durfee lemma** on `Nat.Partition n`. -/
theorem crank_le_neg_iff_frobeniusCritIdx {n : ℕ} (p : n.Partition) (j : ℕ) :
    p.crank ≤ -(j : ℤ) ↔ (YoungDiagram.ofPartition p).frobeniusCritIdx j + j ≤ p.onesCount := by
  rw [← crank_ofPartition, ← onesCount_ofPartition]
  exact (YoungDiagram.ofPartition p).crank_le_neg_iff_frobeniusCritIdx j

/-- Exact crank level characterization on `Nat.Partition n`. -/
theorem crank_eq_neg_iff_frobeniusCritIdx {n : ℕ} (p : n.Partition) (j : ℕ) :
    p.crank = -(j : ℤ) ↔
      p.onesCount = (YoungDiagram.ofPartition p).frobeniusCritIdx j + j ∧
        p.gtOnesCount = (YoungDiagram.ofPartition p).frobeniusCritIdx j ∧
        (YoungDiagram.ofPartition p).frobeniusCritIdx (j + 1) =
          (YoungDiagram.ofPartition p).frobeniusCritIdx j := by
  rw [← crank_ofPartition, ← onesCount_ofPartition, ← gtOnesCount_ofPartition]
  exact (YoungDiagram.ofPartition p).crank_eq_neg_iff_frobeniusCritIdx j

/-- Andrews--Garvan signed crank count `C(m, n)`: equals the number of partitions of `n` with
crank `m` except for the `(m, n) = (1, 1)` and `(0, 1)` conventions `C(1, 1) = -C(0, 1) = 1`. -/
@[expose] def crankCount (m : ℤ) (n : ℕ) : ℤ :=
  if n = 1 then
    if m = 1 then 1 else if m = 0 then -1 else if m = -1 then 1 else 0
  else (#{p : n.Partition | p.crank = m} : ℤ)

/-- Definitional unfolding of `Nat.Partition.crankCount`. -/
theorem crankCount_def (m : ℤ) (n : ℕ) :
    crankCount m n =
      if n = 1 then
        if m = 1 then 1 else if m = 0 then -1 else if m = -1 then 1 else 0
      else (#{p : n.Partition | p.crank = m} : ℤ) := rfl

@[simp, grind =]
theorem crankCount_one_one : crankCount 1 1 = 1 := by simp [crankCount_def]

@[simp, grind =]
theorem crankCount_zero_one : crankCount 0 1 = -1 := by simp [crankCount_def]

@[simp, grind =]
theorem crankCount_neg_one_one : crankCount (-1) 1 = 1 := by simp [crankCount_def]

/-- Evaluation of `crankCount m 1`. -/
theorem crankCount_one (m : ℤ) :
    crankCount m 1 =
      if m = 1 then 1 else if m = 0 then -1 else if m = -1 then 1 else 0 := by
  rw [crankCount_def, ite_eq_left rfl]

/-- Evaluation of `crankCount m 0`. -/
@[simp]
theorem crankCount_zero (m : ℤ) : crankCount m 0 = if m = 0 then 1 else 0 := by
  rw [crankCount_def, ite_eq_right zero_ne_one]
  split_ifs with hm
  · subst hm
    have hcard : #{p : Partition 0 | p.crank = 0} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨indiscrete 0, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim p (indiscrete 0), fun h ↦ h ▸ crank_zero _⟩
    rw [hcard]; rfl
  · have hcard : #{p : Partition 0 | p.crank = m} = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter, crank_zero] at hp
      exact hm hp.2.symm
    rw [hcard]; rfl

/-- For `n ≠ 1`, `crankCount m n` is the number of partitions of `n` with crank `m`. -/
theorem crankCount_of_ne_one {n : ℕ} (hn : n ≠ 1) (m : ℤ) :
    crankCount m n = (#{p : n.Partition | p.crank = m} : ℤ) := by
  rw [crankCount_def, ite_eq_right hn]

/-- For `2 ≤ n`, `crankCount m n` is the number of partitions of `n` with crank `m`. -/
theorem crankCount_of_two_le {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    crankCount m n = (#{p : n.Partition | p.crank = m} : ℤ) :=
  crankCount_of_ne_one (by omega) m

/-- `crankCount m n = 0` whenever `n < |m|`. -/
theorem crankCount_eq_zero_of_lt {m : ℤ} {n : ℕ} (hm : (n : ℤ) < |m|) :
    crankCount m n = 0 := by
  rw [lt_abs] at hm
  rw [crankCount_def]
  by_cases hn1 : n = 1
  · subst hn1
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hn1]
    have hcard : #{p : n.Partition | p.crank = m} = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter] at hp
      have hlo := p.neg_le_crank
      have hhi := p.crank_le
      omega
    rw [hcard]; rfl

/-- Summing `crankCount m n` over `m ∈ [-n, n]` recovers `Fintype.card n.Partition` for all
`n : ℕ` (including `n = 1` where `1 + (-1) + 1 = 1`). -/
theorem sum_Icc_crankCount (n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, crankCount m n = (Fintype.card n.Partition : ℤ) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [show Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [Fintype.card_unique]
  · simp_rw [crankCount_def, ite_eq_right hn1]
    rw [← Nat.cast_sum, ← Finset.card_univ]
    congr 1
    symm
    refine Finset.card_eq_sum_card_fiberwise (f := fun p : n.Partition ↦ p.crank) ?_
    intro p _
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨p.neg_le_crank, p.crank_le⟩

/-! ### Concrete Non-Vacuity and Separation Witnesses -/

/-- Concrete witnesses for `onesCount`, `gtOnesCount`, `crank`, `crankCount`, the `n = 1`
signed-count exception, and the Hopkins--Sellers--Yee characterization. -/
private theorem crank_witnesses :
    let p1 : Partition 1 := indiscrete 1
    let p2 : Partition 2 := indiscrete 2
    let p21 : Partition 3 := ofSums 3 {2, 1} rfl
    let p111 : Partition 3 := TauCeti.Nat.Partition.ones 3
    p1.crank = -1 ∧ p2.crank = 2 ∧ p21.crank = 0 ∧ p111.crank = -3 ∧
      crankCount 1 1 = 1 ∧ crankCount 0 1 = -1 ∧
      #{p : Partition 1 | p.crank = 1} = 0 ∧
      (YoungDiagram.ofPartition p21).frobeniusCritIdx 0 = 1 ∧
      (YoungDiagram.ofPartition p21).frobeniusCritIdx 1 = 1 ∧
      p21.onesCount = 1 := by
  let p1 : Partition 1 := indiscrete 1
  let p2 : Partition 2 := indiscrete 2
  let p21 : Partition 3 := ofSums 3 {2, 1} rfl
  let p111 : Partition 3 := TauCeti.Nat.Partition.ones 3
  have hp21_parts : p21.parts = {2, 1} := by
    simp [p21, Multiset.filter_eq_self]
  have hp21_ones : p21.onesCount = 1 := by
    rw [onesCount_def, hp21_parts]
    simp
  have hp21_gt : p21.gtOnesCount = 1 := by
    rw [gtOnesCount_def, hp21_ones, hp21_parts]
    simp
  have hp21_crank : p21.crank = 0 := by
    rw [crank_def, hp21_ones, hp21_gt]
    simp
  have h1_empty : #{p : Partition 1 | p.crank = 1} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter] at hp
    have huniq : p = indiscrete 1 := Subsingleton.elim _ _
    rw [huniq, crank_indiscrete] at hp
    omega
  have hcrit1 : (YoungDiagram.ofPartition p21).frobeniusCritIdx 1 = 1 := by
    have h0 : 0 < (YoungDiagram.ofPartition p21).frobeniusCritIdx 1 := by
      rw [YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen, YoungDiagram.rowLen_ofPartition,
        hp21_parts]
      have hsort : ({2, 1} : Multiset ℕ).sort (· ≥ ·) = [2, 1] := by
        rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
      rw [hsort]; decide
    have h1not : ¬ 1 < (YoungDiagram.ofPartition p21).frobeniusCritIdx 1 := by
      rw [YoungDiagram.lt_frobeniusCritIdx_iff_le_rowLen, YoungDiagram.rowLen_ofPartition,
        hp21_parts]
      have hsort : ({2, 1} : Multiset ℕ).sort (· ≥ ·) = [2, 1] := by
        rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
      rw [hsort]; decide
    omega
  have hcrit0 : (YoungDiagram.ofPartition p21).frobeniusCritIdx 0 = 1 := by
    have hle : (YoungDiagram.ofPartition p21).frobeniusCritIdx 0 ≤ 1 := by
      by_contra! hgt
      have hmem : (1, 1) ∈ YoungDiagram.ofPartition p21 := by
        simpa using YoungDiagram.lt_frobeniusCritIdx_iff.mp (by omega :
          1 < (YoungDiagram.ofPartition p21).frobeniusCritIdx 0)
      rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, hp21_parts] at hmem
      have hsort : ({2, 1} : Multiset ℕ).sort (· ≥ ·) = [2, 1] := by
        rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
      rw [hsort] at hmem; simp at hmem
    have hge : 1 ≤ (YoungDiagram.ofPartition p21).frobeniusCritIdx 0 :=
      (YoungDiagram.ofPartition p21).frobeniusCritIdx_anti (Nat.zero_le 1) |>.trans_eq'
        (by rw [hcrit1])
    omega
  exact ⟨by simp, by simp, hp21_crank, by simp, rfl, rfl, h1_empty, hcrit0, hcrit1, hp21_ones⟩

end Nat.Partition

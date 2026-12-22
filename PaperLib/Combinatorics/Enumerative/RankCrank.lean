module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.PartitionCrank.Basic
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.NumberTheory.QSeries.Lebesgue

/-!
# Partition Rank, Crank, Beck Statistics, and Formal $q$-Binomial Identity

Foundational partition rank and crank statistics together with the formal non-terminating
$q$-binomial theorem in `R⟦X⟧` (see `PaperLib.Combinatorics.Enumerative.BivariateCrank`,
`CrankMoments`, and `RankBailey` for the bivariate crank generating function, Mao--Xia's $M_\omega$
identities, Dyson's Durfee rank series, and Watson's rank Bailey pair):

1. **Partition rank, crank, and Beck statistics (`Nat.Partition`)**:
   `Nat.Partition.rank`, `Nat.Partition.numOnes`, `Nat.Partition.numPartsGtOnes`,
   `Nat.Partition.crank'`, `Nat.Partition.beckNT`, `Nat.Partition.beckMOmega`, conjugation
   antisymmetry `p.conjugate.rank = -p.rank`, and the conjugation identity for
   `beckNT b k n - beckNT (k - b) k n`.
2. **Formal $q$-binomial identity and weighted partition products (`PowerSeries`)**:
   The formal non-terminating $q$-binomial theorem `PowerSeries.hasSum_qBinomialSeries` and
   `PowerSeries.qBinomialSeries_mul_tprod` in `R⟦X⟧`, together with infinite-product helpers and
   the restricted weighted partition product `PowerSeries.genFun_restricted_pow_eq_tprod`.

## Main declarations

* `Nat.Partition.rank`, `Nat.Partition.numOnes`, `Nat.Partition.numPartsGtOnes`,
  `Nat.Partition.crank'`, `Nat.Partition.beckNT`, `Nat.Partition.beckMOmega`: partition rank,
  one-count, parts exceeding one-count, crank, and Beck statistics.
* `Nat.Partition.rank_conjugate`, `Nat.Partition.natAbs_rank_le`, `Nat.Partition.beckNT_neg`,
  `Nat.Partition.beckNT_sub_neg_eq_sum_rank`, `Nat.Partition.beckNT_sub_conjugate_eq_sum_rank`:
  rank bounds and conjugation symmetries.
* `PowerSeries.hasSum_qBinomialSeries`, `PowerSeries.qBinomialSeries_mul_tprod`,
  `PowerSeries.tprod_one_sub_shift_eq_qPochhammer_mul`,
  `PowerSeries.genFun_restricted_pow_eq_tprod`: formal $q$-binomial theorem and weighted partition
  infinite-product identities.

## References

* Renrong Mao, Ernest X. W. Xia, *A proof of a conjecture of Mao on Beck's partition statistics
  modulo 8*, arXiv:2307.09853 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Partition Rank, Crank, and Beck Statistics -/

namespace Nat.Partition

/-- Dyson's rank of an integer partition `p`: largest part minus number of parts. -/
@[expose] def rank {n : ℕ} (p : n.Partition) : ℤ :=
  (p.largestPart : ℤ) - (p.parts.card : ℤ)

/-- Definitional unfolding of `Nat.Partition.rank`. -/
theorem rank_def {n : ℕ} (p : n.Partition) :
    p.rank = (p.largestPart : ℤ) - (p.parts.card : ℤ) :=
  rfl

/-- The empty partition of `0` has rank `0`. -/
@[simp, grind =]
theorem rank_zero (p : Partition 0) : p.rank = 0 := by
  simp [rank_def]

/-- Conjugation negates Dyson's rank: `p.conjugate.rank = -p.rank`. -/
@[simp, grind =]
theorem rank_conjugate {n : ℕ} (p : n.Partition) : p.conjugate.rank = -p.rank := by
  simp only [rank_def, largestPart_eq_sup, sup_conjugate_parts, card_conjugate_parts]
  ring

/-- Rank of the single-part partition `indiscrete n`: `0` when `n = 0`, and `n - 1` otherwise. -/
@[simp, grind =]
theorem rank_indiscrete (n : ℕ) :
    (indiscrete n).rank = if n = 0 then 0 else (n : ℤ) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [rank_def, hn.ne']

/-- Rank of the all-ones partition `ones n`: `0` when `n = 0`, and `1 - n` otherwise. -/
@[simp, grind =]
theorem rank_ones (n : ℕ) :
    (TauCeti.Nat.Partition.ones n).rank = if n = 0 then 0 else 1 - (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [rank_def, largestPart_ones hn, TauCeti.Nat.Partition.ones_parts, hn.ne']

/-- Absolute value bound `p.rank.natAbs ≤ n` for every `p : n.Partition`. -/
theorem natAbs_rank_le {n : ℕ} (p : n.Partition) : p.rank.natAbs ≤ n := by
  rw [rank_def]; have := p.largestPart_le; have := p.card_parts_le; omega

/-- Number of parts equal to `1` in an integer partition `p`. -/
abbrev numOnes {n : ℕ} (p : n.Partition) : ℕ :=
  p.onesCount

/-- Definitional unfolding of `Nat.Partition.numOnes`. -/
theorem numOnes_def {n : ℕ} (p : n.Partition) : p.numOnes = p.parts.count 1 :=
  onesCount_def p

/-- The empty partition of `0` has `0` ones. -/
@[grind =]
theorem numOnes_zero (p : Partition 0) : p.numOnes = 0 :=
  onesCount_zero p

/-- Number of ones in `indiscrete n`: `1` when `n = 1`, and `0` otherwise. -/
@[grind =]
theorem numOnes_indiscrete (n : ℕ) :
    (indiscrete n).numOnes = if n = 1 then 1 else 0 :=
  onesCount_indiscrete n

/-- The all-ones partition `ones n` has `n` ones. -/
@[grind =]
theorem numOnes_ones (n : ℕ) : (TauCeti.Nat.Partition.ones n).numOnes = n :=
  onesCount_ones n

theorem numOnes_le_card_parts {n : ℕ} (p : n.Partition) : p.numOnes ≤ p.parts.card :=
  onesCount_le_card_parts p

theorem numOnes_le {n : ℕ} (p : n.Partition) : p.numOnes ≤ n :=
  onesCount_le p

/-- Number of parts of `p` strictly greater than `p.numOnes`. -/
abbrev numPartsGtOnes {n : ℕ} (p : n.Partition) : ℕ :=
  p.gtOnesCount

/-- Definitional unfolding of `Nat.Partition.numPartsGtOnes`. -/
theorem numPartsGtOnes_def {n : ℕ} (p : n.Partition) :
    p.numPartsGtOnes = (p.parts.filter (p.numOnes < ·)).card :=
  gtOnesCount_def p

/-- The empty partition of `0` has `numPartsGtOnes = 0`. -/
@[grind =]
theorem numPartsGtOnes_zero (p : Partition 0) : p.numPartsGtOnes = 0 :=
  gtOnesCount_zero p

/-- `numPartsGtOnes` of `indiscrete n`: `0` when `n ≤ 1`, and `1` when `n ≥ 2`. -/
@[grind =]
theorem numPartsGtOnes_indiscrete (n : ℕ) :
    (indiscrete n).numPartsGtOnes = if n ≤ 1 then 0 else 1 :=
  gtOnesCount_indiscrete n

/-- The all-ones partition `ones n` has no parts strictly exceeding `n`. -/
@[grind =]
theorem numPartsGtOnes_ones (n : ℕ) : (TauCeti.Nat.Partition.ones n).numPartsGtOnes = 0 :=
  gtOnesCount_ones n

/-- The Andrews--Garvan crank of an integer partition `p`: `p.largestPart` if `p` contains no `1`s,
and `p.numPartsGtOnes - p.numOnes` otherwise. -/
abbrev crank' {n : ℕ} (p : n.Partition) : ℤ :=
  p.crank

/-- Definitional unfolding of `Nat.Partition.crank'`. -/
theorem crank_def' {n : ℕ} (p : n.Partition) :
    p.crank' =
      if p.numOnes = 0 then (p.largestPart : ℤ) else (p.numPartsGtOnes : ℤ) - (p.numOnes : ℤ) :=
  crank_def p

/-- The empty partition of `0` has crank `0`. -/
@[grind =]
theorem crank_zero' (p : Partition 0) : p.crank' = 0 :=
  crank_zero p

theorem crank_of_numOnes_eq_zero {n : ℕ} {p : n.Partition} (h : p.numOnes = 0) :
    p.crank' = (p.largestPart : ℤ) :=
  crank_of_onesCount_eq_zero h

theorem crank_of_numOnes_pos {n : ℕ} {p : n.Partition} (h : 0 < p.numOnes) :
    p.crank' = (p.numPartsGtOnes : ℤ) - (p.numOnes : ℤ) :=
  crank_of_onesCount_pos h

/-- Crank of the single-part partition `indiscrete n`: `-1` at `n = 1`, and `n` otherwise. -/
@[grind =]
theorem crank_indiscrete' (n : ℕ) :
    (indiscrete n).crank' = if n = 1 then -1 else (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · dsimp [crank']
    rw [crank_indiscrete, ite_eq_right hn.ne']

/-- Crank of the all-ones partition `ones n` equals `-(n : ℤ)`. -/
@[grind =]
theorem crank_ones' (n : ℕ) : (TauCeti.Nat.Partition.ones n).crank' = -(n : ℤ) :=
  crank_ones n

/-- Beck's residual rank-weighted partition statistic $NT(r, m, n)$, counting the total number of
parts across partitions of `n` whose rank is congruent to `r` modulo `m`. -/
@[expose] def beckNT (r : ℤ) (m n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.rank ≡ r [ZMOD (m : ℤ)]),
    p.parts.card

/-- Definitional unfolding of `Nat.Partition.beckNT`. -/
theorem beckNT_def (r : ℤ) (m n : ℕ) :
    beckNT r m n =
      ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.rank ≡ r [ZMOD (m : ℤ)]),
        p.parts.card :=
  rfl

/-- At `n = 0`, `beckNT r m 0 = 0` for all `r` and `m`. -/
@[simp, grind =]
theorem beckNT_zero (r : ℤ) (m : ℕ) : beckNT r m 0 = 0 := by
  simp [beckNT_def]

theorem beckNT_congr_mod {r₁ r₂ : ℤ} {m : ℕ} (h : r₁ ≡ r₂ [ZMOD (m : ℤ)]) (n : ℕ) :
    beckNT r₁ m n = beckNT r₂ m n := by
  simp only [beckNT_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hp ↦ hp.trans h, fun hp ↦ hp.trans h.symm⟩

/-- Conjugation duality for `beckNT`: `beckNT (-r) m n` equals the sum of largest parts over
partitions of `n` with rank congruent to `r` modulo `m`. -/
theorem beckNT_neg (r : ℤ) (m n : ℕ) :
    beckNT (-r) m n =
      ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.rank ≡ r [ZMOD (m : ℤ)]),
        p.largestPart := by
  rw [beckNT_def]
  refine Finset.sum_nbij conjugate
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [rank_conjugate] using hp.neg)
    (fun p₁ _ p₂ _ h ↦ by
      have := congrArg conjugate h
      simpa using this)
    (fun q hq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨q.conjugate, ?_, conjugate_conjugate q⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, rank_conjugate]
      simpa using hq.neg)
    (fun p _ ↦ (largestPart_conjugate p).symm)

/-- Signed difference `beckNT r m n - beckNT (-r) m n` equals `- ∑ p, p.rank` over partitions of `n`
with rank congruent to `r` modulo `m`. -/
theorem beckNT_sub_neg_eq_sum_rank (r : ℤ) (m n : ℕ) :
    (beckNT r m n : ℤ) - (beckNT (-r) m n : ℤ) =
      -∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.rank ≡ r [ZMOD (m : ℤ)]),
        p.rank := by
  rw [beckNT_def, beckNT_neg, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [rank_def]
  ring

/-- Conjugation difference identity for `beckNT`: for `b ≤ k`,
`beckNT b k n - beckNT (k - b) k n = - ∑_{rank(p) ≡ b (mod k)} rank(p)`. -/
theorem beckNT_sub_conjugate_eq_sum_rank {b k : ℕ} (hbk : b ≤ k) (n : ℕ) :
    (beckNT b k n : ℤ) - (beckNT (k - b : ℕ) k n : ℤ) =
      -∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.rank ≡ (b : ℤ) [ZMOD (k : ℤ)]),
        p.rank := by
  have hmod : ((k - b : ℕ) : ℤ) ≡ -(b : ℤ) [ZMOD (k : ℤ)] := by
    rw [Int.modEq_iff_dvd, Nat.cast_sub hbk]
    refine ⟨-1, ?_⟩
    ring
  rw [beckNT_congr_mod hmod n]
  exact beckNT_sub_neg_eq_sum_rank b k n

/-- Beck's residual one-counting crank statistic $M_\omega(r, m, n)$, counting the total number of
`1`s across partitions of `n` whose crank is congruent to `r` modulo `m`. -/
@[expose] def beckMOmega (r : ℤ) (m n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.crank ≡ r [ZMOD (m : ℤ)]),
    p.onesCount

/-- Definitional unfolding of `Nat.Partition.beckMOmega`. -/
theorem beckMOmega_def (r : ℤ) (m n : ℕ) :
    beckMOmega r m n =
      ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ p.crank' ≡ r [ZMOD (m : ℤ)]),
        p.numOnes :=
  rfl

/-- At `n = 0`, `beckMOmega r m 0 = 0` for all `r` and `m`. -/
@[simp, grind =]
theorem beckMOmega_zero (r : ℤ) (m : ℕ) : beckMOmega r m 0 = 0 := by
  simp [beckMOmega_def]

theorem beckMOmega_congr_mod {r₁ r₂ : ℤ} {m : ℕ} (h : r₁ ≡ r₂ [ZMOD (m : ℤ)]) (n : ℕ) :
    beckMOmega r₁ m n = beckMOmega r₂ m n := by
  simp only [beckMOmega_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hp ↦ hp.trans h, fun hp ↦ hp.trans h.symm⟩

private def decPartitionsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, m + 1, n + 1 =>
      (if m + 1 ≤ n + 1 then (decPartitionsAux fuel (m + 1) (n - m)).map ((m + 1) :: ·)
        else []) ++ decPartitionsAux fuel m (n + 1)

private def ofListSix (l : List ℕ) : (6 : ℕ).Partition :=
  if h : l.sum = 6 then ofSums 6 (l : Multiset ℕ) (by simpa using h) else indiscrete 6

private def listRank (l : List ℕ) : ℤ :=
  (l.headD 0 : ℤ) - (l.length : ℤ)

private def listCrank (l : List ℕ) : ℤ :=
  if l.count 1 = 0 then (l.headD 0 : ℤ)
  else ((l.filter (l.count 1 < ·)).length : ℤ) - (l.count 1 : ℤ)

private lemma mem_decPartitionsAux_of_sortedGE :
    ∀ (fuel m n : ℕ) {l : List ℕ},
      m + n < fuel → l.SortedGE → (∀ x ∈ l, 0 < x) → (∀ x ∈ l, x ≤ m) → l.sum = n →
      l ∈ decPartitionsAux fuel m n
  | 0, _, _, _, hfuel, _, _, _, _ => by omega
  | _ + 1, _, 0, l, _, _, hpos, _, hsum => by
    cases l with
    | nil => simp [decPartitionsAux]
    | cons a t =>
      simp only [List.sum_cons] at hsum
      have ha := hpos a (by simp)
      omega
  | _ + 1, 0, _ + 1, l, _, _, hpos, hle, hsum => by
    cases l with
    | nil => simp at hsum
    | cons a t =>
      have ha0 := hpos a (by simp)
      have ha1 := hle a (by simp)
      omega
  | fuel + 1, m + 1, n + 1, l, hfuel, hs, hpos, hle, hsum => by
    rw [decPartitionsAux, List.mem_append]
    cases l with
    | nil => simp at hsum
    | cons a t =>
      simp only [List.sum_cons] at hsum
      have ha_le : a ≤ m + 1 := hle a (by simp)
      rcases eq_or_lt_of_le ha_le with rfl | halt
      · left
        have hm : m + 1 ≤ n + 1 := by omega
        split_ifs
        rw [List.mem_map]
        refine ⟨t, mem_decPartitionsAux_of_sortedGE fuel (m + 1) (n - m) (by omega)
          (hs.pairwise.tail.sortedGE) (fun x hx ↦ hpos x (by simp [hx]))
          (fun x hx ↦ by
            have hr := hs.pairwise.rel_head_tail (by simpa using hx)
            rw [List.head_cons] at hr
            exact hr.trans ha_le) (by omega), rfl⟩
      · right
        exact mem_decPartitionsAux_of_sortedGE fuel m (n + 1) (by omega) hs hpos (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have hr := hs.pairwise.rel_head_tail (by simpa using hx')
            rw [List.head_cons] at hr
            exact hr.trans (by omega)) hsum

private lemma decPartitions_six_props :
    ∀ l ∈ decPartitionsAux 13 6 6,
      l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = 6 := by
  decide

private lemma ofListSix_parts {l : List ℕ} (hl : l ∈ decPartitionsAux 13 6 6) :
    (ofListSix l).parts = (l : Multiset ℕ) := by
  have ⟨_, hpos, hsum⟩ := decPartitions_six_props l hl
  rw [ofListSix, dite_eq_left_of_eq_true (eq_true hsum), ofSums_parts]
  exact Multiset.filter_eq_self.mpr fun a ha ↦ (hpos a (Multiset.mem_coe.mp ha)).ne'

private lemma ofListSix_stats {l : List ℕ} (hl : l ∈ decPartitionsAux 13 6 6) :
    (ofListSix l).parts.card = l.length ∧
      (ofListSix l).numOnes = l.count 1 ∧
      (ofListSix l).rank = listRank l ∧
      (ofListSix l).crank' = listCrank l := by
  have ⟨hsort, hpos, hsum⟩ := decPartitions_six_props l hl
  have hparts := ofListSix_parts hl
  have hcard : (ofListSix l).parts.card = l.length := by rw [hparts, Multiset.coe_card]
  have hones : (ofListSix l).numOnes = l.count 1 := by
    rw [numOnes_def, hparts, Multiset.coe_count]
  have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hsum
  have hhead_mem : l.headD 0 ∈ l := by
    cases l with
    | nil => contradiction
    | cons a t => simp
  have hhead_pos : 0 < l.headD 0 := hpos _ hhead_mem
  have hmax : (ofListSix l).largestPart = l.headD 0 := by
    rw [largestPart_eq_iff hhead_pos, hparts]
    refine ⟨Multiset.mem_coe.mpr hhead_mem, fun a ha ↦ ?_⟩
    cases l with
    | nil => contradiction
    | cons b t =>
      simp only [List.headD_cons]
      rcases List.mem_cons.mp (Multiset.mem_coe.mp ha) with rfl | hat
      · exact le_rfl
      · have hr := hsort.pairwise.rel_head_tail hat
        simpa using hr
  have hrank : (ofListSix l).rank = listRank l := by
    rw [rank_def, hmax, hcard, listRank]
  have hgt : (ofListSix l).numPartsGtOnes = (l.filter (l.count 1 < ·)).length := by
    rw [numPartsGtOnes_def, hones, hparts]
    change (Multiset.filter (fun x ↦ l.count 1 < x) (l : Multiset ℕ)).card = _
    rw [Multiset.filter_coe, Multiset.coe_card]
  have hcrank : (ofListSix l).crank' = listCrank l := by
    rw [crank_def', hones, hmax, hgt, listCrank]
  exact ⟨hcard, hones, hrank, hcrank⟩

private lemma univ_partition_six_eq :
    (Finset.univ : Finset (6 : ℕ).Partition) =
      ((decPartitionsAux 13 6 6).map ofListSix).toFinset := by
  ext p
  simp only [Finset.mem_univ, List.mem_toFinset, List.mem_map, true_iff]
  refine ⟨p.parts.sort (· ≥ ·), mem_decPartitionsAux_of_sortedGE 13 6 6 (by omega)
    (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
    (fun x hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
    (fun x hx ↦ p.le_of_mem_parts ((Multiset.mem_sort (· ≥ ·)).mp hx)) p.sum_sort_parts, ?_⟩
  ext1
  have hsum : (p.parts.sort (· ≥ ·)).sum = 6 := p.sum_sort_parts
  rw [ofListSix, dite_eq_left_of_eq_true (eq_true hsum), ofSums_parts]
  rw [Multiset.filter_eq_self.mpr (fun a ha ↦ (p.parts_pos (by simpa using ha)).ne'),
    Multiset.sort_eq]

private lemma nodup_map_ofListSix : ((decPartitionsAux 13 6 6).map ofListSix).Nodup := by
  have hnd : (decPartitionsAux 13 6 6).Nodup := by decide
  have hinj : ∀ l₁ ∈ decPartitionsAux 13 6 6, ∀ l₂ ∈ decPartitionsAux 13 6 6,
      (∀ k < 7, l₁.count k = l₂.count k) → l₁ = l₂ := by decide
  refine hnd.map_on fun l₁ hl₁ l₂ hl₂ heq ↦ hinj l₁ hl₁ l₂ hl₂ fun k _ ↦ ?_
  have hm : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ) := by
    rw [← ofListSix_parts hl₁, ← ofListSix_parts hl₂, heq]
  simpa [Multiset.coe_count] using congrArg (Multiset.count k) hm

/-- Concrete non-vacuity and separating witnesses for `rank`, `crank`, `beckNT`, and `beckMOmega`:
`2+1+1+1` has rank `-2` and crank `-3`; `4+2+2` has crank `4`; and at `n = 6`,
`NT(2, 8, 6) - NT(6, 8, 6) = -2` and `M_ω(1, 4, 6) - M_ω(3, 4, 6) = 2`. -/
private theorem rank_crank_witnesses :
    (ofSums 5 {2, 1, 1, 1} rfl).rank = -2 ∧
      (ofSums 5 {2, 1, 1, 1} rfl).crank' = -3 ∧
      (ofSums 8 {4, 2, 2} rfl).crank' = 4 ∧
      (beckNT 2 8 6 : ℤ) - (beckNT 6 8 6 : ℤ) = -2 ∧
      (beckMOmega 1 4 6 : ℤ) - (beckMOmega 3 4 6 : ℤ) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcard : (ofSums 5 {2, 1, 1, 1} rfl).parts.card = 4 := by decide
    have hmax : (ofSums 5 {2, 1, 1, 1} rfl).largestPart = 2 := by
      rw [largestPart_eq_iff (by omega)]
      decide
    rw [rank_def, hmax, hcard]
    norm_num
  · have hones : (ofSums 5 {2, 1, 1, 1} rfl).numOnes = 3 := by
      rw [numOnes_def]
      decide
    have hgt : (ofSums 5 {2, 1, 1, 1} rfl).numPartsGtOnes = 0 := by
      rw [numPartsGtOnes_def, hones]
      decide
    rw [crank_of_numOnes_pos (by omega), hgt, hones]
    norm_num
  · have hones : (ofSums 8 {4, 2, 2} rfl).numOnes = 0 := by
      rw [numOnes_def]
      decide
    have hmax : (ofSums 8 {4, 2, 2} rfl).largestPart = 4 := by
      rw [largestPart_eq_iff (by omega)]
      decide
    rw [crank_of_numOnes_eq_zero hones, hmax]
    norm_num
  · have hnt : ∀ r : ℤ, beckNT r 8 6 =
        ((decPartitionsAux 13 6 6).map fun l ↦
          if listRank l ≡ r [ZMOD 8] then l.length else 0).sum := fun r ↦ by
      rw [beckNT_def, Finset.sum_filter, univ_partition_six_eq,
        List.sum_toFinset _ nodup_map_ofListSix, List.map_map]
      apply congrArg List.sum
      refine List.map_congr_left fun l hl ↦ ?_
      have hs := ofListSix_stats hl
      simp [hs.1, hs.2.2.1]
    rw [hnt 2, hnt 6]
    decide
  · have hmo : ∀ r : ℤ, beckMOmega r 4 6 =
        ((decPartitionsAux 13 6 6).map fun l ↦
          if listCrank l ≡ r [ZMOD 4] then l.count 1 else 0).sum := fun r ↦ by
      rw [beckMOmega_def, Finset.sum_filter, univ_partition_six_eq,
        List.sum_toFinset _ nodup_map_ofListSix, List.map_map]
      apply congrArg List.sum
      refine List.map_congr_left fun l hl ↦ ?_
      have hs := ofListSix_stats hl
      simp [hs.2.1, hs.2.2.2]
    rw [hmo 1, hmo 3]
    decide

end Nat.Partition

/-! ### Section 2: Formal $q$-Binomial Identity and Weighted Partition Products -/

namespace PowerSeries

open TauCeti (qPochhammer qPochhammer_def qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ' qPochhammer_add qPochhammer_zero_left)

section FormalQBinomial

variable {R : Type*} [CommRing R]

private lemma cc_qPochhammer_self {q : R⟦X⟧} (hq : constantCoeff q = 0) (k : ℕ) :
    constantCoeff (qPochhammer q q k) = 1 := by
  rw [qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [hq]

private lemma dvd_one_sub_mul_pow (t : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - t * q ^ i) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right
      ((pow_dvd_pow (X : R⟦X⟧) hi).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) i)) t)⟩

private lemma cc_tprod_one_sub_mul_pow' [TopologicalSpace R] [T2Space R] {t q : R⟦X⟧}
    (ht : constantCoeff t = 0) (hq : constantCoeff q = 0) :
    constantCoeff (∏' n : ℕ, (1 - t * q ^ n)) = 1 := by
  rw [constantCoeff_tprod_one_sub_mul_pow t hq, ht, sub_zero]

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma dvd_cancel_unit {a b : R⟦X⟧} (ha : constantCoeff a = 1) {d : ℕ}
    (h : X ^ (d + 1) ∣ a * b) : X ^ (d + 1) ∣ b := by
  obtain ⟨u, hu⟩ := isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)
  rw [← hu] at h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    dvd_mul_of_dvd_right h (u⁻¹ : (R⟦X⟧)ˣ).val

private lemma hasSum_of_X_pow_dvd_sum_sub [TopologicalSpace R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (B : ℕ → ℕ) (hsupp : ∀ d m, B d ≤ m → X ^ (d + 1) ∣ f m)
    (heq : ∀ d, coeff d (∑ m ∈ Finset.range (B d), f m) = coeff d g) : HasSum f g := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

private lemma X_pow_dvd_sum_sub_of_hasSum [TopologicalSpace R] [T2Space R] {f : ℕ → R⟦X⟧}
    {g : R⟦X⟧} (hf : HasSum f g) {d B : ℕ} (hB : ∀ m, B ≤ m → X ^ (d + 1) ∣ f m) :
    X ^ (d + 1) ∣ (∑ m ∈ Finset.range B, f m) - g := by
  rw [X_pow_dvd_iff]
  intro e he
  rw [map_sub, sub_eq_zero, map_sum]
  exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hB m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e he).unique
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf e)

private lemma X_pow_dvd_tprod_sub_prod_range [TopologicalSpace R] [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma one_add_tsum_pow_succ_eq_invOfUnit [TopologicalSpace R] [T2Space R]
    {u : R⟦X⟧} (hu : constantCoeff u = 0) :
    1 + ∑' j : ℕ, u ^ (j + 1) = invOfUnit (1 - u) 1 := by
  have hcc : constantCoeff (1 - u) = 1 := by simp [hu]
  have hsum : HasSum (fun j : ℕ ↦ u ^ (j + 1)) (invOfUnit (1 - u) 1 - 1) := by
    refine hasSum_of_X_pow_dvd_sum_sub (· + 1) (fun d m hm ↦ ?_) fun d ↦ ?_
    · exact (pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ m + 1)).trans
        (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) (m + 1))
    · refine coeff_eq_of_X_pow_dvd_sub ?_
      have hgeom : (1 - u) * ((∑ j ∈ Finset.range (d + 1), u ^ (j + 1)) -
          (invOfUnit (1 - u) 1 - 1)) = -u ^ (d + 2) := by
        have hg : (1 - u) * ∑ j ∈ Finset.range (d + 2), u ^ j = 1 - u ^ (d + 2) :=
          mul_neg_geom_sum u (d + 2)
        rw [Finset.sum_range_succ', pow_zero] at hg
        rw [mul_sub, mul_sub, mul_invOfUnit _ 1 hcc, mul_one]
        linear_combination hg
      have hdvd : X ^ (d + 1) ∣ (1 - u) * ((∑ j ∈ Finset.range (d + 1), u ^ (j + 1)) -
          (invOfUnit (1 - u) 1 - 1)) := by
        rw [hgeom]
        exact dvd_neg.mpr ((pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ d + 2)).trans
          (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) (d + 2)))
      exact dvd_cancel_unit hcc hdvd
  rw [hsum.tsum_eq]
  abel

private lemma invOfUnit_mul_invOfUnit {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hcc : constantCoeff (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hcc,
    show a * b * (invOfUnit a 1 * invOfUnit b 1) =
      (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

private lemma invOfUnit_prod_eq_prod_invOfUnit {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    invOfUnit (∏ i ∈ s, f i) 1 = ∏ i ∈ s, invOfUnit (f i) 1 := by
  have hcc : constantCoeff (∏ i ∈ s, f i) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one hf
  refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hcc, ← Finset.prod_mul_distrib]
  exact (Finset.prod_eq_one fun i hi ↦ mul_invOfUnit _ 1 (hf i hi)).symm

private lemma hasSum_qBinomialSeries_aux [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) {q t : R⟦X⟧} (hq : constantCoeff q = 0) (ht : constantCoeff t = 0) :
    HasSum (fun k : ℕ ↦ qPochhammer a q k * invOfUnit (qPochhammer q q k) 1 * t ^ k)
      ((∏' n : ℕ, (1 - a * t * q ^ n)) * invOfUnit (∏' n : ℕ, (1 - t * q ^ n)) 1) := by
  let c : ℕ → R⟦X⟧ := fun k ↦ qPochhammer a q k * invOfUnit (qPochhammer q q k) 1
  have h1_inv : invOfUnit (1 : R⟦X⟧) 1 = 1 :=
    (isUnit_one (M := R⟦X⟧)).mul_left_cancel (by rw [mul_invOfUnit _ 1 (by simp), mul_one])
  have hc0 : c 0 = 1 := by simp [c, qPochhammer_zero, h1_inv]
  have hc_rec : ∀ k : ℕ, (1 - q ^ (k + 1)) * c (k + 1) = (1 - a * q ^ k) * c k := fun k ↦ by
    dsimp [c]
    have hcc := cc_qPochhammer_self hq k
    have hcc1 := cc_qPochhammer_self hq (k + 1)
    have hmul : qPochhammer q q (k + 1) *
        ((1 - q ^ (k + 1)) * (qPochhammer a q (k + 1) * invOfUnit (qPochhammer q q (k + 1)) 1)) =
        qPochhammer q q (k + 1) *
          ((1 - a * q ^ k) * (qPochhammer a q k * invOfUnit (qPochhammer q q k) 1)) := by
      have h1 : qPochhammer q q (k + 1) * invOfUnit (qPochhammer q q (k + 1)) 1 = 1 :=
        mul_invOfUnit _ 1 hcc1
      have h2 : qPochhammer q q k * invOfUnit (qPochhammer q q k) 1 = 1 :=
        mul_invOfUnit _ 1 hcc
      calc qPochhammer q q (k + 1) *
            ((1 - q ^ (k + 1)) * (qPochhammer a q (k + 1) * invOfUnit (qPochhammer q q (k + 1)) 1))
          = (1 - q ^ (k + 1)) * qPochhammer a q (k + 1) *
              (qPochhammer q q (k + 1) * invOfUnit (qPochhammer q q (k + 1)) 1) := by ring
        _ = (1 - q ^ (k + 1)) * (qPochhammer a q k * (1 - a * q ^ k)) * 1 := by
              rw [h1, qPochhammer_succ]
        _ = (qPochhammer q q k * (1 - q ^ (k + 1))) * ((1 - a * q ^ k) *
              (qPochhammer a q k * invOfUnit (qPochhammer q q k) 1)) := by
              have : (qPochhammer q q k * (1 - q ^ (k + 1))) *
                  ((1 - a * q ^ k) * (qPochhammer a q k * invOfUnit (qPochhammer q q k) 1)) =
                  (1 - q ^ (k + 1)) * (1 - a * q ^ k) * qPochhammer a q k *
                    (qPochhammer q q k * invOfUnit (qPochhammer q q k) 1) := by ring
              rw [this, h2, mul_one]; ring
        _ = qPochhammer q q (k + 1) *
              ((1 - a * q ^ k) * (qPochhammer a q k * invOfUnit (qPochhammer q q k) 1)) := by
              rw [qPochhammer_succ, ← pow_succ']
    exact (isUnit_iff_constantCoeff.mpr (hcc1 ▸ isUnit_one)).mul_left_cancel hmul
  have hdiff : ∀ d (u : R⟦X⟧), constantCoeff u = 0 →
      X ^ (d + 1) ∣ (1 - u) * (∑ k ∈ Finset.range (d + 1), c k * u ^ k) -
        (1 - a * u) * (∑ k ∈ Finset.range (d + 1), c k * (u * q) ^ k) := by
    intro d u hu
    have hid : (1 - u) * (∑ k ∈ Finset.range (d + 1), c k * u ^ k) -
        (1 - a * u) * (∑ k ∈ Finset.range (d + 1), c k * (u * q) ^ k) =
        (-c d * u ^ (d + 1) + a * c d * q ^ d * u ^ (d + 1)) := by
      have h1 : (1 - u) * (∑ k ∈ Finset.range (d + 1), c k * u ^ k) =
          c 0 + (∑ k ∈ Finset.range d, (c (k + 1) - c k) * u ^ (k + 1)) - c d * u ^ (d + 1) := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have ha : (∑ k ∈ Finset.range (d + 1), c k * u ^ k) =
            c 0 + ∑ k ∈ Finset.range d, c (k + 1) * u ^ (k + 1) := by
          rw [Finset.sum_range_succ']; simp [add_comm]
        have hb : (∑ k ∈ Finset.range (d + 1), u * (c k * u ^ k)) =
            (∑ k ∈ Finset.range d, c k * u ^ (k + 1)) + c d * u ^ (d + 1) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring
          · rw [pow_succ']; ring
        rw [ha, hb, show c 0 + ∑ k ∈ Finset.range d, c (k + 1) * u ^ (k + 1) -
            (∑ k ∈ Finset.range d, c k * u ^ (k + 1) + c d * u ^ (d + 1)) =
            c 0 + ((∑ k ∈ Finset.range d, c (k + 1) * u ^ (k + 1)) -
              ∑ k ∈ Finset.range d, c k * u ^ (k + 1)) - c d * u ^ (d + 1) by ring,
          ← Finset.sum_sub_distrib]
        simp_rw [← sub_mul]
      have h2 : (1 - a * u) * (∑ k ∈ Finset.range (d + 1), c k * (u * q) ^ k) =
          c 0 + (∑ k ∈ Finset.range d, (c (k + 1) * q ^ (k + 1) - a * c k * q ^ k) * u ^ (k + 1)) -
            a * c d * q ^ d * u ^ (d + 1) := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have ha : (∑ k ∈ Finset.range (d + 1), c k * (u * q) ^ k) =
            c 0 + ∑ k ∈ Finset.range d, c (k + 1) * q ^ (k + 1) * u ^ (k + 1) := by
          rw [Finset.sum_range_succ']; simp only [pow_zero, mul_one, mul_pow]
          rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hb : (∑ k ∈ Finset.range (d + 1), a * u * (c k * (u * q) ^ k)) =
            (∑ k ∈ Finset.range d, a * c k * q ^ k * u ^ (k + 1)) +
              a * c d * q ^ d * u ^ (d + 1) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_pow, pow_succ']; ring
          · rw [mul_pow, pow_succ']; ring
        rw [ha, hb, show c 0 + ∑ k ∈ Finset.range d, c (k + 1) * q ^ (k + 1) * u ^ (k + 1) -
            (∑ k ∈ Finset.range d, a * c k * q ^ k * u ^ (k + 1) +
              a * c d * q ^ d * u ^ (d + 1)) =
            c 0 + ((∑ k ∈ Finset.range d, c (k + 1) * q ^ (k + 1) * u ^ (k + 1)) -
              ∑ k ∈ Finset.range d, a * c k * q ^ k * u ^ (k + 1)) -
              a * c d * q ^ d * u ^ (d + 1) by ring,
          ← Finset.sum_sub_distrib]
        simp_rw [← sub_mul]
      rw [h1, h2]
      have hmid : (∑ k ∈ Finset.range d, (c (k + 1) - c k) * u ^ (k + 1)) -
          (∑ k ∈ Finset.range d,
            (c (k + 1) * q ^ (k + 1) - a * c k * q ^ k) * u ^ (k + 1)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hr := hc_rec k
        linear_combination u ^ (k + 1) * hr
      linear_combination hmid
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) (d + 1)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) (d + 1)) _)
  have hiter : ∀ d N,
      X ^ (d + 1) ∣ (∏ n ∈ Finset.range N, (1 - t * q ^ n)) *
          (∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
        (∏ n ∈ Finset.range N, (1 - a * t * q ^ n)) *
          (∑ k ∈ Finset.range (d + 1), c k * (t * q ^ N) ^ k) := by
    intro d N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hstep := hdiff d (t * q ^ N) (by simp [ht])
      have heq : (∏ n ∈ Finset.range N, (1 - t * q ^ n)) * (1 - t * q ^ N) *
            (∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
          (∏ n ∈ Finset.range N, (1 - a * t * q ^ n)) * (1 - a * t * q ^ N) *
            (∑ k ∈ Finset.range (d + 1), c k * (t * q ^ (N + 1)) ^ k) =
          (1 - t * q ^ N) *
            ((∏ n ∈ Finset.range N, (1 - t * q ^ n)) * (∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
             (∏ n ∈ Finset.range N, (1 - a * t * q ^ n)) *
               (∑ k ∈ Finset.range (d + 1), c k * (t * q ^ N) ^ k)) +
          (∏ n ∈ Finset.range N, (1 - a * t * q ^ n)) *
            ((1 - t * q ^ N) * (∑ k ∈ Finset.range (d + 1), c k * (t * q ^ N) ^ k) -
             (1 - a * (t * q ^ N)) *
               (∑ k ∈ Finset.range (d + 1), c k * ((t * q ^ N) * q) ^ k)) := by
        rw [mul_assoc t (q ^ N) q, ← pow_succ]; ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_right hstep _)
  have hcc_t : constantCoeff (∏' n : ℕ, (1 - t * q ^ n)) = 1 := cc_tprod_one_sub_mul_pow' ht hq
  refine hasSum_of_X_pow_dvd_sum_sub (· + 1) (fun d m hm ↦ ?_) fun d ↦ ?_
  · exact dvd_mul_of_dvd_right
      ((pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ m)).trans
        (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ht) m)) _
  · refine coeff_eq_of_X_pow_dvd_sub ?_
    set N := d + 1
    have ht_tail : X ^ (d + 1) ∣ (∑ k ∈ Finset.range (d + 1), c k * (t * q ^ N) ^ k) - 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, hc0, add_sub_cancel_right]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right ?_ _
      have hN_mul : d + 1 ≤ N * (k + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos k)
      have hqN : X ^ N ∣ t * q ^ N :=
        dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) N) t
      have hk1 : X ^ (N * (k + 1)) ∣ (t * q ^ N) ^ (k + 1) := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd hqN (k + 1)
      exact (pow_dvd_pow (X : R⟦X⟧) hN_mul).trans hk1
    have hp1 : X ^ (d + 1) ∣ (∏' n : ℕ, (1 - t * q ^ n)) - ∏ n ∈ Finset.range N, (1 - t * q ^ n) :=
      X_pow_dvd_tprod_sub_prod_range (dvd_one_sub_mul_pow t hq) d N fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right
          ((pow_dvd_pow (X : R⟦X⟧) hi).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) i)) t)
    have hp2 : X ^ (d + 1) ∣ (∏' n : ℕ, (1 - a * t * q ^ n)) -
        ∏ n ∈ Finset.range N, (1 - a * t * q ^ n) :=
      X_pow_dvd_tprod_sub_prod_range (dvd_one_sub_mul_pow (a * t) hq) d N fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right
          ((pow_dvd_pow (X : R⟦X⟧) hi).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) i)) (a * t))
    have hprod_mul : X ^ (d + 1) ∣
        (∏' n : ℕ, (1 - t * q ^ n)) * (∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
          (∏' n : ℕ, (1 - a * t * q ^ n)) := by
      have hcomb : (∏' n : ℕ, (1 - t * q ^ n)) * (∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
          (∏' n : ℕ, (1 - a * t * q ^ n)) =
          ((∏' n : ℕ, (1 - t * q ^ n)) - ∏ n ∈ Finset.range N, (1 - t * q ^ n)) *
            (∑ k ∈ Finset.range (d + 1), c k * t ^ k) +
          ((∏ n ∈ Finset.range N, (1 - t * q ^ n)) * (∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
            (∏ n ∈ Finset.range N, (1 - a * t * q ^ n)) *
              (∑ k ∈ Finset.range (d + 1), c k * (t * q ^ N) ^ k)) +
          (∏ n ∈ Finset.range N, (1 - a * t * q ^ n)) *
            ((∑ k ∈ Finset.range (d + 1), c k * (t * q ^ N) ^ k) - 1) -
          ((∏' n : ℕ, (1 - a * t * q ^ n)) - ∏ n ∈ Finset.range N, (1 - a * t * q ^ n)) := by
        ring
      rw [hcomb]
      exact dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_left hp1 _) (hiter d N))
        (dvd_mul_of_dvd_right ht_tail _)) hp2
    have hdiff_mul : (∏' n : ℕ, (1 - t * q ^ n)) *
        ((∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
          (∏' n : ℕ, (1 - a * t * q ^ n)) * invOfUnit (∏' n : ℕ, (1 - t * q ^ n)) 1) =
        (∏' n : ℕ, (1 - t * q ^ n)) * (∑ k ∈ Finset.range (d + 1), c k * t ^ k) -
          (∏' n : ℕ, (1 - a * t * q ^ n)) := by
      rw [mul_sub, mul_left_comm, mul_invOfUnit _ 1 hcc_t, mul_one]
    exact dvd_cancel_unit hcc_t (hdiff_mul ▸ hprod_mul)

/-- **Formal non-terminating $q$-binomial theorem** in `R⟦X⟧`: whenever `constantCoeff q = 0` and
`constantCoeff t = 0`, the series $\sum_{k=0}^\infty \frac{(a; q)_k}{(q; q)_k} t^k$ converges in
`PowerSeries.WithPiTopology` to $(a t; q)_\infty (t; q)_\infty^{-1}$. -/
theorem hasSum_qBinomialSeries [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) {q t : R⟦X⟧} (hq : constantCoeff q = 0) (ht : constantCoeff t = 0) :
    HasSum (fun k : ℕ ↦ qPochhammer a q k * invOfUnit (qPochhammer q q k) 1 * t ^ k)
      ((∏' n : ℕ, (1 - a * t * q ^ n)) * invOfUnit (∏' n : ℕ, (1 - t * q ^ n)) 1) :=
  hasSum_qBinomialSeries_aux a hq ht

/-- **Product form of the formal $q$-binomial theorem** in `R⟦X⟧`:
$\bigl(\prod_{n=0}^\infty (1 - t q^n)\bigr) \sum_{k=0}^\infty \frac{(a; q)_k}{(q; q)_k} t^k
= \prod_{n=0}^\infty (1 - a t q^n)$. -/
theorem qBinomialSeries_mul_tprod [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) {q t : R⟦X⟧} (hq : constantCoeff q = 0) (ht : constantCoeff t = 0) :
    (∏' n : ℕ, (1 - t * q ^ n)) *
        (∑' k : ℕ, qPochhammer a q k * invOfUnit (qPochhammer q q k) 1 * t ^ k) =
      ∏' n : ℕ, (1 - a * t * q ^ n) := by
  have hcc : constantCoeff (∏' n : ℕ, (1 - t * q ^ n)) = 1 := cc_tprod_one_sub_mul_pow' ht hq
  rw [(hasSum_qBinomialSeries a hq ht).tsum_eq, mul_left_comm, mul_invOfUnit _ 1 hcc, mul_one]

/-- Coefficient formula for the `part`-predicate and part-count power generating series
`Nat.Partition.genFun (fun i c ↦ if P i then z ^ c else 0)`. -/
theorem coeff_genFun_restricted_pow (P : ℕ → Prop) [DecidablePred P] (z : R) (n : ℕ) :
    coeff n (Nat.Partition.genFun (fun i c ↦ if P i then z ^ c else 0)) =
      ∑ p ∈ Nat.Partition.restricted n P, z ^ p.parts.card := by
  rw [Nat.Partition.coeff_genFun, Nat.Partition.restricted, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply]
  split_ifs with hp
  · have hprod : (∏ i ∈ p.parts.toFinset, if P i then z ^ p.parts.count i else 0) =
        ∏ i ∈ p.parts.toFinset, z ^ p.parts.count i :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hPi : P i := hp i (Multiset.mem_toFinset.mp hi)
        split_ifs
        rfl
    rw [hprod, Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]
  · push Not at hp
    obtain ⟨i, hi_mem, hi_not⟩ := hp
    refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi_mem) ?_
    split_ifs
    rfl

/-- Infinite-product representation of the restricted part-count power generating series via
`Nat.Partition.genFun_eq_tprod`. -/
theorem genFun_restricted_pow_eq_tprod [TopologicalSpace R] [T2Space R]
    (P : ℕ → Prop) [DecidablePred P] (z : R) :
    Nat.Partition.genFun (fun i c ↦ if P i then z ^ c else 0) =
      ∏' i : ℕ, (if P (i + 1) then invOfUnit (1 - C z * (X : R⟦X⟧) ^ (i + 1)) 1 else 1) := by
  rw [Nat.Partition.genFun_eq_tprod]
  congr 1
  funext i
  by_cases hi : P (i + 1)
  · simp only [hi, ↓reduceIte]
    have heq : (fun j : ℕ ↦ (z ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        fun j : ℕ ↦ (C z * (X : R⟦X⟧) ^ (i + 1)) ^ (j + 1) := by
      funext j
      rw [smul_eq_C_mul, mul_pow, map_pow, ← pow_mul]
    rw [heq]
    exact one_add_tsum_pow_succ_eq_invOfUnit (by simp)
  · simp [hi]

/-- Shift factorization `(z X; X)_∞ = (z X; X)_k * (z X^{k+1}; X)_∞` in `R⟦X⟧`. -/
theorem tprod_one_sub_shift_eq_qPochhammer_mul [TopologicalSpace R] [T2Space R]
    (z : R) (k : ℕ) :
    (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (n + 1))) =
      qPochhammer (C z * X) X k * ∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n)) := by
  have heq1 : (fun n : ℕ ↦ (1 - C z * (X : R⟦X⟧) ^ (n + 1))) =
      fun n : ℕ ↦ 1 - (C z * X) * (X : R⟦X⟧) ^ n := by
    funext n; rw [mul_assoc, ← pow_succ']
  have heq2 : (fun n : ℕ ↦ (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) =
      fun n : ℕ ↦ 1 - (C z * (X : R⟦X⟧) ^ (k + 1)) * (X : R⟦X⟧) ^ n := by
    funext n; rw [mul_assoc, ← pow_add]
  ext d
  refine coeff_eq_of_X_pow_dvd_sub ?_
  set N := max d k + 1
  have hp1 : X ^ (d + 1) ∣ (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (n + 1))) -
      ∏ n ∈ Finset.range (k + N), (1 - C z * (X : R⟦X⟧) ^ (n + 1)) := by
    rw [heq1]
    refine X_pow_dvd_tprod_sub_prod_range (dvd_one_sub_mul_pow (C z * X) constantCoeff_X) d
      (k + N) fun i hi ↦ ?_
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _)
  have hp2 : X ^ (d + 1) ∣ (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) -
      ∏ n ∈ Finset.range N, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n)) := by
    rw [heq2]
    refine X_pow_dvd_tprod_sub_prod_range
      (dvd_one_sub_mul_pow (C z * X ^ (k + 1)) constantCoeff_X) d N fun i hi ↦ ?_
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _)
  have hprod : ∏ i ∈ Finset.range (k + N), (1 - C z * (X : R⟦X⟧) ^ (i + 1)) =
      qPochhammer (C z * X) X k *
        ∏ i ∈ Finset.range N, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + i)) := by
    rw [Finset.prod_range_add]
    congr 1
    · rw [qPochhammer_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, ← pow_succ']
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 2
      ring
  have hsub : (∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (n + 1))) -
      qPochhammer (C z * X) X k * ∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n)) =
      ((∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (n + 1))) -
        ∏ n ∈ Finset.range (k + N), (1 - C z * (X : R⟦X⟧) ^ (n + 1))) -
      qPochhammer (C z * X) X k *
        ((∏' n : ℕ, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) -
          ∏ n ∈ Finset.range N, (1 - C z * (X : R⟦X⟧) ^ (k + 1 + n))) := by
    rw [hprod]; ring
  rw [hsub]
  exact dvd_sub hp1 (dvd_mul_of_dvd_right hp2 _)

end FormalQBinomial

end PowerSeries

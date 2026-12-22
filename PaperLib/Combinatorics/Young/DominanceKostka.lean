module

public import PaperLib.Combinatorics.Young.HookSum
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import TauCeti.Combinatorics.Young.Kostka

import Mathlib.Basic.Real.Basic
import TauCeti.Combinatorics.Young.Interlacing

/-!
# Dominance Positivity of Kostka Numbers, Two-Row Evaluations, and Corner-Removal Bounds

This module develops three foundational combinatorial results linking the dominance partial order
on Young diagrams and integer partitions to semistandard Young tableaux, Kostka numbers, and
removable corners:

1. **Positivity of Kostka numbers under dominance (`TauCeti.kostkaNumber_pos_of_dominates`,
   `TauCeti.kostkaNumber_pos_iff_dominates`, `TauCeti.kostkaNumber_ne_zero_iff_dominates`)**:
   complementing TauCeti's vanishing theorem `TauCeti.kostkaNumber_eq_zero_of_not_dominates`, we
   constructively build a semistandard Young tableau of shape `μ` and content `ν` whenever
   `μ.Dominates ν` by peeling off a horizontal strip corresponding to the last row of `ν` and
   inducting on the row count `(ofPartition ν).colLen 0`.
2. **Two-row partitions and exact Kostka numbers (`Nat.Partition.twoRow`,
   `TauCeti.kostkaNumber_twoRow`)**: for `2 * r ≤ n`, the two-row partition `[n - r, r]` (reducing
   to `Nat.Partition.indiscrete n` when `r = 0`) has exact Kostka numbers
   `K_{λ, [n - r, r]} = 1` when `λ = [n - j, j]` for some `j ≤ r`, and `0` otherwise.
3. **Dominance-preserving corner removal with a $3/2$ content-deficit bound
   (`YoungDiagram.exists_corner_dominates_and_content_le`,
   `YoungDiagram.exists_corner_dominates_and_content_le_real`,
   `Nat.Partition.exists_corner_dominates_and_content_le`)**: given `α, β` of equal size `k`
   with `α.Dominates β` and any removable corner `b` of `β`, there exists a removable corner `a` of
   `α` such that `(α.erase a).Dominates (β.erase b)` and
   `2 * ((k - 1 : ℤ) - cellContent a) ≤ 3 * ((k - 1 : ℤ) - cellContent b)` (equivalently
   `((k - 1 : ℝ) - cellContent a) ≤ (3 / 2 : ℝ) * ((k - 1 : ℝ) - cellContent b)`).
4. **Concrete witnesses**: positive and zero Kostka numbers at `n = 3`, two-row Kostka evaluations,
   and exact sharpness of the $3/2$ corner-removal ratio on `α = [2, 2]`, `β = [2, 1, 1]`,
   `b = (0, 1)` (where `k = 4`).

## Main declarations

- `TauCeti.diagramKostkaNumber_pos_of_dominates`, `TauCeti.kostkaNumber_pos_of_dominates`,
  `TauCeti.kostkaNumber_pos_iff_dominates`, `TauCeti.kostkaNumber_ne_zero_iff_dominates`:
  exact dominance characterization of positive Kostka numbers.
- `Nat.Partition.twoRow`, `Nat.Partition.twoRow_def`, `Nat.Partition.twoRow_parts`,
  `Nat.Partition.twoRow_zero`, `Nat.Partition.twoRow_inj`,
  `YoungDiagram.rowLen_ofPartition_twoRow_zero`, `YoungDiagram.rowLen_ofPartition_twoRow_one`,
  `YoungDiagram.rowLen_ofPartition_twoRow_add_two`,
  `YoungDiagram.colLen_zero_ofPartition_twoRow_le`,
  `TauCeti.kostkaNumber_twoRow_of_le`, `TauCeti.kostkaNumber_twoRow_eq_zero_of_not`,
  `TauCeti.kostkaNumber_twoRow`:
  two-row partition constructor and closed formula for two-row Kostka numbers.
- `YoungDiagram.exists_corner_dominates_and_content_le`,
  `YoungDiagram.exists_corner_dominates_and_content_le_real`,
  `Nat.Partition.exists_corner_dominates_and_content_le`,
  `Nat.Partition.exists_corner_dominates_and_content_le_real`:
  dominance-preserving corner removal with the sharp $3/2$ content-deficit bound.
- `TauCeti.kostkaNumber_three_witnesses`, `YoungDiagram.cornerRemoval_sharp_four_witness`:
  concrete positive, negative, and sharpness witnesses.
-/

public section

/-! ### Part 1: Positivity of Kostka numbers under dominance -/

namespace TauCeti

section DominanceKostkaHelpers

private theorem colLen_zero_le_of_dominates_of_card_eq {μ ν : YoungDiagram}
    (hcard : μ.card = ν.card) (hdom : μ.Dominates ν) :
    μ.colLen 0 ≤ ν.colLen 0 := by
  by_contra hlt
  have hlt' : ν.colLen 0 < μ.colLen 0 := Nat.lt_of_not_le hlt
  have hsum_ge : ν.card ≤ ∑ i ∈ Finset.range (ν.colLen 0), μ.rowLen i := by
    rw [YoungDiagram.card_eq_sum_range_rowLen ν le_rfl]
    exact YoungDiagram.dominates_iff.mp hdom (ν.colLen 0)
  have hpos : 0 < μ.rowLen (ν.colLen 0) :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt')
  have hsum_le : ∑ i ∈ Finset.range (ν.colLen 0 + 1), μ.rowLen i ≤ μ.card := by
    rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hlt')
  rw [Finset.sum_range_succ] at hsum_le
  omega

private theorem last_rowLen_le_of_dominates_of_card_eq {μ ν : YoungDiagram}
    (hcard : μ.card = ν.card) (hdom : μ.Dominates ν) {k' : ℕ} (hk : ν.colLen 0 = k' + 1) :
    μ.rowLen k' ≤ ν.rowLen k' := by
  have hμcol : μ.colLen 0 ≤ k' + 1 :=
    (colLen_zero_le_of_dominates_of_card_eq hcard hdom).trans_eq hk
  have hcard_μ : μ.card = ∑ i ∈ Finset.range (k' + 1), μ.rowLen i :=
    YoungDiagram.card_eq_sum_range_rowLen μ hμcol
  have hcard_ν : ν.card = ∑ i ∈ Finset.range (k' + 1), ν.rowLen i :=
    YoungDiagram.card_eq_sum_range_rowLen ν hk.le
  rw [Finset.sum_range_succ] at hcard_μ hcard_ν
  have hdom' := YoungDiagram.dominates_iff.mp hdom k'
  omega

private theorem sum_range_sub_antitone (r : ℕ → ℕ) (hanti : Antitone r) (t : ℕ) :
    ∑ i ∈ Finset.range t, (r i - r (i + 1)) = r 0 - r t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : r (t + 1) ≤ r t := hanti (Nat.le_succ t)
    have h2 : r t ≤ r 0 := hanti (Nat.zero_le t)
    omega

private theorem exists_boundedSSYT_of_dominates_aux :
    ∀ (k : ℕ) (μ ν : YoungDiagram),
      μ.card = ν.card → ν.colLen 0 = k → μ.Dominates ν →
      ∃ T : BoundedSSYT k μ, ⇑(SemistandardYoungTableau.content T.val) = ν.rowLen
  | 0, μ, ν, hcard, hk, _ => by
    have hνbot : ν = ⊥ := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rw [YoungDiagram.rowLen_bot, YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)]
    have hμbot : μ = ⊥ := by
      have hμc : μ.cells.card = 0 := by
        change μ.card = 0
        rw [hcard, hνbot]; simp
      exact YoungDiagram.ext (Finset.card_eq_zero.mp hμc)
    subst hμbot; subst hνbot
    refine ⟨⟨SemistandardYoungTableau.highestWeight ⊥, fun _ _ hc ↦ absurd hc (by simp)⟩, ?_⟩
    exact SemistandardYoungTableau.content_highestWeight ⊥
  | k' + 1, μ, ν, hcard, hk, hdom => by
    have hμcol : μ.colLen 0 ≤ k' + 1 :=
      (colLen_zero_le_of_dominates_of_card_eq hcard hdom).trans_eq hk
    have hlast_le : μ.rowLen k' ≤ ν.rowLen k' :=
      last_rowLen_le_of_dominates_of_card_eq hcard hdom hk
    set m : ℕ := ν.rowLen k'
    set d : ℕ := m - μ.rowLen k'
    let r : ℕ → ℕ := fun i ↦ if i ≤ k' then min d (μ.rowLen i - μ.rowLen k') else 0
    have hr_anti : Antitone r := by
      intro i j hij
      dsimp only [r]
      split_ifs with hj hi hi
      · exact min_le_min_left d (Nat.sub_le_sub_right (μ.rowLen_anti i j hij) _)
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hr_k' : r k' = 0 := by simp [r]
    have hr_0 : r 0 = d := by
      have h0 : ν.rowLen 0 ≤ μ.rowLen 0 := by
        simpa [Finset.sum_range_one] using YoungDiagram.dominates_iff.mp hdom 1
      have hm_le_ν0 : m ≤ ν.rowLen 0 := ν.rowLen_anti 0 k' (Nat.zero_le k')
      have hd_le : d ≤ μ.rowLen 0 - μ.rowLen k' := by omega
      simp [r, min_eq_left hd_le]
    let f : Fin k' → ℕ := fun i ↦ μ.rowLen i - (r i - r (i.val + 1))
    have hstep_le : ∀ i : ℕ, i < k' → r i - r (i + 1) ≤ μ.rowLen i - μ.rowLen (i + 1) := by
      intro i hi
      have hri : r i = min d (μ.rowLen i - μ.rowLen k') := by simp [r, hi.le]
      have hri1 : r (i + 1) = min d (μ.rowLen (i + 1) - μ.rowLen k') := by simp [r, hi]
      have hμ_i : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
      have hμ_k' : μ.rowLen k' ≤ μ.rowLen (i + 1) := μ.rowLen_anti (i + 1) k' hi
      rw [hri, hri1]
      omega
    have hf_bounds : ∀ i : Fin k', μ.rowLen (i.val + 1) ≤ f i ∧ f i ≤ μ.rowLen i := by
      intro i
      have hstep := hstep_le i.val i.isLt
      have hμ_i : μ.rowLen (i.val + 1) ≤ μ.rowLen i.val := μ.rowLen_anti _ _ (Nat.le_succ _)
      dsimp only [f]
      omega
    have hf_anti : Antitone f := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact ((hf_bounds j).2.trans (μ.rowLen_anti _ _ hlt)).trans (hf_bounds i).1
    let μ' : YoungDiagram := YoungDiagram.ofRowLensFin f hf_anti
    have hμ'_row : ∀ i : ℕ, μ'.rowLen i =
        if i < k' then μ.rowLen i - (r i - r (i + 1)) else 0 := by
      intro i
      split_ifs with hi
      · exact YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨i, hi⟩
      · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti (Nat.not_lt.mp hi)
    have hinter : μ.InterlacedBy μ' := by
      rw [YoungDiagram.interlacedBy_iff]
      intro i
      rw [hμ'_row i]
      split_ifs with hi
      · exact hf_bounds ⟨i, hi⟩
      · have hzero : μ.rowLen (i + 1) = 0 :=
          YoungDiagram.rowLen_eq_zero_iff.mpr (hμcol.trans (by omega))
        rw [hzero]
        exact ⟨le_rfl, Nat.zero_le _⟩
    let g : Fin k' → ℕ := fun i ↦ ν.rowLen i
    have hg_anti : Antitone g := fun _ _ hij ↦ ν.rowLen_anti _ _ hij
    let ν' : YoungDiagram := YoungDiagram.ofRowLensFin g hg_anti
    have hν'_row : ∀ i : ℕ, ν'.rowLen i = if i < k' then ν.rowLen i else 0 := by
      intro i
      split_ifs with hi
      · exact YoungDiagram.rowLen_ofRowLensFin g hg_anti ⟨i, hi⟩
      · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le g hg_anti (Nat.not_lt.mp hi)
    have hν'_col : ν'.colLen 0 = k' := by
      refine le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le g hg_anti) ?_
      rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
      · exact Nat.zero_le _
      · have hpos : 0 < ν'.rowLen (k' - 1) := by
          rw [hν'_row (k' - 1), ite_eq_left (by omega)]
          have hmem : ((k' - 1, 0) : ℕ × ℕ) ∈ ν :=
            YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
          exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
        have hlt : k' - 1 < ν'.colLen 0 :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
        omega
    have hsum_f : ∀ t : ℕ, t ≤ k' →
        ∑ i ∈ Finset.range t, μ'.rowLen i + (d - r t) = ∑ i ∈ Finset.range t, μ.rowLen i := by
      intro t ht
      have h1 : ∀ i ∈ Finset.range t,
          μ'.rowLen i + (r i - r (i + 1)) = μ.rowLen i := fun i hi ↦ by
        have hik : i < k' := (Finset.mem_range.mp hi).trans_le ht
        rw [hμ'_row i, ite_eq_left hik]
        have hstep := hstep_le i hik
        have hμ_i : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
        omega
      calc
        ∑ i ∈ Finset.range t, μ'.rowLen i + (d - r t)
            = ∑ i ∈ Finset.range t, μ'.rowLen i + ∑ i ∈ Finset.range t, (r i - r (i + 1)) := by
              rw [sum_range_sub_antitone r hr_anti t, hr_0]
        _ = ∑ i ∈ Finset.range t, (μ'.rowLen i + (r i - r (i + 1))) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ Finset.range t, μ.rowLen i := Finset.sum_congr rfl h1
    have hcard_μ' : μ'.card + m = μ.card := by
      have hμ_sum : μ.card = ∑ i ∈ Finset.range k', μ.rowLen i + μ.rowLen k' := by
        rw [YoungDiagram.card_eq_sum_range_rowLen μ hμcol, Finset.sum_range_succ]
      have hμ'_sum : μ'.card = ∑ i ∈ Finset.range k', μ'.rowLen i :=
        YoungDiagram.card_eq_sum_range_rowLen μ'
          (YoungDiagram.colLen_zero_ofRowLensFin_le f hf_anti)
      have hsf := hsum_f k' le_rfl
      rw [hr_k', Nat.sub_zero] at hsf
      omega
    have hcard_ν' : ν'.card + m = ν.card := by
      have hν_sum : ν.card = ∑ i ∈ Finset.range k', ν.rowLen i + m := by
        rw [YoungDiagram.card_eq_sum_range_rowLen ν hk.le, Finset.sum_range_succ]
      have hν'_sum : ν'.card = ∑ i ∈ Finset.range k', ν.rowLen i := by
        rw [YoungDiagram.card_eq_sum_range_rowLen ν' hν'_col.le]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hν'_row i, ite_eq_left (Finset.mem_range.mp hi)]
      omega
    have hcard' : μ'.card = ν'.card := by omega
    have hdom' : μ'.Dominates ν' := by
      rw [YoungDiagram.dominates_iff]
      intro t
      by_cases ht : t ≤ k'
      · have hν'_sum : ∑ i ∈ Finset.range t, ν'.rowLen i = ∑ i ∈ Finset.range t, ν.rowLen i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hν'_row i, ite_eq_left ((Finset.mem_range.mp hi).trans_le ht)]
        rw [hν'_sum]
        have hsf := hsum_f t ht
        by_cases hrt : d ≤ μ.rowLen t - μ.rowLen k'
        · have hrt_eq : r t = d := by simp [r, ht, min_eq_left hrt]
          rw [hrt_eq, Nat.sub_self, add_zero] at hsf
          rw [hsf]
          exact YoungDiagram.dominates_iff.mp hdom t
        · have hrt_eq : r t = μ.rowLen t - μ.rowLen k' := by
            simp [r, ht, min_eq_right (Nat.le_of_not_le hrt)]
          have hμ_t : μ.rowLen k' ≤ μ.rowLen t := μ.rowLen_anti t k' ht
          have hμ_sum : μ.card = ∑ i ∈ Finset.range (t + 1), μ.rowLen i +
              ∑ i ∈ Finset.Ico (t + 1) (k' + 1), μ.rowLen i := by
            rw [YoungDiagram.card_eq_sum_range_rowLen μ hμcol,
              Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ ht)]
          have hν_sum : ν.card = ∑ i ∈ Finset.range (t + 1), ν.rowLen i +
              ∑ i ∈ Finset.Ico (t + 1) (k' + 1), ν.rowLen i := by
            rw [YoungDiagram.card_eq_sum_range_rowLen ν hk.le,
              Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ ht)]
          have htail : ∑ i ∈ Finset.range t, μ'.rowLen i +
              ∑ i ∈ Finset.Ico (t + 1) (k' + 1), μ.rowLen i = μ'.card := by
            have hsf' := hsum_f t ht
            rw [hrt_eq] at hsf'
            rw [Finset.sum_range_succ] at hμ_sum
            omega
          have hdom_t1 := YoungDiagram.dominates_iff.mp hdom (t + 1)
          have hν_split : ∑ i ∈ Finset.range t, ν.rowLen i +
              ∑ i ∈ Finset.Ico t k', ν.rowLen i = ν'.card := by
            have hν'_sum' : ν'.card = ∑ i ∈ Finset.range k', ν.rowLen i := by
              rw [YoungDiagram.card_eq_sum_range_rowLen ν' hν'_col.le]
              exact Finset.sum_congr rfl fun i hi ↦ by
                rw [hν'_row i, ite_eq_left (Finset.mem_range.mp hi)]
            rw [hν'_sum', Finset.sum_range_add_sum_Ico _ ht]
          have hν_tail_le : ∑ i ∈ Finset.Ico (t + 1) (k' + 1), ν.rowLen i ≤
              ∑ i ∈ Finset.Ico t k', ν.rowLen i := by
            rw [← Finset.sum_Ico_add (fun i ↦ ν.rowLen i) t k' 1]
            exact Finset.sum_le_sum fun i _ ↦ ν.rowLen_anti i (1 + i) (by omega)
          omega
      · have hk'_le : k' ≤ t := Nat.le_of_not_le ht
        rw [← YoungDiagram.card_eq_sum_range_rowLen ν' (hν'_col.le.trans hk'_le),
          ← YoungDiagram.card_eq_sum_range_rowLen μ'
            ((YoungDiagram.colLen_zero_ofRowLensFin_le f hf_anti).trans hk'_le), hcard']
    obtain ⟨T', hT'⟩ := exists_boundedSSYT_of_dominates_aux k' μ' ν' hcard' hν'_col hdom'
    let T : BoundedSSYT (k' + 1) μ := BoundedSSYT.extend hinter T'
    refine ⟨T, funext fun i ↦ ?_⟩
    rcases lt_trichotomy i k' with hi | hi | hi
    · have hres : BoundedSSYT.restrictShape T = μ' := BoundedSSYT.restrictShape_extend hinter T'
      have h1 := BoundedSSYT.content_restrict T hres hi
      have h2 : BoundedSSYT.restrict T μ' hres = T' := by
        simpa [T] using (BoundedSSYT.fiberEquiv hinter).right_inv T'
      rw [← h1, h2, congrFun hT' i, hν'_row i, ite_eq_left hi]
    · subst hi
      have hsum_T : ∑ j ∈ Finset.range (i + 1), SemistandardYoungTableau.content T.val j = μ.card :=
        SemistandardYoungTableau.sum_content_eq_card fun c hc ↦
          BoundedSSYT.entry_lt T ((YoungDiagram.mem_cells _).mp hc)
      have hsum_T' : ∑ j ∈ Finset.range i, SemistandardYoungTableau.content T'.val j = μ'.card :=
        SemistandardYoungTableau.sum_content_eq_card fun c hc ↦
          BoundedSSYT.entry_lt T' ((YoungDiagram.mem_cells _).mp hc)
      have hsum_eq : ∑ j ∈ Finset.range i, SemistandardYoungTableau.content T.val j =
          ∑ j ∈ Finset.range i, SemistandardYoungTableau.content T'.val j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hres : BoundedSSYT.restrictShape T = μ' := BoundedSSYT.restrictShape_extend hinter T'
        have h1 := BoundedSSYT.content_restrict T hres (Finset.mem_range.mp hj)
        have h2 : BoundedSSYT.restrict T μ' hres = T' := by
          simpa [T] using (BoundedSSYT.fiberEquiv hinter).right_inv T'
        rw [← h1, h2]
      rw [Finset.sum_range_succ, hsum_eq, hsum_T'] at hsum_T
      omega
    · rw [BoundedSSYT.content_eq_zero T hi,
        YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)]

end DominanceKostkaHelpers

/-- **Positivity of diagram Kostka numbers under dominance.** If `μ` and `ν` are Young diagrams of
equal cardinality and `μ.Dominates ν`, then `diagramKostkaNumber μ ν.rowLen > 0`. -/
theorem diagramKostkaNumber_pos_of_dominates {μ ν : YoungDiagram} (hcard : μ.card = ν.card)
    (hdom : μ.Dominates ν) : 0 < diagramKostkaNumber μ ν.rowLen := by
  refine Nat.pos_of_ne_zero (diagramKostkaNumber_ne_zero_iff.mpr ?_)
  obtain ⟨T, hT⟩ := exists_boundedSSYT_of_dominates_aux (ν.colLen 0) μ ν hcard rfl hdom
  exact ⟨T.val, hT⟩

/-- **Positivity of partition Kostka numbers under dominance.** If `μ, ν ⊢ n` satisfy
`μ.Dominates ν`, then the Kostka number `K_{μ ν}` is strictly positive. -/
theorem kostkaNumber_pos_of_dominates {n : ℕ} {μ ν : n.Partition} (h : μ.Dominates ν) :
    0 < kostkaNumber μ ν := by
  rw [kostkaNumber_def]
  exact diagramKostkaNumber_pos_of_dominates (by simp)
    (YoungDiagram.dominates_ofPartition_iff.mpr h)

/-- **Dominance characterization of positive Kostka numbers.** For partitions `μ, ν ⊢ n`,
`0 < K_{μ ν}` if and only if `μ` dominates `ν`. -/
theorem kostkaNumber_pos_iff_dominates {n : ℕ} {μ ν : n.Partition} :
    0 < kostkaNumber μ ν ↔ μ.Dominates ν :=
  ⟨fun h ↦ dominates_of_kostkaNumber_ne_zero h.ne', kostkaNumber_pos_of_dominates⟩

/-- **Dominance characterization of nonzero Kostka numbers.** For partitions `μ, ν ⊢ n`,
`K_{μ ν} ≠ 0` if and only if `μ` dominates `ν`. -/
theorem kostkaNumber_ne_zero_iff_dominates {n : ℕ} {μ ν : n.Partition} :
    kostkaNumber μ ν ≠ 0 ↔ μ.Dominates ν :=
  ⟨dominates_of_kostkaNumber_ne_zero, fun h ↦ (kostkaNumber_pos_of_dominates h).ne'⟩

end TauCeti

/-! ### Part 2: Two-row partitions and exact two-row Kostka numbers -/

namespace Nat.Partition

/-- The **two-row partition** `(n - r, r)` of `n` for `2 * r ≤ n` (reducing to `indiscrete n`
when `r = 0`). -/
def twoRow (n r : ℕ) (hr : 2 * r ≤ n) : n.Partition :=
  Nat.Partition.ofSums n ({n - r, r} : Multiset ℕ) (by simp; omega)

/-- Explicit `Nat.Partition.ofSums` formula for `Nat.Partition.twoRow`. -/
theorem twoRow_def (n r : ℕ) (hr : 2 * r ≤ n) :
    twoRow n r hr = Nat.Partition.ofSums n ({n - r, r} : Multiset ℕ) (by simp; omega) :=
  (rfl)

/-- The parts of `twoRow n r hr` are `{n - r, r}` when `0 < r`, `{n}` when `r = 0` and `0 < n`,
and `0` when `n = 0`. -/
theorem twoRow_parts (n r : ℕ) (hr : 2 * r ≤ n) :
    (twoRow n r hr).parts =
      if 0 < r then ({n - r, r} : Multiset ℕ)
      else if 0 < n then {n}
      else 0 := by
  rw [twoRow_def]
  simp only [Nat.Partition.ofSums_parts]
  split_ifs with hr0 hn0
  · refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · have hr' : r = 0 := by omega
    subst hr'
    rw [Nat.sub_zero, Multiset.insert_eq_cons]
    refine Multiset.ext.mpr fun x ↦ ?_
    rw [Multiset.count_filter, Multiset.count_cons, Multiset.count_singleton,
      Multiset.count_singleton]
    split_ifs <;> omega
  · have hr' : r = 0 := by omega
    have hn' : n = 0 := by omega
    subst hr'; subst hn'
    simp

/-- When `r = 0`, `twoRow n 0 hr` equals the one-part partition `Nat.Partition.indiscrete n`. -/
@[simp, grind =]
theorem twoRow_zero (n : ℕ) (hr : 2 * 0 ≤ n := Nat.zero_le n) :
    twoRow n 0 hr = Nat.Partition.indiscrete n := by
  apply Nat.Partition.ext
  rw [twoRow_parts]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn, Nat.Partition.indiscrete_parts hn.ne']

/-- The decreasingly sorted parts of `twoRow n r hr`. -/
@[simp, grind =]
theorem sort_parts_twoRow (n r : ℕ) (hr : 2 * r ≤ n) :
    (twoRow n r hr).parts.sort (· ≥ ·) =
      if 0 < r then [n - r, r]
      else if 0 < n then [n]
      else [] := by
  rw [twoRow_parts]
  split_ifs with hr0 hn0
  · rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp; omega),
      Multiset.sort_singleton]
  · exact Multiset.sort_singleton _ _
  · exact Multiset.sort_zero _

/-- Two-row partitions of the same integer `n` are determined by their second-row parameter `r`. -/
theorem twoRow_inj {n r₁ r₂ : ℕ} {hr₁ : 2 * r₁ ≤ n} {hr₂ : 2 * r₂ ≤ n}
    (h : twoRow n r₁ hr₁ = twoRow n r₂ hr₂) : r₁ = r₂ := by
  have hs := congrArg (fun p : n.Partition ↦ p.parts.sort (· ≥ ·)) h
  rw [sort_parts_twoRow, sort_parts_twoRow] at hs
  split_ifs at hs with h1 h2 h3 h4 <;> simp_all

end Nat.Partition

namespace YoungDiagram

/-- The zeroth row of `ofPartition (twoRow n r hr)` has length `n - r`. -/
@[grind =]
theorem rowLen_ofPartition_twoRow_zero (n r : ℕ) (hr : 2 * r ≤ n) :
    (ofPartition (Nat.Partition.twoRow n r hr)).rowLen 0 = n - r := by
  rw [rowLen_ofPartition, Nat.Partition.sort_parts_twoRow]
  split_ifs with hr0 hn0 <;> simp <;> omega

/-- The first row of `ofPartition (twoRow n r hr)` has length `r`. -/
@[grind =]
theorem rowLen_ofPartition_twoRow_one (n r : ℕ) (hr : 2 * r ≤ n) :
    (ofPartition (Nat.Partition.twoRow n r hr)).rowLen 1 = r := by
  rw [rowLen_ofPartition, Nat.Partition.sort_parts_twoRow]
  split_ifs with hr0 hn0 <;> simp <;> omega

/-- Every row `i + 2` of `ofPartition (twoRow n r hr)` is empty. -/
@[grind =]
theorem rowLen_ofPartition_twoRow_add_two (n r : ℕ) (hr : 2 * r ≤ n) (i : ℕ) :
    (ofPartition (Nat.Partition.twoRow n r hr)).rowLen (i + 2) = 0 := by
  rw [rowLen_ofPartition, Nat.Partition.sort_parts_twoRow]
  split_ifs <;> simp

/-- The Young diagram of `twoRow n r hr` has at most two rows. -/
theorem colLen_zero_ofPartition_twoRow_le (n r : ℕ) (hr : 2 * r ≤ n) :
    (ofPartition (Nat.Partition.twoRow n r hr)).colLen 0 ≤ 2 := by
  rw [colLen_zero_ofPartition, Nat.Partition.twoRow_parts]
  split_ifs <;> simp

/-- Dominance between two-row partitions corresponds to reverse ordering of the second row:
`twoRow n j hj` dominates `twoRow n r hr` if and only if `j ≤ r`. -/
theorem dominates_twoRow_iff {n j r : ℕ} (hj : 2 * j ≤ n) (hr : 2 * r ≤ n) :
    (Nat.Partition.twoRow n j hj).Dominates (Nat.Partition.twoRow n r hr) ↔ j ≤ r := by
  rw [← dominates_ofPartition_iff, dominates_iff]
  constructor
  · intro h
    have h1 := h 1
    simp only [Finset.sum_range_one, rowLen_ofPartition_twoRow_zero] at h1
    omega
  · intro hjr k
    rcases k with _ | _ | k
    · simp
    · rw [Finset.sum_range_one, Finset.sum_range_one,
        rowLen_ofPartition_twoRow_zero, rowLen_ofPartition_twoRow_zero]
      omega
    · have hμ := colLen_zero_ofPartition_twoRow_le n j hj
      have hν := colLen_zero_ofPartition_twoRow_le n r hr
      rw [← card_eq_sum_range_rowLen _ (hμ.trans (by omega)),
        ← card_eq_sum_range_rowLen _ (hν.trans (by omega)),
        card_ofPartition, card_ofPartition]

/-- A partition `lam ⊢ n` dominates `twoRow n r hr` if and only if `lam = twoRow n j _` for some
`j ≤ r`. -/
theorem dominates_twoRow_iff_exists {n r : ℕ} (hr : 2 * r ≤ n) {lam : n.Partition} :
    lam.Dominates (Nat.Partition.twoRow n r hr) ↔
      ∃ (j : ℕ) (hj : j ≤ r), lam = Nat.Partition.twoRow n j (by omega) := by
  constructor
  · intro hdom
    have hcol : (ofPartition lam).colLen 0 ≤ 2 :=
      (TauCeti.colLen_zero_le_of_dominates_of_card_eq (by simp)
        (dominates_ofPartition_iff.mpr hdom)).trans (colLen_zero_ofPartition_twoRow_le n r hr)
    set j := (ofPartition lam).rowLen 1
    have hcard : (ofPartition lam).rowLen 0 + j = n := by
      have hc := card_eq_sum_range_rowLen (ofPartition lam) hcol
      rw [card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hc
      exact hc.symm
    have hanti : j ≤ (ofPartition lam).rowLen 0 :=
      (ofPartition lam).rowLen_anti 0 1 (Nat.zero_le 1)
    have hdom1 := dominates_iff.mp (dominates_ofPartition_iff.mpr hdom) 1
    simp only [Finset.sum_range_one, rowLen_ofPartition_twoRow_zero] at hdom1
    have hjr : j ≤ r := by omega
    refine ⟨j, hjr, ofPartition_injective (rowLen_injective (funext fun i ↦ ?_))⟩
    rcases i with _ | _ | i
    · rw [rowLen_ofPartition_twoRow_zero]; omega
    · rw [rowLen_ofPartition_twoRow_one]
    · rw [rowLen_ofPartition_twoRow_add_two,
        rowLen_eq_zero_iff.mpr (hcol.trans (by omega))]
  · rintro ⟨j, hj, rfl⟩
    exact (dominates_twoRow_iff (by omega) hr).mpr hj

end YoungDiagram

namespace TauCeti

/-- For `j ≤ r` with `2 * r ≤ n`, the Kostka number `K_{[n - j, j], [n - r, r]}` equals `1`. -/
theorem kostkaNumber_twoRow_of_le {n j r : ℕ} (hr : 2 * r ≤ n) (hj : j ≤ r) :
    kostkaNumber (Nat.Partition.twoRow n j (by omega)) (Nat.Partition.twoRow n r hr) = 1 := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.twoRow n j (by omega))
  set ν := YoungDiagram.ofPartition (Nat.Partition.twoRow n r hr)
  rw [kostkaNumber_def, diagramKostkaNumber_def, Nat.card_eq_one_iff_unique]
  have hex : ∃ T : SemistandardYoungTableau μ,
      ⇑(SemistandardYoungTableau.content T) = ν.rowLen := by
    refine kostkaNumber_ne_zero_iff.mp ?_
    exact (kostkaNumber_pos_of_dominates
      ((YoungDiagram.dominates_twoRow_iff (by omega) hr).mpr hj)).ne'
  obtain ⟨T₀, hT₀⟩ := hex
  refine ⟨⟨fun ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ ↦ Subtype.ext ?_⟩, ⟨⟨T₀, hT₀⟩⟩⟩
  have huniq : ∀ (T : SemistandardYoungTableau μ),
      ⇑(SemistandardYoungTableau.content T) = ν.rowLen →
      ∀ i c : ℕ, T i c =
        if (i, c) ∈ μ then if i = 0 ∧ c < n - r then 0 else 1 else 0 := by
    intro T hT i c
    by_cases hmem : (i, c) ∈ μ
    · rw [ite_eq_left hmem]
      have hbound : ∀ x ∈ μ.cells, T x.1 x.2 < 2 := by
        intro x hx
        by_contra hge
        have hpos : 0 < SemistandardYoungTableau.content T (T x.1 x.2) := by
          rw [SemistandardYoungTableau.content_apply]
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
        rw [congrFun hT (T x.1 x.2)] at hpos
        have hzero : ν.rowLen (T x.1 x.2) = 0 :=
          YoungDiagram.rowLen_eq_zero_iff.mpr
            ((YoungDiagram.colLen_zero_ofPartition_twoRow_le n r hr).trans (Nat.not_lt.mp hge))
        omega
      have hcard0 : (μ.cells.filter fun x ↦ T x.1 x.2 = 0).card = n - r := by
        rw [← SemistandardYoungTableau.content_apply, congrFun hT 0,
          YoungDiagram.rowLen_ofPartition_twoRow_zero]
      have hzeros_row0 : ∀ x ∈ μ.cells, T x.1 x.2 = 0 → x.1 = 0 := by
        intro x hx hx0
        have hle := SemistandardYoungTableau.le_entry T ((YoungDiagram.mem_cells _).mp hx)
        omega
      have hset0 : (μ.cells.filter fun x ↦ T x.1 x.2 = 0) =
          (Finset.range (n - r)).image (fun col ↦ (0, col)) := by
        have hdown : ∀ b₁ b₂ : ℕ, b₁ ≤ b₂ →
            (0, b₂) ∈ μ.cells.filter (fun x ↦ T x.1 x.2 = 0) →
            (0, b₁) ∈ μ.cells.filter (fun x ↦ T x.1 x.2 = 0) := by
          intro b₁ b₂ hb h2
          obtain ⟨hmem2, h02⟩ := Finset.mem_filter.mp h2
          dsimp only at h02
          have hmem1 : (0, b₁) ∈ μ :=
            μ.up_left_mem le_rfl hb ((YoungDiagram.mem_cells _).mp hmem2)
          have hle := T.row_weak_of_le hb ((YoungDiagram.mem_cells _).mp hmem2)
          exact Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hmem1, by dsimp only; omega⟩
        have hnot_ge : ∀ b : ℕ, n - r ≤ b →
            (0, b) ∉ μ.cells.filter (fun x ↦ T x.1 x.2 = 0) := by
          intro b hb hmem_b
          have hsub_b : (Finset.range (b + 1)).image (fun col ↦ (0, col)) ⊆
              μ.cells.filter (fun x ↦ T x.1 x.2 = 0) := by
            intro x hx
            obtain ⟨col, hcol, rfl⟩ := Finset.mem_image.mp hx
            exact hdown col b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hcol)) hmem_b
          have hle := Finset.card_le_card hsub_b
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
            Finset.card_range, hcard0] at hle
          omega
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro ⟨a, b⟩ hab
          obtain ⟨hmem', h0⟩ := Finset.mem_filter.mp hab
          have ha0 : a = 0 := hzeros_row0 (a, b) hmem' h0
          subst ha0
          have hb : b < n - r := by
            by_contra hge
            exact hnot_ge b (Nat.not_lt.mp hge) hab
          exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩
        · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
            Finset.card_range, hcard0]
      have h0_iff : T i c = 0 ↔ i = 0 ∧ c < n - r := by
        have hm' : (i, c) ∈ μ.cells.filter (fun x ↦ T x.1 x.2 = 0) ↔ T i c = 0 := by
          simp [hmem]
        rw [← hm', hset0, Finset.mem_image]
        constructor
        · rintro ⟨col, hcol, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨rfl, Finset.mem_range.mp hcol⟩
        · rintro ⟨rfl, hc⟩
          exact ⟨c, Finset.mem_range.mpr hc, rfl⟩
      split_ifs with hic
      · exact h0_iff.mpr hic
      · have hne0 : T i c ≠ 0 := mt h0_iff.mp hic
        have hlt2 : T i c < 2 := hbound (i, c) ((YoungDiagram.mem_cells _).mpr hmem)
        omega
    · rw [ite_eq_right hmem]
      exact T.zeros hmem
  exact SemistandardYoungTableau.ext fun i c ↦ by rw [huniq T₁ hT₁ i c, huniq T₂ hT₂ i c]

/-- If `lam` is not of the form `twoRow n j _` with `j ≤ r`, then
`kostkaNumber lam (twoRow n r hr) = 0`. -/
theorem kostkaNumber_twoRow_eq_zero_of_not {n r : ℕ} (hr : 2 * r ≤ n) {lam : n.Partition}
    (h : ¬ ∃ (j : ℕ) (hj : j ≤ r), lam = Nat.Partition.twoRow n j (by omega)) :
    kostkaNumber lam (Nat.Partition.twoRow n r hr) = 0 :=
  kostkaNumber_eq_zero_of_not_dominates (mt (YoungDiagram.dominates_twoRow_iff_exists hr).mp h)

/-- **Closed formula for two-row Kostka numbers.** For `2 * r ≤ n` and any partition `lam ⊢ n`,
`K_{lam, [n - r, r]}` equals `1` if `lam = [n - j, j]` for some `j ≤ r`, and `0` otherwise. -/
theorem kostkaNumber_twoRow {n r : ℕ} (hr : 2 * r ≤ n) (lam : n.Partition) :
    kostkaNumber lam (Nat.Partition.twoRow n r hr) =
      if ∃ (j : ℕ) (hj : j ≤ r), lam = Nat.Partition.twoRow n j (by omega) then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨j, hj, rfl⟩ := h
    exact kostkaNumber_twoRow_of_le hr hj
  · exact kostkaNumber_twoRow_eq_zero_of_not hr h

end TauCeti

/-! ### Part 3: Combinatorial corner-removal lemma under dominance -/

namespace YoungDiagram

private theorem sum_range_rowLen_erase {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, (μ.erase c).rowLen i =
      if c.1 < k then (∑ i ∈ Finset.range k, μ.rowLen i) - 1
      else ∑ i ∈ Finset.range k, μ.rowLen i := by
  have hrow : ∀ i : ℕ, (μ.erase c).rowLen i = if c.1 = i then μ.rowLen i - 1 else μ.rowLen i :=
    fun i ↦ hc.rowLen_erase
  simp_rw [hrow]
  split_ifs with hck
  · have hpos : 0 < μ.rowLen c.1 := by
      rw [hc.rowLen_eq_snd_add_one]
      exact Nat.succ_pos c.2
    have hsplit : ∑ i ∈ Finset.range k, (if c.1 = i then μ.rowLen i - 1 else μ.rowLen i) + 1 =
        ∑ i ∈ Finset.range k, μ.rowLen i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hck),
        ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hck)]
      have hcongr : ∑ i ∈ (Finset.range k).erase c.1,
          (if c.1 = i then μ.rowLen i - 1 else μ.rowLen i) =
          ∑ i ∈ (Finset.range k).erase c.1, μ.rowLen i :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi).symm
      rw [hcongr, ite_eq_left rfl]
      omega
    omega
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    exact ite_eq_right (by omega)

/-- **Dominance-preserving corner removal with a $3/2$ content-deficit bound (integer form).**
Let `α, β` be Young diagrams of equal cardinality with `α.Dominates β`. For every removable corner
`b` of `β`, there exists a removable corner `a` of `α` such that
`(α.erase a).Dominates (β.erase b)` and
`2 * ((β.card - 1 : ℤ) - cellContent a) ≤ 3 * ((β.card - 1 : ℤ) - cellContent b)`. -/
theorem exists_corner_dominates_and_content_le {α β : YoungDiagram} (hcard : α.card = β.card)
    (hdom : α.Dominates β) {b : ℕ × ℕ} (hb : β.IsCorner b) :
    ∃ a : ℕ × ℕ, α.IsCorner a ∧ (α.erase a).Dominates (β.erase b) ∧
      2 * ((β.card - 1 : ℤ) - cellContent a) ≤ 3 * ((β.card - 1 : ℤ) - cellContent b) := by
  classical
  set s₀ : ℕ := b.1
  set t : ℕ := β.rowLen s₀
  have ht_eq : t = b.2 + 1 := hb.rowLen_eq_snd_add_one
  have ht_pos : 1 ≤ t := by omega
  set q : ℕ := Nat.findGreatest
    (fun m ↦ ∑ i ∈ Finset.range m, α.rowLen i = ∑ i ∈ Finset.range m, β.rowLen i) s₀
  have hq_le : q ≤ s₀ := Nat.findGreatest_le s₀
  have hq_eq : ∑ i ∈ Finset.range q, α.rowLen i = ∑ i ∈ Finset.range q, β.rowLen i :=
    Nat.findGreatest_spec (P := fun m ↦ ∑ i ∈ Finset.range m, α.rowLen i =
      ∑ i ∈ Finset.range m, β.rowLen i) (Nat.zero_le s₀) (by simp)
  have hq_strict : ∀ m, q < m → m ≤ s₀ →
      ∑ i ∈ Finset.range m, β.rowLen i < ∑ i ∈ Finset.range m, α.rowLen i := by
    intro m hqm hms
    have hle := dominates_iff.mp hdom m
    have hne : ∑ i ∈ Finset.range m, α.rowLen i ≠ ∑ i ∈ Finset.range m, β.rowLen i :=
      Nat.findGreatest_is_greatest
        (P := fun m ↦ ∑ i ∈ Finset.range m, α.rowLen i = ∑ i ∈ Finset.range m, β.rowLen i)
        hqm hms
    omega
  set u : ℕ := α.rowLen q
  have hu_ge_βq : β.rowLen q ≤ u := by
    have hdom_q1 := dominates_iff.mp hdom (q + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hq_eq] at hdom_q1
    omega
  have hu_ge_t : t ≤ u := (β.rowLen_anti q s₀ hq_le).trans hu_ge_βq
  have hu_pos : 1 ≤ u := ht_pos.trans hu_ge_t
  have hq_lt_col : q < α.colLen 0 :=
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < α.rowLen q))
  set r₀ : ℕ := Nat.findGreatest (fun m ↦ α.rowLen m = u) (α.colLen 0)
  have hr₀_eq : α.rowLen r₀ = u :=
    Nat.findGreatest_spec (P := fun m ↦ α.rowLen m = u) hq_lt_col.le rfl
  have hq_le_r₀ : q ≤ r₀ := by
    by_contra hlt
    exact Nat.findGreatest_is_greatest (P := fun m ↦ α.rowLen m = u) (Nat.lt_of_not_le hlt)
      hq_lt_col.le rfl
  have hr₀_next_lt : α.rowLen (r₀ + 1) < u := by
    have hle : α.rowLen (r₀ + 1) ≤ u := hr₀_eq ▸ α.rowLen_anti r₀ (r₀ + 1) (Nat.le_succ r₀)
    have hne : α.rowLen (r₀ + 1) ≠ u := by
      by_cases hlt : r₀ + 1 ≤ α.colLen 0
      · exact Nat.findGreatest_is_greatest (P := fun m ↦ α.rowLen m = u) (Nat.lt_succ_self r₀) hlt
      · rw [rowLen_eq_zero_iff.mpr (by omega)]
        omega
    omega
  set a : ℕ × ℕ := (r₀, u - 1)
  have ha : α.IsCorner a := by
    rw [isCorner_def]
    refine ⟨mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩
    · rw [mem_iff_lt_rowLen]; dsimp only [a]; omega
    · rw [mem_iff_lt_rowLen]; dsimp only [a]; omega
  have hdom_erase : (α.erase a).Dominates (β.erase b) := by
    rw [dominates_iff]
    intro m
    rw [sum_range_rowLen_erase ha m, sum_range_rowLen_erase hb m]
    have hdom_m := dominates_iff.mp hdom m
    change (if s₀ < m then (∑ i ∈ Finset.range m, β.rowLen i) - 1
      else ∑ i ∈ Finset.range m, β.rowLen i) ≤
      if r₀ < m then (∑ i ∈ Finset.range m, α.rowLen i) - 1
      else ∑ i ∈ Finset.range m, α.rowLen i
    split_ifs with hs hr hr
    · exact Nat.sub_le_sub_right hdom_m 1
    · omega
    · have hqm : q < m := lt_of_le_of_lt hq_le_r₀ hr
      have hms : m ≤ s₀ := Nat.le_of_not_lt hs
      have hstr := hq_strict m hqm hms
      omega
    · exact hdom_m
  have hcost : 2 * ((β.card - 1 : ℤ) - cellContent a) ≤
      3 * ((β.card - 1 : ℤ) - cellContent b) := by
    have hca : cellContent a = (u : ℤ) - 1 - (r₀ : ℤ) := by
      simp only [a, cellContent_mk, Nat.cast_sub hu_pos, Nat.cast_one]
    have hcb : cellContent b = (t : ℤ) - 1 - (s₀ : ℤ) := by
      have hb2 : (b.2 : ℤ) = (t : ℤ) - 1 := by omega
      simp only [cellContent_def, s₀, hb2]
    have hdb_nonneg : 0 ≤ (β.card - 1 : ℤ) - cellContent b := by
      have ht_le_card : t ≤ β.card := by
        have h1 : t = (β.row s₀).card := β.rowLen_eq_card
        have hsub : β.row s₀ ⊆ β.cells := fun x hx ↦ (mem_cells x).mpr (mem_row_iff.mp hx).1
        exact h1 ▸ Finset.card_le_card hsub
      rw [hcb]
      omega
    rcases le_or_gt r₀ s₀ with hrs | hrs
    · rw [hcb] at hdb_nonneg
      rw [hca, hcb]
      omega
    · have ht_ge2 : 2 ≤ t := by
        by_contra hlt
        have ht1 : t = 1 := by omega
        have hb2_0 : b.2 = 0 := by omega
        have hβ_col : β.colLen 0 = s₀ + 1 := by
          have := hb.colLen_eq_fst_add_one
          rwa [hb2_0] at this
        have hα_col : α.colLen 0 ≤ β.colLen 0 :=
          TauCeti.colLen_zero_le_of_dominates_of_card_eq hcard hdom
        have hr₀_lt : r₀ < α.colLen 0 :=
          mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < α.rowLen r₀))
        omega
      have hrect : (r₀ + 1) * t ≤ β.card := by
        have hsub : Finset.range (r₀ + 1) ×ˢ Finset.range t ⊆ α.cells := by
          intro ⟨i, j⟩ hij
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
          rw [Finset.mem_range] at hi hj
          rw [mem_cells, mem_iff_lt_rowLen]
          have hanti : u ≤ α.rowLen i := hr₀_eq ▸ α.rowLen_anti i r₀ (Nat.lt_succ_iff.mp hi)
          omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_range, Finset.card_range] at hle
        exact hle.trans_eq hcard
      rw [hca, hcb]
      have hmul : (t : ℤ) * ((r₀ : ℤ) - (s₀ : ℤ)) ≤ (β.card : ℤ) - (t : ℤ) + (s₀ : ℤ) := by
        have hrect' : ((r₀ : ℤ) + 1) * (t : ℤ) ≤ (β.card : ℤ) := by exact_mod_cast hrect
        have hnonneg : 0 ≤ ((t : ℤ) + 1) * (s₀ : ℤ) := by positivity
        nlinarith
      have h2mul : 2 * ((r₀ : ℤ) - (s₀ : ℤ)) ≤ (t : ℤ) * ((r₀ : ℤ) - (s₀ : ℤ)) := by
        have ht2' : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_ge2
        have hrs' : (0 : ℤ) ≤ (r₀ : ℤ) - (s₀ : ℤ) := by omega
        nlinarith
      linarith
  exact ⟨a, ha, hdom_erase, hcost⟩

/-- **Dominance-preserving corner removal with a $3/2$ content-deficit bound (real form).**
Let `α, β` be Young diagrams of equal cardinality with `α.Dominates β`. For every removable corner
`b` of `β`, there exists a removable corner `a` of `α` such that
`(α.erase a).Dominates (β.erase b)` and
`((β.card : ℝ) - 1 - cellContent a) ≤ (3 / 2 : ℝ) * ((β.card : ℝ) - 1 - cellContent b)`. -/
theorem exists_corner_dominates_and_content_le_real {α β : YoungDiagram} (hcard : α.card = β.card)
    (hdom : α.Dominates β) {b : ℕ × ℕ} (hb : β.IsCorner b) :
    ∃ a : ℕ × ℕ, α.IsCorner a ∧ (α.erase a).Dominates (β.erase b) ∧
      ((β.card : ℝ) - 1 - (cellContent a : ℝ)) ≤
        (3 / 2 : ℝ) * ((β.card : ℝ) - 1 - (cellContent b : ℝ)) := by
  obtain ⟨a, ha, hdom', hle⟩ := exists_corner_dominates_and_content_le hcard hdom hb
  refine ⟨a, ha, hdom', ?_⟩
  have hle' : (2 : ℝ) * (((β.card : ℝ) - 1) - (cellContent a : ℝ)) ≤
      (3 : ℝ) * (((β.card : ℝ) - 1) - (cellContent b : ℝ)) := by
    exact_mod_cast hle
  linarith

end YoungDiagram

namespace Nat.Partition

/-- **Dominance-preserving corner removal for partitions (integer form).**
Let `α, β ⊢ k + 1` satisfy `α.Dominates β`. For every removable corner `b` of `ofPartition β`,
there exists a removable corner `a` of `ofPartition α` such that
`ha.erasePartition.Dominates hb.erasePartition` and
`2 * ((k : ℤ) - YoungDiagram.cellContent a) ≤ 3 * ((k : ℤ) - YoungDiagram.cellContent b)`. -/
theorem exists_corner_dominates_and_content_le {k : ℕ} {α β : (k + 1).Partition}
    (hdom : α.Dominates β) {b : ℕ × ℕ} (hb : (YoungDiagram.ofPartition β).IsCorner b) :
    ∃ (a : ℕ × ℕ) (ha : (YoungDiagram.ofPartition α).IsCorner a),
      ha.erasePartition.Dominates hb.erasePartition ∧
      2 * ((k : ℤ) - YoungDiagram.cellContent a) ≤
        3 * ((k : ℤ) - YoungDiagram.cellContent b) := by
  obtain ⟨a, ha, hdom', hle⟩ := YoungDiagram.exists_corner_dominates_and_content_le
    (by simp) (YoungDiagram.dominates_ofPartition_iff.mpr hdom) hb
  refine ⟨a, ha, ?_, ?_⟩
  · rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.ofPartition_erasePartition,
      YoungDiagram.ofPartition_erasePartition]
    exact hdom'
  · rw [YoungDiagram.card_ofPartition] at hle
    simpa [Nat.cast_add, Nat.cast_one] using hle

/-- **Dominance-preserving corner removal for partitions (real form).**
Let `α, β ⊢ k + 1` satisfy `α.Dominates β`. For every removable corner `b` of `ofPartition β`,
there exists a removable corner `a` of `ofPartition α` such that
`ha.erasePartition.Dominates hb.erasePartition` and
`((k : ℝ) - YoungDiagram.cellContent a) ≤ (3 / 2 : ℝ) * ((k : ℝ) - YoungDiagram.cellContent b)`. -/
theorem exists_corner_dominates_and_content_le_real {k : ℕ} {α β : (k + 1).Partition}
    (hdom : α.Dominates β) {b : ℕ × ℕ} (hb : (YoungDiagram.ofPartition β).IsCorner b) :
    ∃ (a : ℕ × ℕ) (ha : (YoungDiagram.ofPartition α).IsCorner a),
      ha.erasePartition.Dominates hb.erasePartition ∧
      ((k : ℝ) - (YoungDiagram.cellContent a : ℝ)) ≤
        (3 / 2 : ℝ) * ((k : ℝ) - (YoungDiagram.cellContent b : ℝ)) := by
  obtain ⟨a, ha, hdom', hle⟩ := exists_corner_dominates_and_content_le hdom hb
  refine ⟨a, ha, hdom', ?_⟩
  have hle' : (2 : ℝ) * ((k : ℝ) - (YoungDiagram.cellContent a : ℝ)) ≤
      (3 : ℝ) * ((k : ℝ) - (YoungDiagram.cellContent b : ℝ)) := by
    exact_mod_cast hle
  linarith

end Nat.Partition

/-! ### Part 4: Concrete positive, negative, and sharpness witnesses -/

namespace TauCeti

/-- Concrete Kostka-number witnesses at `n = 3`:
- `K_{[3], [2, 1]} = 1 > 0` (dominance holds, two-row evaluation);
- `K_{[2, 1], [1, 1, 1]} > 0` (dominance holds);
- `K_{[1, 1, 1], [2, 1]} = 0` (dominance fails). -/
theorem kostkaNumber_three_witnesses :
    kostkaNumber (Nat.Partition.indiscrete 3) (Nat.Partition.twoRow 3 1 (by decide)) = 1 ∧
      0 < kostkaNumber (Nat.Partition.twoRow 3 1 (by decide)) (Nat.Partition.ones 3) ∧
      kostkaNumber (Nat.Partition.ones 3) (Nat.Partition.twoRow 3 1 (by decide)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := kostkaNumber_twoRow_of_le (n := 3) (j := 0) (r := 1) (by decide) (by decide)
    simpa [Nat.Partition.twoRow_zero] using h
  · refine kostkaNumber_pos_of_dominates ?_
    rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
    intro k
    rcases k with _ | _ | _ | k
    · simp
    · rw [Finset.sum_range_one, Finset.sum_range_one,
        YoungDiagram.rowLen_ofPartition_twoRow_zero]
      exact (YoungDiagram.rowLen_ofPartition_ones_le_one 3 0).trans (by decide)
    · rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
        YoungDiagram.rowLen_ofPartition_twoRow_zero, YoungDiagram.rowLen_ofPartition_twoRow_one]
      have h0 := YoungDiagram.rowLen_ofPartition_ones_le_one 3 0
      have h1 := YoungDiagram.rowLen_ofPartition_ones_le_one 3 1
      omega
    · have hcol1 : (YoungDiagram.ofPartition (Nat.Partition.twoRow 3 1 (by decide))).colLen 0 ≤
          k + 3 :=
        (YoungDiagram.colLen_zero_ofPartition_twoRow_le 3 1 (by decide)).trans (by omega)
      have hcol2 : (YoungDiagram.ofPartition (Nat.Partition.ones 3)).colLen 0 ≤ k + 3 := by
        rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate]
        omega
      rw [← YoungDiagram.card_eq_sum_range_rowLen _ hcol1,
        ← YoungDiagram.card_eq_sum_range_rowLen _ hcol2,
        YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
  · refine kostkaNumber_twoRow_eq_zero_of_not (n := 3) (r := 1) (by decide) ?_
    rintro ⟨j, hj, hEq⟩
    have hcard := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.card) hEq
    rw [Nat.Partition.ones_parts, Multiset.card_replicate, Nat.Partition.twoRow_parts] at hcard
    split_ifs at hcard <;> simp at hcard

end TauCeti

namespace YoungDiagram

/-- **Sharpness witness for the $3/2$ corner-removal bound at `k = 4`.**
For `α = [2, 2]` and `β = [2, 1, 1]`, we have `α.card = β.card = 4`, `α.Dominates β`, the cell
`b = (0, 1)` is a removable corner of `β` with `d(b) = 4 - 1 - 1 = 2`, while the unique removable
corner of `α` is `a = (1, 1)` with `d(a) = 4 - 1 - 0 = 3`, attaining the exact ratio `3 / 2`. -/
theorem cornerRemoval_sharp_four_witness :
    let α : YoungDiagram := ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let β : YoungDiagram := ofRowLensFin ![2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    α.card = 4 ∧ β.card = 4 ∧ α.Dominates β ∧
      β.IsCorner (0, 1) ∧ α.IsCorner (1, 1) ∧
      (∀ a, α.IsCorner a → a = (1, 1)) ∧
      2 * ((β.card - 1 : ℤ) - cellContent (1, 1)) =
        3 * ((β.card - 1 : ℤ) - cellContent (0, 1)) := by
  let fα : Fin 2 → ℕ := ![2, 2]
  let hfα : Antitone fα := Fin.antitone_iff_succ_le.mpr (by decide)
  let fβ : Fin 3 → ℕ := ![2, 1, 1]
  let hfβ : Antitone fβ := Fin.antitone_iff_succ_le.mpr (by decide)
  let α : YoungDiagram := ofRowLensFin fα hfα
  let β : YoungDiagram := ofRowLensFin fβ hfβ
  have hα_card : α.card = 4 := by
    rw [card_ofRowLensFin]; decide
  have hβ_card : β.card = 4 := by
    rw [card_ofRowLensFin]; decide
  have hα_row0 : α.rowLen 0 = 2 := rowLen_ofRowLensFin fα hfα 0
  have hα_row1 : α.rowLen 1 = 2 := rowLen_ofRowLensFin fα hfα 1
  have hα_row2 : ∀ i ≥ 2, α.rowLen i = 0 := fun i hi ↦ rowLen_ofRowLensFin_eq_zero_of_le fα hfα hi
  have hβ_row0 : β.rowLen 0 = 2 := rowLen_ofRowLensFin fβ hfβ 0
  have hβ_row1 : β.rowLen 1 = 1 := rowLen_ofRowLensFin fβ hfβ 1
  have hβ_row2 : β.rowLen 2 = 1 := rowLen_ofRowLensFin fβ hfβ 2
  have hdom : α.Dominates β := by
    rw [dominates_iff]
    intro k
    rcases k with _ | _ | _ | k
    · simp
    · simp [hα_row0, hβ_row0]
    · simp [Finset.sum_range_succ, hα_row0, hα_row1, hβ_row0, hβ_row1]
    · rw [← card_eq_sum_range_rowLen α ((colLen_zero_ofRowLensFin_le fα hfα).trans (by omega)),
        ← card_eq_sum_range_rowLen β ((colLen_zero_ofRowLensFin_le fβ hfβ).trans (by omega)),
        hα_card, hβ_card]
  have hb : β.IsCorner (0, 1) := by
    rw [isCorner_def, mem_iff_lt_rowLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
    simp [hβ_row0, hβ_row1]
  have ha : α.IsCorner (1, 1) := by
    rw [isCorner_def, mem_iff_lt_rowLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
    simp [hα_row1, hα_row2 2 le_rfl]
  have ha_uniq : ∀ a, α.IsCorner a → a = (1, 1) := by
    rintro ⟨i, j⟩ h
    have hi : i < 2 := (h.fst_lt_colLen_zero).trans_le (colLen_zero_ofRowLensFin_le fα hfα)
    have hr := h.rowLen_eq_snd_add_one
    have hbelow := h.below_notMem
    rw [mem_iff_lt_rowLen] at hbelow
    rcases i with _ | _ | i
    · dsimp only at hr hbelow
      rw [hα_row0] at hr; rw [hα_row1] at hbelow; omega
    · dsimp only at hr; rw [hα_row1] at hr; exact Prod.ext rfl (by omega)
    · omega
  refine ⟨hα_card, hβ_card, hdom, hb, ha, ha_uniq, ?_⟩
  rw [hβ_card]
  simp [cellContent_mk]

end YoungDiagram

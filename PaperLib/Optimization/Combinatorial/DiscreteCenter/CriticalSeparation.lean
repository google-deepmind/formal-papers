module

public import PaperLib.Optimization.Combinatorial.DiscreteCenter.Formulations
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical-Facility Fractional Separation for Projected $p$-Center Cuts

Exact separation of projected $p$-center linear programming relaxations via sorted critical
facilities, proved under standard Lean axioms:

- **Critical-facility maximization (`critical_facility_maximizes`)**: for any permutation
  `π : Fin m ≃ κ` sorting costs `c : κ → ℝ` non-decreasingly and any nonnegative fractional vector
  `y : κ → ℝ`, an index `tStar` satisfying `∑_{t < tStar} y (π t) < 1 ≤ ∑_{t ≤ tStar} y (π t)`
  satisfies `0 < y (π tStar)` and maximizes `cutRhs c y` across all `j : κ`.
- **Existence (`exists_critical_facility`)**: whenever `∀ j, 0 ≤ y j` and `1 ≤ ∑ j, y j` on a
  nonempty finite facility set `κ`, sorting `c` produces a critical facility `jStar : κ` with
  `0 < y jStar` maximizing `cutRhs c y`.

## Main declarations

- `Optimization.DiscreteCenter.critical_facility_maximizes`
- `Optimization.DiscreteCenter.exists_critical_facility`

## References

* Christof Brandstetter, Markus Sinnl, *Mixed-integer linear programming approaches for nested
  $p$-center problems with absolute and relative regret objectives*, arXiv:2409.11346 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.DiscreteCenter

/-- Critical-facility separation theorem: for any sorted ordering `π : Fin m ≃ κ`
(`c (π 0) ≤ ⋯ ≤ c (π (m - 1))`) and nonnegative vector `y`, a critical index `tStar` with
`∑_{t < tStar} y (π t) < 1 ≤ ∑_{t ≤ tStar} y (π t)` yields `0 < y (π tStar)` and maximizes
`cutRhs c y` over all `j : κ`. -/
theorem critical_facility_maximizes {κ : Type*} [Fintype κ] {m : ℕ} (π : Fin m ≃ κ)
    (c : κ → ℝ) (hMono : Monotone (c ∘ π)) (y : κ → ℝ) (hy : ∀ j, 0 ≤ y j) (tStar : Fin m)
    (hLt : ∑ t ∈ Finset.univ.filter (· < tStar), y (π t) < 1)
    (hLe : 1 ≤ ∑ t ∈ Finset.univ.filter (· ≤ tStar), y (π t)) :
    0 < y (π tStar) ∧ ∀ j : κ, cutRhs c y j ≤ cutRhs c y (π tStar) := by
  classical
  have hSplitStar :
      ∑ t ∈ Finset.univ.filter (· ≤ tStar), y (π t) =
        y (π tStar) + ∑ t ∈ Finset.univ.filter (· < tStar), y (π t) := by
    have hFilt :
        Finset.univ.filter (· ≤ tStar) =
          insert tStar (Finset.univ.filter (· < tStar)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hFilt, Finset.sum_insert (by simp)]
  have hyPos : 0 < y (π tStar) := by linarith
  refine ⟨hyPos, fun j ↦ ?_⟩
  let jStar := π tStar
  let v := c j
  let vStar := c jStar
  rcases lt_trichotomy v vStar with hlt | heq | hgt
  · have hDiffSet :
        Finset.univ.filter (fun j' ↦ c j' < vStar) =
          Finset.univ.filter (fun j' ↦ c j' < v) ∪
            Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases hv : v ≤ c j'
        · exact Or.inr ⟨hv, h⟩
        · exact Or.inl (lt_of_not_ge hv)
      · rintro (h | ⟨_, h⟩)
        · exact lt_trans h hlt
        · exact h
    have hDisj :
        Disjoint (Finset.univ.filter (fun j' ↦ c j' < v))
          (Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar)) := by
      rw [Finset.disjoint_left]
      intro j' h1 h2
      exact not_lt_of_ge (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hPreLt : ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), y j' ≤
        ∑ t ∈ Finset.univ.filter (· < tStar), y (π t) := by
      have hL :
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), y j' =
            ∑ t : Fin m, if c (π t) < vStar then y (π t) else 0 := by
        rw [Finset.sum_filter]
        exact (Equiv.sum_comp π (fun j' ↦ if c j' < vStar then y j' else 0)).symm
      rw [hL, Finset.sum_filter]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      split_ifs with hc ht
      · exact le_rfl
      · exact absurd (hMono (not_lt.mp ht)) (not_le_of_gt hc)
      · exact hy (π t)
      · exact le_rfl
    have hOneSub : 0 ≤ 1 - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), y j' := by
      linarith
    have hSumSmall :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), (v - c j') * y j' =
          v * ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), y j' -
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), c j' * y j' := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSumStar :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), (vStar - c j') * y j' =
          vStar * ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), y j' -
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), c j' * y j' := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSplit1 :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), y j' =
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), y j' +
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar), y j' := by
      rw [hDiffSet, Finset.sum_union hDisj]
    have hSplit2 :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), c j' * y j' =
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), c j' * y j' +
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar), c j' * y j' := by
      rw [hDiffSet, Finset.sum_union hDisj]
    have hMidNonneg :
        0 ≤ ∑ j' ∈ Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar), (c j' - v) * y j' :=
      Finset.sum_nonneg fun j' hj' ↦
        mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj').2.1) (hy j')
    have hMidEq :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar), (c j' - v) * y j' =
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar), c j' * y j' -
            v * ∑ j' ∈ Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar), y j' := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hMulNonneg :
        0 ≤ (vStar - v) * (1 - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), y j') :=
      mul_nonneg (sub_nonneg.mpr hlt.le) hOneSub
    rw [cutRhs_def, cutRhs_def]
    change v - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), (v - c j') * y j' ≤
      vStar - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), (vStar - c j') * y j'
    have hAlg :
        (vStar - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), (vStar - c j') * y j') -
          (v - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), (v - c j') * y j') =
          (vStar - v) * (1 - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), y j') +
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ v ≤ c j' ∧ c j' < vStar), (c j' - v) * y j' := by
      rw [hSumSmall, hSumStar, hMidEq, hSplit1, hSplit2]
      ring
    linarith
  · rw [cutRhs_def, cutRhs_def]
    change v - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), (v - c j') * y j' ≤
      vStar - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), (vStar - c j') * y j'
    rw [heq]
  · have hDiffSet :
        Finset.univ.filter (fun j' ↦ c j' < v) =
          Finset.univ.filter (fun j' ↦ c j' ≤ vStar) ∪
            Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases hv : c j' ≤ vStar
        · exact Or.inl hv
        · exact Or.inr ⟨lt_of_not_ge hv, h⟩
      · rintro (h | ⟨_, h⟩)
        · exact lt_of_le_of_lt h hgt
        · exact h
    have hDisj :
        Disjoint (Finset.univ.filter (fun j' ↦ c j' ≤ vStar))
          (Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v)) := by
      rw [Finset.disjoint_left]
      intro j' h1 h2
      exact not_le_of_gt (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    have hStarLe :
        ∑ t ∈ Finset.univ.filter (· ≤ tStar), y (π t) ≤
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), y j' := by
      have hR :
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), y j' =
            ∑ t : Fin m, if c (π t) ≤ vStar then y (π t) else 0 := by
        rw [Finset.sum_filter]
        exact (Equiv.sum_comp π (fun j' ↦ if c j' ≤ vStar then y j' else 0)).symm
      rw [hR, Finset.sum_filter]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      split_ifs with ht hc
      · exact le_rfl
      · exact absurd (hMono ht) hc
      · exact hy (π t)
      · exact le_rfl
    have hOneSub : 1 - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), y j' ≤ 0 := by
      linarith
    have hSumBig :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), (v - c j') * y j' =
          v * ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), y j' -
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), c j' * y j' := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSumStar :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), (vStar - c j') * y j' =
          vStar * ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), y j' -
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), c j' * y j' := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSplitEq :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), (vStar - c j') * y j' =
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), (vStar - c j') * y j' := by
      have hSetEq :
          Finset.univ.filter (fun j' ↦ c j' ≤ vStar) =
            Finset.univ.filter (fun j' ↦ c j' < vStar) ∪
              Finset.univ.filter (fun j' ↦ c j' = vStar) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact le_iff_lt_or_eq
      have hDisjEq :
          Disjoint (Finset.univ.filter (fun j' ↦ c j' < vStar))
            (Finset.univ.filter (fun j' ↦ c j' = vStar)) := by
        rw [Finset.disjoint_left]
        intro j' h1 h2
        exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hEqZero :
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' = vStar), (vStar - c j') * y j' = 0 :=
        Finset.sum_eq_zero fun j' hj' ↦ by
          rw [(Finset.mem_filter.mp hj').2, sub_self, zero_mul]
      rw [hSetEq, Finset.sum_union hDisjEq, hEqZero, add_zero]
    have hSplit1 :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), y j' =
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), y j' +
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v), y j' := by
      rw [hDiffSet, Finset.sum_union hDisj]
    have hSplit2 :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), c j' * y j' =
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), c j' * y j' +
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v), c j' * y j' := by
      rw [hDiffSet, Finset.sum_union hDisj]
    have hMidNonneg :
        0 ≤ ∑ j' ∈ Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v), (v - c j') * y j' :=
      Finset.sum_nonneg fun j' hj' ↦
        mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj').2.2.le) (hy j')
    have hMidEq :
        ∑ j' ∈ Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v), (v - c j') * y j' =
          v * ∑ j' ∈ Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v), y j' -
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v), c j' * y j' := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hMulNonpos :
        (v - vStar) * (1 - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), y j') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) hOneSub
    rw [cutRhs_def, cutRhs_def]
    change v - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), (v - c j') * y j' ≤
      vStar - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), (vStar - c j') * y j'
    have hAlg :
        (v - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < v), (v - c j') * y j') -
          (vStar - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' < vStar), (vStar - c j') * y j') =
          (v - vStar) * (1 - ∑ j' ∈ Finset.univ.filter (fun j' ↦ c j' ≤ vStar), y j') -
            ∑ j' ∈ Finset.univ.filter (fun j' ↦ vStar < c j' ∧ c j' < v), (v - c j') * y j' := by
      rw [hSplitEq, hSumBig, hSumStar, hMidEq, hSplit1, hSplit2]
      ring
    linarith

/-- Unconditional existence of a critical facility `jStar : κ` with `0 < y jStar` maximizing
`cutRhs c y` whenever `y ≥ 0` and `1 ≤ ∑ j, y j`. -/
theorem exists_critical_facility {κ : Type*} [Fintype κ] [Nonempty κ] (c : κ → ℝ) (y : κ → ℝ)
    (hy : ∀ j, 0 ≤ y j) (hSum : 1 ≤ ∑ j : κ, y j) :
    ∃ jStar : κ, 0 < y jStar ∧ ∀ j : κ, cutRhs c y j ≤ cutRhs c y jStar := by
  classical
  let eFin := Fintype.equivFin κ
  let π : Fin (Fintype.card κ) ≃ κ := (Tuple.sort (c ∘ eFin.symm)).trans eFin.symm
  have hMono : Monotone (c ∘ π) := by
    change Monotone ((c ∘ eFin.symm) ∘ Tuple.sort (c ∘ eFin.symm))
    exact Tuple.monotone_sort (c ∘ eFin.symm)
  let cand : Finset (Fin (Fintype.card κ)) :=
    Finset.univ.filter (fun t ↦ 1 ≤ ∑ s ∈ Finset.univ.filter (· ≤ t), y (π s))
  have hCardPos : 0 < Fintype.card κ := Fintype.card_pos
  let lastT : Fin (Fintype.card κ) := ⟨Fintype.card κ - 1, Nat.sub_lt hCardPos Nat.one_pos⟩
  have hCandNonempty : cand.Nonempty := by
    refine ⟨lastT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hAll : Finset.univ.filter (· ≤ lastT) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, lastT]
      omega
    rw [hAll, Equiv.sum_comp π y]
    exact hSum
  let tStar := cand.min' hCandNonempty
  have htStarLe : 1 ≤ ∑ s ∈ Finset.univ.filter (· ≤ tStar), y (π s) :=
    (Finset.mem_filter.mp (cand.min'_mem hCandNonempty)).2
  have htStarLt : ∑ s ∈ Finset.univ.filter (· < tStar), y (π s) < 1 := by
    by_cases ht0 : tStar.val = 0
    · have hEmpty : Finset.univ.filter (· < tStar) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.lt_def]; omega
      rw [hEmpty, Finset.sum_empty]
      exact zero_lt_one
    · let prev : Fin (Fintype.card κ) := ⟨tStar.val - 1, by omega⟩
      have hPrevNotMem : prev ∉ cand := fun hMem ↦ by
        have hMin := cand.min'_le prev hMem
        change tStar ≤ prev at hMin
        have := Fin.le_def.mp hMin
        dsimp [prev] at this
        omega
      have hFiltEq : Finset.univ.filter (· < tStar) = Finset.univ.filter (· ≤ prev) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, prev]
        omega
      rw [hFiltEq]
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hPrevNotMem
      exact hPrevNotMem
  exact ⟨π tStar, critical_facility_maximizes π c hMono y hy tStar htStarLt htStarLe⟩

section Benchmark

/-- Fractional separation witness: for cost vector `![0, 20, 15]` and fractional relaxation point
`![1/2, 1/2, 0]`, the critical facility maximizes `cutRhs` with value `10 > 0`. -/
theorem critical_facility_separation_witness :
    let c : Fin 3 → ℝ := ![0, 20, 15]
    let yFrac : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    ∃ jStar : Fin 3,
      0 < yFrac jStar ∧
      cutRhs c yFrac jStar = 10 ∧
      ∀ j : Fin 3, cutRhs c yFrac j ≤ cutRhs c yFrac jStar := by
  let c : Fin 3 → ℝ := ![0, 20, 15]
  let yFrac : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hyFrac : ∀ j, 0 ≤ yFrac j := fun j ↦ by fin_cases j <;> norm_num [yFrac]
  have hSum : 1 ≤ ∑ j : Fin 3, yFrac j := by
    simp [Fin.sum_univ_three, yFrac]
    norm_num
  obtain ⟨jStar, hjPos, hMax⟩ := exists_critical_facility c yFrac hyFrac hSum
  have evalCut0 : cutRhs c yFrac 0 = 0 := by
    rw [cutRhs_def, Finset.sum_filter, Fin.sum_univ_three]
    simp [c, yFrac]
  have evalCut1 : cutRhs c yFrac 1 = 10 := by
    rw [cutRhs_def, Finset.sum_filter, Fin.sum_univ_three]
    simp [c, yFrac]; norm_num
  have evalCut2 : cutRhs c yFrac 2 = 7.5 := by
    rw [cutRhs_def, Finset.sum_filter, Fin.sum_univ_three]
    simp [c, yFrac]; norm_num
  have hj1 : jStar = 1 := by
    fin_cases jStar
    · have hLt : cutRhs c yFrac 1 ≤ cutRhs c yFrac 0 := hMax 1
      linarith [evalCut0, evalCut1]
    · rfl
    · have hLt : cutRhs c yFrac 1 ≤ cutRhs c yFrac 2 := hMax 1
      linarith [evalCut2, evalCut1]
  refine ⟨jStar, hjPos, ?_, hMax⟩
  rw [hj1]
  exact evalCut1

end Benchmark

end Optimization.DiscreteCenter

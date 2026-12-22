module

public import PaperLib.Combinatorics.IntervalEdgeColoring.RegularParity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cycle Graph Interval Edge Colorings and Benchmarks

Complete classification of interval edge colorability and minimum palette span `w(C_n)` for cycle
graphs `SimpleGraph.cycleGraph n`, together with concrete benchmarks on `K₂`, `C₄`, and `K₃`.

## Main declarations

- `SimpleGraph.not_isIntervalColorable_cycleGraph_odd`: no odd cycle `cycleGraph (2 * k + 1)` is
  interval colorable.
- `SimpleGraph.exists_isNormalizedIntervalEdgeColoring_cycleGraph_even`,
  `SimpleGraph.exists_isIntervalEdgeColoring_cycleGraph_even`,
  `SimpleGraph.isIntervalColorable_cycleGraph_even`,
  `SimpleGraph.minIntervalColors_cycleGraph_even`: explicit alternating `2`-colorings and
  `w(C_{2k}) = 2` for `2 ≤ k`.
- `SimpleGraph.isNormalizedIntervalEdgeColoring_completeGraph_fin_two`,
  `SimpleGraph.isIntervalEdgeColoring_completeGraph_fin_two`,
  `SimpleGraph.isIntervalColorable_completeGraph_fin_two`,
  `SimpleGraph.minIntervalColors_completeGraph_fin_two`: explicit `1`-coloring and `w(K₂) = 1`.
- `SimpleGraph.isIntervalColorable_cycleGraph_iff`:
  `(cycleGraph n).IsIntervalColorable ↔ 2 ≤ n ∧ Even n`.
- `SimpleGraph.isIntervalColorable_cycleGraph_four`,
  `SimpleGraph.minIntervalColors_cycleGraph_four`,
  `SimpleGraph.not_isIntervalColorable_completeGraph_fin_three`.

## References

* Petros A. Petrosyan, *On interval edge-colorings of outerplanar graphs*, arXiv:1303.1039
  (2013) (source licensed under CC BY 3.0).
-/

public section

namespace SimpleGraph

/-! ### Cycle Graphs and Concrete Benchmarks -/

section CyclesAndBenchmarks

/-- No odd cycle graph `cycleGraph (2 * k + 1)` is interval colorable. -/
theorem not_isIntervalColorable_cycleGraph_odd (k : ℕ) :
    ¬ (cycleGraph (2 * k + 1)).IsIntervalColorable := by
  rcases k with _ | m
  · rw [show 2 * 0 + 1 = 1 by rfl, cycleGraph_one_eq_bot]; exact not_isIntervalColorable_bot
  · intro hcol
    have hreg : (cycleGraph (2 * (m + 1) + 1)).IsRegularOfDegree 2 :=
      fun v ↦ cycleGraph_degree_three_le (n := 2 * m) (v := v)
    have heven := hcol.even_card_of_isRegularOfDegree_two hreg
    rw [Fintype.card_fin] at heven; simp at heven

private def cycleEvenSym2Color (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) then 2
    else min u.val v.val % 2 + 1, fun u v ↦ by simp [or_comm, min_comm]⟩

private lemma cycleFourPlus_adj_iff (m : ℕ) (u w : Fin (2 * m + 4)) :
    (cycleGraph (2 * m + 4)).Adj u w ↔ w = u - 1 ∨ w = u + 1 := by
  rw [← mem_neighborSet, cycleGraph_neighborSet (n := 2 * m + 2), Set.mem_insert_iff,
    Set.mem_singleton_iff]

private lemma fin_one_val_four_plus (m : ℕ) : (1 : Fin (2 * m + 4)).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma cycleEvenSym2Color_step (m : ℕ) (u : Fin (2 * m + 4)) :
    cycleEvenSym2Color (2 * m + 4) s(u, u + 1) = u.val % 2 + 1 := by
  have h1val := fin_one_val_four_plus m
  change (if (u.val = 0 ∧ (u + 1).val = 2 * m + 3) ∨ ((u + 1).val = 0 ∧ u.val = 2 * m + 3) then 2
    else min u.val (u + 1).val % 2 + 1) = u.val % 2 + 1
  by_cases hlast : u.val = 2 * m + 3
  · have hadd0 : (u + 1).val = 0 := by
      rw [Fin.val_add, hlast, h1val, show 2 * m + 3 + 1 = 2 * m + 4 by omega, Nat.mod_self]
    split_ifs with hcond
    · rw [hlast]; omega
    · exact absurd (Or.inr ⟨hadd0, hlast⟩) hcond
  · have hlt : u.val + 1 < 2 * m + 4 := by have hu := u.isLt; omega
    have hadd : (u + 1).val = u.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
    split_ifs with hcond
    · rw [hadd] at hcond; omega
    · rw [hadd, Nat.min_eq_left (Nat.le_succ u.val)]

private lemma cycleEvenSym2Color_prev (m : ℕ) (u : Fin (2 * m + 4)) :
    cycleEvenSym2Color (2 * m + 4) s(u, u - 1) = (u - 1).val % 2 + 1 := by
  have heq : s(u, u - 1) = s(u - 1, (u - 1) + 1) := by rw [sub_add_cancel, Sym2.eq_swap]
  rw [heq, cycleEvenSym2Color_step]

private lemma mod_two_prev_ne (m : ℕ) (u : Fin (2 * m + 4)) :
    (u - 1).val % 2 ≠ u.val % 2 := by
  have h1val := fin_one_val_four_plus m
  rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
  · have hu : u = 0 := Fin.ext (by simpa using hu0)
    subst hu; rw [zero_sub]
    have hsub : (-1 : Fin (2 * m + 4)).val = 2 * m + 3 := by
      change (2 * m + 4 - (1 : Fin (2 * m + 4)).val) % (2 * m + 4) = 2 * m + 3
      rw [h1val, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsub, Fin.val_zero]; omega
  · have hle : (1 : Fin (2 * m + 4)) ≤ u := by rw [Fin.le_def, h1val]; omega
    rw [Fin.sub_val_of_le hle, h1val]; omega

private lemma exists_isNormalizedIntervalEdgeColoring_cycleGraph_four_plus (m : ℕ) :
    ∃ c : (cycleGraph (2 * m + 4)).EdgeLabeling ℕ,
      (cycleGraph (2 * m + 4)).IsNormalizedIntervalEdgeColoring 2 c := by
  refine ⟨EdgeLabeling.ofSym2 (cycleGraph (2 * m + 4)) (cycleEvenSym2Color (2 * m + 4)),
    IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_⟩
  · intro v w₁ w₂ h₁ h₂ heq
    rcases (cycleFourPlus_adj_iff m v w₁).mp h₁ with rfl | rfl <;>
      rcases (cycleFourPlus_adj_iff m v w₂).mp h₂ with rfl | rfl
    · rfl
    · rw [cycleEvenSym2Color_prev, cycleEvenSym2Color_step] at heq
      exact absurd (by omega) (mod_two_prev_ne m v)
    · rw [cycleEvenSym2Color_step, cycleEvenSym2Color_prev] at heq
      exact absurd (by omega) (mod_two_prev_ne m v).symm
    · rfl
  · intro u v huv
    rcases (cycleFourPlus_adj_iff m u v).mp huv with rfl | rfl
    · rw [cycleEvenSym2Color_prev, Set.mem_Icc]; omega
    · rw [cycleEvenSym2Color_step, Set.mem_Icc]; omega
  · intro c hc; rw [Set.mem_Icc] at hc
    have h_add : (cycleGraph (2 * m + 4)).Adj 0 (0 + 1) :=
      (cycleFourPlus_adj_iff m 0 (0 + 1)).mpr (Or.inr rfl)
    have h_sub : (cycleGraph (2 * m + 4)).Adj 0 (0 - 1) :=
      (cycleFourPlus_adj_iff m 0 (0 - 1)).mpr (Or.inl rfl)
    rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
    · refine ⟨0, 0 + 1, h_add, ?_⟩; rw [cycleEvenSym2Color_step]; simp
    · refine ⟨0, 0 - 1, h_sub, ?_⟩
      have hne := mod_two_prev_ne m 0
      rw [cycleEvenSym2Color_prev]; rw [Fin.val_zero] at hne; omega
  · intro v
    have hset : {c : ℕ | ∃ u : Fin (2 * m + 4),
        (cycleGraph (2 * m + 4)).Adj v u ∧
          cycleEvenSym2Color (2 * m + 4) s(v, u) = c} = Set.Icc 1 2 := by
      have hpair : ({(v - 1).val % 2 + 1, v.val % 2 + 1} : Set ℕ) = Set.Icc 1 2 := by
        have hne := mod_two_prev_ne m v
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]; omega
      rw [← hpair]; ext c
      simp only [cycleFourPlus_adj_iff m v, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h, hc⟩ ↦ h.elim
          (fun hu ↦ Or.inl (hc.symm.trans (hu ▸ cycleEvenSym2Color_prev m v)))
          (fun hu ↦ Or.inr (hc.symm.trans (hu ▸ cycleEvenSym2Color_step m v))),
        fun h ↦ h.elim
          (fun hc ↦ ⟨v - 1, Or.inl rfl, (cycleEvenSym2Color_prev m v).trans hc.symm⟩)
          (fun hc ↦ ⟨v + 1, Or.inr rfl, (cycleEvenSym2Color_step m v).trans hc.symm⟩)⟩
    rw [hset]; exact Set.ordConnected_Icc

/-- Explicit alternating normalized interval `2`-coloring of any even cycle `cycleGraph (2 * k)`
(`2 ≤ k`). -/
theorem exists_isNormalizedIntervalEdgeColoring_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : (cycleGraph (2 * k)).EdgeLabeling ℕ,
      (cycleGraph (2 * k)).IsNormalizedIntervalEdgeColoring 2 c := by
  have hk_eq : 2 * k = 2 * (k - 2) + 4 := by omega
  rw [hk_eq]; exact exists_isNormalizedIntervalEdgeColoring_cycleGraph_four_plus (k - 2)

/-- Explicit alternating interval `2`-coloring of any even cycle `cycleGraph (2 * k)` (`2 ≤ k`). -/
theorem exists_isIntervalEdgeColoring_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : (cycleGraph (2 * k)).EdgeLabeling ℕ,
      (cycleGraph (2 * k)).IsIntervalEdgeColoring 2 c :=
  let ⟨c, hc⟩ := exists_isNormalizedIntervalEdgeColoring_cycleGraph_even hk
  ⟨c, hc.isIntervalEdgeColoring⟩

/-- Every even cycle graph `cycleGraph (2 * k)` with `2 ≤ k` is interval colorable. -/
theorem isIntervalColorable_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).IsIntervalColorable := by
  obtain ⟨_, hc⟩ := exists_isIntervalEdgeColoring_cycleGraph_even hk
  exact hc.isIntervalColorable (by decide)

/-- Every even cycle graph `cycleGraph (2 * k)` with `2 ≤ k` satisfies `w(C_{2k}) = 2`. -/
theorem minIntervalColors_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).minIntervalColors = 2 := by
  have hk_eq : 2 * k = 2 * (k - 2) + 4 := by omega
  rw [hk_eq]
  obtain ⟨_, hc⟩ := exists_isNormalizedIntervalEdgeColoring_cycleGraph_four_plus (k - 2)
  have hreg : (cycleGraph (2 * (k - 2) + 4)).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 2 * (k - 2) + 1) (v := v)
  have hge : 2 ≤ (cycleGraph (2 * (k - 2) + 4)).minIntervalColors :=
    hreg.maxDegree_eq.symm.trans_le
      (hc.isIntervalEdgeColoring.isIntervalColorable (by decide)).maxDegree_le_minIntervalColors
  exact le_antisymm
    (IsIntervalColorable.minIntervalColors_le (by decide) hc.isIntervalEdgeColoring) hge

/-- Explicit normalized interval `1`-coloring of `completeGraph (Fin 2)` ($K_2$). -/
theorem isNormalizedIntervalEdgeColoring_completeGraph_fin_two :
    (completeGraph (Fin 2)).IsNormalizedIntervalEdgeColoring 1
      (EdgeLabeling.ofSym2 (completeGraph (Fin 2)) fun _ ↦ 1) := by
  refine IsNormalizedIntervalEdgeColoring.ofSym2 ?_ (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩) ?_ ?_
  · intro v w₁ w₂ h₁ h₂ _
    have hne₁ : v ≠ w₁ := h₁; have hne₂ : v ≠ w₂ := h₂; omega
  · intro k hk; rw [Set.Icc_self, Set.mem_singleton_iff] at hk; subst hk
    exact ⟨0, 1, by decide, rfl⟩
  · intro v
    have hset : {k : ℕ | ∃ u : Fin 2, (completeGraph (Fin 2)).Adj v u ∧ 1 = k} = {1} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, _, hk⟩ ↦ hk.symm, fun hk ↦ ?_⟩
      subst hk; exact ⟨v + 1, by fin_cases v <;> decide, rfl⟩
    rw [hset]; exact Set.ordConnected_singleton

/-- Explicit interval `1`-coloring of `completeGraph (Fin 2)` ($K_2$). -/
theorem isIntervalEdgeColoring_completeGraph_fin_two :
    (completeGraph (Fin 2)).IsIntervalEdgeColoring 1
      (EdgeLabeling.ofSym2 (completeGraph (Fin 2)) fun _ ↦ 1) :=
  isNormalizedIntervalEdgeColoring_completeGraph_fin_two.isIntervalEdgeColoring

/-- The complete graph `completeGraph (Fin 2)` ($K_2$) is interval colorable. -/
theorem isIntervalColorable_completeGraph_fin_two :
    (completeGraph (Fin 2)).IsIntervalColorable :=
  isIntervalEdgeColoring_completeGraph_fin_two.isIntervalColorable (by decide)

/-- The complete graph `completeGraph (Fin 2)` ($K_2$) has `w(K_2) = 1`. -/
theorem minIntervalColors_completeGraph_fin_two :
    (completeGraph (Fin 2)).minIntervalColors = 1 :=
  le_antisymm
    (IsIntervalColorable.minIntervalColors_le (by decide)
      isIntervalEdgeColoring_completeGraph_fin_two)
    isIntervalColorable_completeGraph_fin_two.one_le_minIntervalColors

/-- Complete characterization: `cycleGraph n` is interval colorable iff `2 ≤ n ∧ Even n`. -/
theorem isIntervalColorable_cycleGraph_iff {n : ℕ} :
    (cycleGraph n).IsIntervalColorable ↔ 2 ≤ n ∧ Even n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | _ | m
    · simp only [Nat.add_zero, cycleGraph_zero_eq_bot, not_isIntervalColorable_bot, false_iff,
        not_and]; omega
    · change (cycleGraph 2).IsIntervalColorable ↔ 2 ≤ 2 ∧ Even 2
      rw [cycleGraph_two_eq_top, ← completeGraph_eq_top]
      exact ⟨fun _ ↦ ⟨le_rfl, even_two⟩, fun _ ↦ isIntervalColorable_completeGraph_fin_two⟩
    · have hk : 2 ≤ m + 2 := by omega
      have h2 : 2 * (m + 2) = (m + 2) + (m + 2) := two_mul (m + 2)
      rw [← h2]
      exact ⟨fun _ ↦ ⟨by omega, ⟨m + 2, h2⟩⟩, fun _ ↦ isIntervalColorable_cycleGraph_even hk⟩
  · refine ⟨fun h ↦ False.elim (not_isIntervalColorable_cycleGraph_odd k h), ?_⟩
    rintro ⟨-, heven⟩; simp at heven

/-- Concrete positive benchmark: the `4`-cycle `cycleGraph 4` ($C_4$) is interval colorable. -/
theorem isIntervalColorable_cycleGraph_four : (cycleGraph 4).IsIntervalColorable :=
  isIntervalColorable_cycleGraph_even (k := 2) le_rfl

/-- Concrete positive benchmark: the `4`-cycle `cycleGraph 4` ($C_4$) has `w(C_4) = 2`. -/
theorem minIntervalColors_cycleGraph_four : (cycleGraph 4).minIntervalColors = 2 :=
  minIntervalColors_cycleGraph_even (k := 2) le_rfl

/-- Concrete negative benchmark: `completeGraph (Fin 3)` ($K_3$) is not interval colorable. -/
theorem not_isIntervalColorable_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).IsIntervalColorable := by
  rw [completeGraph_eq_top, ← cycleGraph_three_eq_top]
  exact not_isIntervalColorable_cycleGraph_odd 1

end CyclesAndBenchmarks

end SimpleGraph

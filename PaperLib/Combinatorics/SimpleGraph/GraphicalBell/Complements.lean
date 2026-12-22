module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Fib.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graphical Bell Invariants of Path and Cycle Complements

This module computes the graphical Bell number $\mathcal{B}$, graphical $2$-Bell number
$\mathcal{T}$, and average color count $\mathcal{A}$ for the complements $\overline{P_n}$ and
$\overline{C_n}$ of path and cycle graphs in terms of Fibonacci and Lucas numbers.

## Main declarations

* `SimpleGraph.graphicalBell_compl_pathGraph`,
  `SimpleGraph.five_mul_graphicalTwoBell_compl_pathGraph`,
  `SimpleGraph.avgColorCount_compl_pathGraph`:
  $\mathcal{B}(\overline{P_n}) = F_{n + 1}$,
  $5\,\mathcal{T}(\overline{P_n}) = (n + 1) F_{n + 2} + (2n - 1) F_{n + 1}$, and
  $\mathcal{A}(\overline{P_n}) = \frac{(n + 1) F_{n + 2} + (2n - 1) F_{n + 1}}{5 F_{n + 1}}$.
* `SimpleGraph.graphicalBell_compl_cycleGraph`,
  `SimpleGraph.graphicalBell_compl_cycleGraph_eq_lucasV`,
  `SimpleGraph.graphicalTwoBell_compl_cycleGraph`,
  `SimpleGraph.avgColorCount_compl_cycleGraph`,
  `SimpleGraph.avgColorCount_compl_cycleGraph_eq_lucasV`:
  $\mathcal{B}(\overline{C_n}) = F_{n + 1} + F_{n - 1} = L_n$,
  $\mathcal{T}(\overline{C_n}) = n\,F_{n + 1}$, and
  $\mathcal{A}(\overline{C_n}) = \frac{n\,F_{n + 1}}{L_n}$ for $n \ge 4$.

## Source correspondence

* `prop:sg_gb_compl_path_cycle`: `SimpleGraph.graphicalBell_compl_pathGraph`,
  `SimpleGraph.five_mul_graphicalTwoBell_compl_pathGraph`,
  `SimpleGraph.avgColorCount_compl_pathGraph`, `SimpleGraph.graphicalBell_compl_cycleGraph`,
  `SimpleGraph.graphicalBell_compl_cycleGraph_eq_lucasV`,
  `SimpleGraph.graphicalTwoBell_compl_cycleGraph`, `SimpleGraph.avgColorCount_compl_cycleGraph`,
  `SimpleGraph.avgColorCount_compl_cycleGraph_eq_lucasV`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat Finset

namespace SimpleGraph

section Complements

private lemma fin_val_one_of_three_le {m : ℕ} : (1 : Fin (m + 3)).val = 1 := by simp

private lemma zero_ne_one_fin_three_add {m : ℕ} : (0 : Fin (m + 3)) ≠ 1 := by
  intro h
  have hv : (0 : Fin (m + 3)).val = (1 : Fin (m + 3)).val := congrArg Fin.val h
  have hz : (0 : Fin (m + 3)).val = 0 := rfl
  rw [hz, fin_val_one_of_three_le] at hv
  exact Nat.zero_ne_one hv

private def complPathSupMap (n : ℕ) (x : Fin (n + 3)) : Fin (n + 2) ⊕ Unit :=
  if x.val = 0 then Sum.inr () else Sum.inl ⟨x.val - 1, by omega⟩

private def complPathSupInv (n : ℕ) : Fin (n + 2) ⊕ Unit → Fin (n + 3)
  | Sum.inl k => ⟨k.val + 1, by omega⟩
  | Sum.inr () => 0

private def complPathSupEquiv (n : ℕ) : Fin (n + 3) ≃ Fin (n + 2) ⊕ Unit where
  toFun := complPathSupMap n
  invFun := complPathSupInv n
  left_inv x := by
    by_cases hx : x.val = 0
    · simp only [complPathSupMap, hx, ↓reduceIte, complPathSupInv]
      exact Fin.ext hx.symm
    · simp only [complPathSupMap, hx, ↓reduceIte, complPathSupInv]
      exact Fin.ext (by
        change (x.val - 1) + 1 = x.val
        omega)
  right_inv := by
    rintro (k | ⟨⟩)
    · simp only [complPathSupInv, complPathSupMap, Fin.val_mk, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, Fin.eta]
    · simp only [complPathSupInv, complPathSupMap, Fin.val_zero, ↓reduceIte]

@[simp]
private lemma complPathSupEquiv_apply (n : ℕ) (x : Fin (n + 3)) :
    complPathSupEquiv n x = complPathSupMap n x := rfl

private def isoComplPathSupEdge (n : ℕ) :
    ((pathGraph (n + 3))ᶜ ⊔ edge 0 1) ≃g (pathGraph (n + 2))ᶜ.join (⊤ : SimpleGraph Unit) where
  toEquiv := complPathSupEquiv n
  map_rel_iff' {x y} := by
    change ((pathGraph (n + 2))ᶜ.join (⊤ : SimpleGraph Unit)).Adj
        (complPathSupMap n x) (complPathSupMap n y) ↔
      ((pathGraph (n + 3))ᶜ ⊔ edge 0 1).Adj x y
    have hxlt := x.isLt
    have hylt := y.isLt
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
    · have hxy : x = y := Fin.ext (hx.trans hy.symm)
      subst hxy
      simp [complPathSupMap, hx]
    · have hx0 : x = 0 := Fin.ext hx
      subst hx0
      simp only [complPathSupMap, Fin.val_zero, ↓reduceIte, hy,
        join_adj_inr_inl, true_iff, sup_adj, compl_adj, pathGraph_adj, edge_adj, ne_eq]
      by_cases hy1 : y.val = 1
      · right
        have hy' : y = 1 := Fin.ext (hy1.trans fin_val_one_of_three_le.symm)
        exact ⟨Or.inl ⟨trivial, hy'⟩, fun h ↦ hy (by rw [← h]; rfl)⟩
      · left
        refine ⟨fun h ↦ hy (by rw [← h]; rfl), fun h ↦ ?_⟩
        omega
    · have hy0 : y = 0 := Fin.ext hy
      subst hy0
      simp only [complPathSupMap, hx, ↓reduceIte, Fin.val_zero,
        join_adj_inl_inr, true_iff, sup_adj, compl_adj, pathGraph_adj, edge_adj, ne_eq]
      by_cases hx1 : x.val = 1
      · right
        have hx' : x = 1 := Fin.ext (hx1.trans fin_val_one_of_three_le.symm)
        exact ⟨Or.inr ⟨hx', trivial⟩, fun h ↦ hx (by rw [h]; rfl)⟩
      · left
        refine ⟨fun h ↦ hx (by rw [h]; rfl), fun h ↦ ?_⟩
        omega
    · simp only [complPathSupMap, hx, ↓reduceIte, hy,
        join_adj_inl, sup_adj, compl_adj, pathGraph_adj, edge_adj, ne_eq, Fin.ext_iff]
      have h0val : (0 : Fin (n + 3)).val = 0 := rfl
      have h1val : (1 : Fin (n + 3)).val = 1 := fin_val_one_of_three_le
      rw [h0val, h1val]
      omega

private def complPathMergeMap (n : ℕ) (x : {z : Fin (n + 3) // z ≠ 1}) :
    Fin (n + 1) ⊕ Unit :=
  if x.val.val = 0 then Sum.inr ()
  else Sum.inl ⟨x.val.val - 2, by
    have hxlt : x.val.val < n + 3 := x.val.isLt
    have hx1 : x.val.val ≠ 1 := fun h ↦ x.property (Fin.ext (h.trans fin_val_one_of_three_le.symm))
    omega⟩

private def complPathMergeInv (n : ℕ) :
    Fin (n + 1) ⊕ Unit → {z : Fin (n + 3) // z ≠ 1}
  | Sum.inl k => ⟨⟨k.val + 2, by omega⟩, fun h ↦ by
      have hv := congrArg Fin.val h
      change k.val + 2 = (1 : Fin (n + 3)).val at hv
      rw [fin_val_one_of_three_le] at hv
      omega⟩
  | Sum.inr () => ⟨0, zero_ne_one_fin_three_add⟩

private def complPathMergeEquiv (n : ℕ) :
    {z : Fin (n + 3) // z ≠ 1} ≃ Fin (n + 1) ⊕ Unit where
  toFun := complPathMergeMap n
  invFun := complPathMergeInv n
  left_inv x := by
    rcases x with ⟨⟨k, hk⟩, hne⟩
    have hk1 : k ≠ 1 := fun h ↦ hne (Fin.ext (by
      change k = (1 : Fin (n + 3)).val
      rw [h, fin_val_one_of_three_le]))
    by_cases hk0 : k = 0
    · subst hk0
      simp only [complPathMergeMap, ↓reduceIte, complPathMergeInv]
      exact Subtype.ext (Fin.ext rfl)
    · simp only [complPathMergeMap, hk0, ↓reduceIte, complPathMergeInv]
      exact Subtype.ext (Fin.ext (by
        change (k - 2) + 2 = k
        omega))
  right_inv := by
    rintro (k | ⟨⟩)
    · simp only [complPathMergeInv, complPathMergeMap, Fin.val_mk, Nat.add_eq_zero_iff,
        OfNat.ofNat_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Fin.eta]
    · simp only [complPathMergeInv, complPathMergeMap, Fin.val_zero, ↓reduceIte]

@[simp]
private lemma complPathMergeEquiv_apply (n : ℕ) (x : {z : Fin (n + 3) // z ≠ 1}) :
    complPathMergeEquiv n x = complPathMergeMap n x := rfl

private def isoComplPathMerge (n : ℕ) :
    (pathGraph (n + 3))ᶜ.mergeVertices 0 1 ≃g
      (pathGraph (n + 1))ᶜ.join (⊤ : SimpleGraph Unit) where
  toEquiv := complPathMergeEquiv n
  map_rel_iff' {x y} := by
    change ((pathGraph (n + 1))ᶜ.join (⊤ : SimpleGraph Unit)).Adj
        (complPathMergeMap n x) (complPathMergeMap n y) ↔
      ((pathGraph (n + 3))ᶜ.mergeVertices 0 1).Adj x y
    rcases x with ⟨⟨k₁, hk₁⟩, hne₁⟩
    rcases y with ⟨⟨k₂, hk₂⟩, hne₂⟩
    have hk₁1 : k₁ ≠ 1 := fun h ↦ hne₁ (Fin.ext (by
      change k₁ = (1 : Fin (n + 3)).val
      rw [h, fin_val_one_of_three_le]))
    have hk₂1 : k₂ ≠ 1 := fun h ↦ hne₂ (Fin.ext (by
      change k₂ = (1 : Fin (n + 3)).val
      rw [h, fin_val_one_of_three_le]))
    by_cases h10 : k₁ = 0 <;> by_cases h20 : k₂ = 0
    · subst h10 h20
      simp only [complPathMergeMap, ↓reduceIte]
      have heq : (⟨⟨0, hk₁⟩, hne₁⟩ : {z : Fin (n + 3) // z ≠ 1}) = ⟨⟨0, hk₂⟩, hne₂⟩ :=
        Subtype.ext (Fin.ext rfl)
      rw [heq]
      exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
    · subst h10
      simp only [complPathMergeMap, ↓reduceIte, h20, join_adj_inr_inl, true_iff]
      have hx0 : (⟨⟨0, hk₁⟩, hne₁⟩ : {z : Fin (n + 3) // z ≠ 1}) =
          ⟨0, zero_ne_one_fin_three_add⟩ := Subtype.ext (Fin.ext rfl)
      rw [hx0, mergeVertices_adj_left zero_ne_one_fin_three_add (fun h ↦ by
        have hv := congrArg Fin.val h
        change k₂ = (0 : Fin (n + 3)).val at hv
        have hz : (0 : Fin (n + 3)).val = 0 := rfl
        omega)]
      left
      simp only [compl_adj, pathGraph_adj, ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    · subst h20
      simp only [complPathMergeMap, h10, ↓reduceIte, join_adj_inl_inr, true_iff]
      have hy0 : (⟨⟨0, hk₂⟩, hne₂⟩ : {z : Fin (n + 3) // z ≠ 1}) =
          ⟨0, zero_ne_one_fin_three_add⟩ := Subtype.ext (Fin.ext rfl)
      rw [hy0, mergeVertices_adj_right zero_ne_one_fin_three_add (fun h ↦ by
        have hv := congrArg Fin.val h
        change k₁ = (0 : Fin (n + 3)).val at hv
        have hz : (0 : Fin (n + 3)).val = 0 := rfl
        omega)]
      left
      simp only [compl_adj, pathGraph_adj, ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    · simp only [complPathMergeMap, h10, ↓reduceIte, h20, join_adj_inl]
      rw [mergeVertices_adj_of_ne
          (fun h ↦ by
            have hv := congrArg Fin.val h
            change k₁ = (0 : Fin (n + 3)).val at hv
            have hz : (0 : Fin (n + 3)).val = 0 := rfl
            omega)
          (fun h ↦ by
            have hv := congrArg Fin.val h
            change k₂ = (0 : Fin (n + 3)).val at hv
            have hz : (0 : Fin (n + 3)).val = 0 := rfl
            omega),
        compl_adj, compl_adj, pathGraph_adj, pathGraph_adj]
      simp only [ne_eq, Fin.ext_iff]
      omega

/-- Graphical Bell number of the path complement $\overline{P_n}$:
$\mathcal{B}(\overline{P_n}) = F_{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem graphicalBell_compl_pathGraph (n : ℕ) :
    (pathGraph n)ᶜ.graphicalBell = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have : IsEmpty (Fin 0) := inferInstance
    simp
  | one =>
    have : Unique (Fin 1) := inferInstance
    simp
  | more k ih0 ih1 =>
    rcases k with _ | m
    · have hbot : (pathGraph 2)ᶜ = (⊥ : SimpleGraph (Fin 2)) := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [pathGraph_adj]
      rw [zero_add, hbot, graphicalBell_bot, Nat.card_fin, Nat.bell_eq_sum_stirlingSecond]
      decide
    · have hnadj : ¬ (pathGraph (m + 3))ᶜ.Adj 0 1 := by
        rw [compl_adj, not_and, not_not, pathGraph_adj]
        intro _
        left
        have hz : (0 : Fin (m + 3)).val = 0 := rfl
        rw [hz, fin_val_one_of_three_le]
      have hrec := graphicalBell_eq_sup_edge_add_mergeVertices (pathGraph (m + 3))ᶜ
        zero_ne_one_fin_three_add hnadj
      rw [(isoComplPathSupEdge m).graphicalBell_eq, (isoComplPathMerge m).graphicalBell_eq,
        graphicalBell_join, graphicalBell_join, graphicalBell_unique (⊤ : SimpleGraph Unit),
        mul_one, mul_one] at hrec
      rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at ih1
      rw [show m + 1 + 2 = m + 3 by omega, hrec,
        show m + 3 + 1 = m + 4 by omega, ih0, ih1, add_comm, ← Nat.fib_add_two]

private lemma five_mul_compl_pathGraph_succ (m : ℕ) :
    5 * (pathGraph (m + 1))ᶜ.graphicalTwoBell =
      (m + 2) * Nat.fib (m + 3) + (2 * m + 1) * Nat.fib (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have : Unique (Fin 1) := inferInstance
    have hT : (pathGraph 1)ᶜ.graphicalTwoBell = 1 := graphicalTwoBell_unique _
    rw [hT]
    decide
  | one =>
    have hbot : (pathGraph 2)ᶜ = (⊥ : SimpleGraph (Fin 2)) := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [pathGraph_adj]
    rw [hbot, graphicalTwoBell_bot, Nat.card_fin, Nat.bell_eq_sum_stirlingSecond,
      Nat.bell_eq_sum_stirlingSecond]
    decide
  | more k ih0 ih1 =>
    have hnadj : ¬ (pathGraph (k + 3))ᶜ.Adj 0 1 := by
      rw [compl_adj, not_and, not_not, pathGraph_adj]
      intro _
      left
      have hz : (0 : Fin (k + 3)).val = 0 := rfl
      rw [hz, fin_val_one_of_three_le]
    have hrec := graphicalTwoBell_eq_sup_edge_add_mergeVertices (pathGraph (k + 3))ᶜ
      zero_ne_one_fin_three_add hnadj
    rw [(isoComplPathSupEdge k).graphicalTwoBell_eq, (isoComplPathMerge k).graphicalTwoBell_eq,
      graphicalTwoBell_join, graphicalTwoBell_join,
      graphicalBell_unique (⊤ : SimpleGraph Unit),
      graphicalTwoBell_unique (⊤ : SimpleGraph Unit),
      mul_one, mul_one, graphicalBell_compl_pathGraph, graphicalBell_compl_pathGraph,
      show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hrec
    have h5 : 5 * (pathGraph (k + 3))ᶜ.graphicalTwoBell =
        5 * (pathGraph (k + 2))ᶜ.graphicalTwoBell + 5 * Nat.fib (k + 3) +
          5 * (pathGraph (k + 1))ᶜ.graphicalTwoBell + 5 * Nat.fib (k + 2) := by omega
    rw [show k + 2 + 1 = k + 3 by omega, h5, ih0, ih1]
    have hf1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
      simpa [add_assoc] using (Nat.fib_add_two (n := k + 2))
    have hf2 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := by
      simpa [add_assoc] using (Nat.fib_add_two (n := k + 3))
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      show k + 2 + 2 = k + 4 by omega, hf2, hf1]
    ring

/-- Graphical $2$-Bell identity for $\overline{P_n}$ ($1 \le n$):
$5\,\mathcal{T}(\overline{P_n}) = (n + 1) F_{n + 2} + (2 n - 1) F_{n + 1}$. -/
theorem five_mul_graphicalTwoBell_compl_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    5 * (pathGraph n)ᶜ.graphicalTwoBell =
      (n + 1) * Nat.fib (n + 2) + (2 * n - 1) * Nat.fib (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 + 2 = m + 3 by omega,
    show m + 1 + 1 = m + 2 by omega] using five_mul_compl_pathGraph_succ m

/-- Average color count of the path complement $\overline{P_n}$ ($1 \le n$):
$\mathcal{A}(\overline{P_n}) = \frac{(n + 1) F_{n + 2} + (2 n - 1) F_{n + 1}}{5 F_{n + 1}}$. -/
theorem avgColorCount_compl_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n)ᶜ.avgColorCount =
      (((n + 1) * Nat.fib (n + 2) + (2 * n - 1) * Nat.fib (n + 1) : ℕ) : ℚ) /
        (5 * (Nat.fib (n + 1) : ℚ)) := by
  rw [avgColorCount_def, graphicalBell_compl_pathGraph]
  have h5 := five_mul_graphicalTwoBell_compl_pathGraph hn
  have hfib : (Nat.fib (n + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.2 (by omega : 0 < n + 1)).ne'
  have h5Q : 5 * ((pathGraph n)ᶜ.graphicalTwoBell : ℚ) =
      (((n + 1) * Nat.fib (n + 2) + (2 * n - 1) * Nat.fib (n + 1) : ℕ) : ℚ) := by
    exact_mod_cast h5
  field_simp
  linarith

private lemma compl_cycleGraph_sup_edge_eq_compl_pathGraph (m : ℕ) :
    (cycleGraph (m + 4))ᶜ ⊔ edge 0 (Fin.last (m + 3)) = (pathGraph (m + 4))ᶜ := by
  have hdel := congrArg compl (deleteEdges_cycleGraph_zero_last (m + 1))
  ext x y
  have h := iff_of_eq (congrFun (congrFun (congrArg Adj hdel) x) y)
  simp only [sup_adj, compl_adj, edge_adj, deleteEdges_adj, Set.mem_singleton_iff, not_and,
    not_not, ne_eq] at h ⊢
  constructor
  · rintro (⟨hne, hnc⟩ | ⟨hpair, hne⟩)
    · exact h.1 ⟨hne, fun hcyc ↦ absurd hcyc hnc⟩
    · refine ⟨hne, ?_⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathGraph_adj]
  · intro hp
    by_cases hs : s(x, y) = s(0, Fin.last (m + 3))
    · right
      exact ⟨Sym2.eq_iff.1 hs, hp.1⟩
    · left
      refine ⟨hp.1, fun hcyc ↦ hp.2 ?_⟩
      rw [← deleteEdges_cycleGraph_zero_last (m + 1), deleteEdges_adj]
      exact ⟨hcyc, hs⟩

private lemma cycleGraph_compl_four_not_adj (m : ℕ) (x : Fin (m + 4)) :
    (cycleGraph (m + 4)).Adj 0 x ↔ x.val = 1 ∨ x.val = m + 3 := by
  have h1 : (1 : Fin (m + 4)).val = 1 := by simp
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | h0
    · left; exact h1
    · right
      have hv := congrArg Fin.val h0
      rw [Fin.val_zero, Fin.val_add, h1] at hv
      have hx : x.val < m + 4 := x.isLt
      rcases lt_or_eq_of_le (by omega : x.val ≤ m + 3) with hlt | heq
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · exact heq
  · intro h
    rcases h with hx1 | hxm
    · have hx : x = (0 : Fin (m + 4)) + 1 := Fin.ext (by rw [zero_add, h1, hx1])
      exact hx ▸ TauCeti.cycleGraph_adj_add_one (by omega) 0
    · have h0 : (0 : Fin (m + 4)) = x + 1 := Fin.ext (by
        rw [Fin.val_add, h1, hxm, Fin.val_zero, show m + 3 + 1 = m + 4 by omega, Nat.mod_self])
      exact (h0 ▸ TauCeti.cycleGraph_adj_add_one (by omega) x).symm

private lemma cycleGraph_compl_four_last_adj (m : ℕ) (x : Fin (m + 4)) :
    (cycleGraph (m + 4)).Adj (Fin.last (m + 3)) x ↔ x.val = 0 ∨ x.val = m + 2 := by
  have h1 : (1 : Fin (m + 4)).val = 1 := by simp
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | hlast
    · left
      rw [Fin.val_add, Fin.val_last, h1, show m + 3 + 1 = m + 4 by omega, Nat.mod_self]
    · right
      have hv := congrArg Fin.val hlast
      rw [Fin.val_last, Fin.val_add, h1] at hv
      have hx : x.val < m + 4 := x.isLt
      rcases lt_or_eq_of_le (by omega : x.val ≤ m + 3) with hlt | heq
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [heq, show m + 3 + 1 = m + 4 by omega, Nat.mod_self] at hv
        omega
  · intro h
    rcases h with hx0 | hxm
    · have hx : x = Fin.last (m + 3) + 1 := Fin.ext (by
        rw [Fin.val_add, Fin.val_last, h1, hx0, show m + 3 + 1 = m + 4 by omega, Nat.mod_self])
      exact hx ▸ TauCeti.cycleGraph_adj_add_one (by omega) (Fin.last (m + 3))
    · have hlast : Fin.last (m + 3) = x + 1 := Fin.ext (by
        rw [Fin.val_last, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
        omega)
      exact (hlast ▸ TauCeti.cycleGraph_adj_add_one (by omega) x).symm

private def complCycleMergeMap (m : ℕ) (x : {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) :
    Fin (m + 2) ⊕ Unit :=
  if x.val.val = 0 then Sum.inr ()
  else Sum.inl ⟨x.val.val - 1, by
    have hxlt : x.val.val < m + 4 := x.val.isLt
    have hv : x.val.val ≠ m + 3 := fun h ↦ x.property (Fin.ext (h.trans (Fin.val_last _).symm))
    omega⟩

private lemma zero_ne_last_fin_four_add (m : ℕ) : (0 : Fin (m + 4)) ≠ Fin.last (m + 3) := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = (Fin.last (m + 3)).val at hv
  rw [Fin.val_last] at hv
  omega

private def complCycleMergeInv (m : ℕ) :
    Fin (m + 2) ⊕ Unit → {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}
  | Sum.inl k => ⟨⟨k.val + 1, by omega⟩, fun h ↦ by
      have hv := congrArg Fin.val h
      change k.val + 1 = (Fin.last (m + 3)).val at hv
      rw [Fin.val_last] at hv
      omega⟩
  | Sum.inr () => ⟨0, zero_ne_last_fin_four_add m⟩

private def complCycleMergeEquiv (m : ℕ) :
    {z : Fin (m + 4) // z ≠ Fin.last (m + 3)} ≃ Fin (m + 2) ⊕ Unit where
  toFun := complCycleMergeMap m
  invFun := complCycleMergeInv m
  left_inv x := by
    rcases x with ⟨⟨k, hk⟩, hne⟩
    have hkl : k ≠ m + 3 := fun h ↦ hne (Fin.ext (by
      change k = (Fin.last (m + 3)).val
      rw [h, Fin.val_last]))
    by_cases hk0 : k = 0
    · subst hk0
      simp only [complCycleMergeMap, ↓reduceIte, complCycleMergeInv]
      exact Subtype.ext (Fin.ext rfl)
    · simp only [complCycleMergeMap, hk0, ↓reduceIte, complCycleMergeInv]
      exact Subtype.ext (Fin.ext (by
        change (k - 1) + 1 = k
        omega))
  right_inv := by
    rintro (k | ⟨⟩)
    · simp only [complCycleMergeInv, complCycleMergeMap, Fin.val_mk, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Fin.eta]
    · simp only [complCycleMergeInv, complCycleMergeMap, Fin.val_zero, ↓reduceIte]

@[simp]
private lemma complCycleMergeEquiv_apply (m : ℕ)
    (x : {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) :
    complCycleMergeEquiv m x = complCycleMergeMap m x := rfl

private def isoComplCycleMerge (m : ℕ) :
    (cycleGraph (m + 4))ᶜ.mergeVertices 0 (Fin.last (m + 3)) ≃g
      (pathGraph (m + 2))ᶜ.join (⊤ : SimpleGraph Unit) where
  toEquiv := complCycleMergeEquiv m
  map_rel_iff' {x y} := by
    change ((pathGraph (m + 2))ᶜ.join (⊤ : SimpleGraph Unit)).Adj
        (complCycleMergeMap m x) (complCycleMergeMap m y) ↔
      ((cycleGraph (m + 4))ᶜ.mergeVertices 0 (Fin.last (m + 3))).Adj x y
    have h0last : (0 : Fin (m + 4)) ≠ Fin.last (m + 3) := zero_ne_last_fin_four_add m
    rcases x with ⟨⟨k₁, hk₁⟩, hne₁⟩
    rcases y with ⟨⟨k₂, hk₂⟩, hne₂⟩
    have hkl₁ : k₁ ≠ m + 3 := fun h ↦ hne₁ (Fin.ext (by
      change k₁ = (Fin.last (m + 3)).val
      rw [h, Fin.val_last]))
    have hkl₂ : k₂ ≠ m + 3 := fun h ↦ hne₂ (Fin.ext (by
      change k₂ = (Fin.last (m + 3)).val
      rw [h, Fin.val_last]))
    by_cases h10 : k₁ = 0 <;> by_cases h20 : k₂ = 0
    · subst h10 h20
      simp only [complCycleMergeMap, ↓reduceIte]
      have heq : (⟨⟨0, hk₁⟩, hne₁⟩ : {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) =
          ⟨⟨0, hk₂⟩, hne₂⟩ := Subtype.ext (Fin.ext rfl)
      rw [heq]
      exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
    · subst h10
      simp only [complCycleMergeMap, ↓reduceIte, h20, join_adj_inr_inl, true_iff]
      have hx0 : (⟨⟨0, hk₁⟩, hne₁⟩ : {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) =
          ⟨0, h0last⟩ := Subtype.ext (Fin.ext rfl)
      rw [hx0, mergeVertices_adj_left h0last (fun h ↦ by
        have hv := congrArg Fin.val h
        change k₂ = (0 : Fin (m + 4)).val at hv
        have hz : (0 : Fin (m + 4)).val = 0 := rfl
        omega)]
      simp only [compl_adj, ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last,
        cycleGraph_compl_four_not_adj, cycleGraph_compl_four_last_adj]
      omega
    · subst h20
      simp only [complCycleMergeMap, h10, ↓reduceIte, join_adj_inl_inr, true_iff]
      have hy0 : (⟨⟨0, hk₂⟩, hne₂⟩ : {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) =
          ⟨0, h0last⟩ := Subtype.ext (Fin.ext rfl)
      rw [hy0, mergeVertices_adj_right h0last (fun h ↦ by
        have hv := congrArg Fin.val h
        change k₁ = (0 : Fin (m + 4)).val at hv
        have hz : (0 : Fin (m + 4)).val = 0 := rfl
        omega)]
      rw [adj_comm (cycleGraph (m + 4))ᶜ ⟨k₁, hk₁⟩ 0,
        adj_comm (cycleGraph (m + 4))ᶜ ⟨k₁, hk₁⟩ (Fin.last (m + 3))]
      simp only [compl_adj, ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last,
        cycleGraph_compl_four_not_adj, cycleGraph_compl_four_last_adj]
      omega
    · simp only [complCycleMergeMap, h10, ↓reduceIte, h20, join_adj_inl]
      rw [mergeVertices_adj_of_ne
          (fun h ↦ by
            have hv := congrArg Fin.val h
            change k₁ = (0 : Fin (m + 4)).val at hv
            have hz : (0 : Fin (m + 4)).val = 0 := rfl
            omega)
          (fun h ↦ by
            have hv := congrArg Fin.val h
            change k₂ = (0 : Fin (m + 4)).val at hv
            have hz : (0 : Fin (m + 4)).val = 0 := rfl
            omega),
        compl_adj, compl_adj, pathGraph_adj]
      simp only [ne_eq, Fin.ext_iff]
      have h1val : (1 : Fin (m + 4)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hadj_iff : (cycleGraph (m + 4)).Adj ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↔
          k₁ + 1 = k₂ ∨ k₂ + 1 = k₁ := by
        constructor
        · intro h
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with hj' | hi'
          · have hv : k₂ = (k₁ + 1) % (m + 4) := by
              simpa [Fin.val_add, h1val] using congrArg Fin.val hj'
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            left
            omega
          · have hv : k₁ = (k₂ + 1) % (m + 4) := by
              simpa [Fin.val_add, h1val] using congrArg Fin.val hi'
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            right
            omega
        · intro h
          rcases h with h12 | h21
          · have hk2 : (⟨k₂, hk₂⟩ : Fin (m + 4)) = ⟨k₁, hk₁⟩ + 1 := Fin.ext (by
              rw [Fin.val_add, h1val, Fin.val_mk, Fin.val_mk, Nat.mod_eq_of_lt (by omega)]
              exact h12.symm)
            exact hk2 ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨k₁, hk₁⟩
          · have hk1 : (⟨k₁, hk₁⟩ : Fin (m + 4)) = ⟨k₂, hk₂⟩ + 1 := Fin.ext (by
              rw [Fin.val_add, h1val, Fin.val_mk, Fin.val_mk, Nat.mod_eq_of_lt (by omega)]
              exact h21.symm)
            exact (hk1 ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨k₂, hk₂⟩).symm
      rw [hadj_iff]
      change (¬ k₁ - 1 = k₂ - 1 ∧ ¬ (k₁ - 1 + 1 = k₂ - 1 ∨ k₂ - 1 + 1 = k₁ - 1)) ↔ _
      omega

/-- Graphical Bell number of the cycle complement $\overline{C_n}$ ($4 \le n$):
$\mathcal{B}(\overline{C_n}) = F_{n + 1} + F_{n - 1}$. -/
theorem graphicalBell_compl_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n)ᶜ.graphicalBell = Nat.fib (n + 1) + Nat.fib (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hnadj : ¬ (cycleGraph (m + 4))ᶜ.Adj 0 (Fin.last (m + 3)) := by
    rw [compl_adj, not_and, not_not, cycleGraph_compl_four_not_adj, Fin.val_last]
    exact fun _ ↦ Or.inr rfl
  have hrec := graphicalBell_eq_sup_edge_add_mergeVertices (cycleGraph (m + 4))ᶜ
    (zero_ne_last_fin_four_add m) hnadj
  rw [compl_cycleGraph_sup_edge_eq_compl_pathGraph m, (isoComplCycleMerge m).graphicalBell_eq,
    graphicalBell_join, graphicalBell_unique (⊤ : SimpleGraph Unit), mul_one,
    graphicalBell_compl_pathGraph, graphicalBell_compl_pathGraph] at hrec
  rw [show m + 2 + 1 = m + 4 - 1 by omega] at hrec
  exact hrec

/-- Graphical Bell number of $\overline{C_n}$ ($4 \le n$) in terms of Lucas numbers
`LinearRecurrence.lucasV 1 (-1) n`. -/
theorem graphicalBell_compl_cycleGraph_eq_lucasV {n : ℕ} (hn : 4 ≤ n) :
    ((cycleGraph n)ᶜ.graphicalBell : ℤ) = LinearRecurrence.lucasV (1 : ℤ) (-1) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [graphicalBell_compl_cycleGraph (by omega), show m + 4 = (m + 3) + 1 by omega,
    LinearRecurrence.lucasV_succ_eq]
  simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib]
  push_cast
  rw [show m + 3 + 1 + 1 = (m + 3) + 2 by omega, Nat.fib_add_two]
  push_cast
  ring

/-- Graphical $2$-Bell number of the cycle complement $\overline{C_n}$ ($4 \le n$):
$\mathcal{T}(\overline{C_n}) = n\,F_{n + 1}$. -/
theorem graphicalTwoBell_compl_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n)ᶜ.graphicalTwoBell = n * Nat.fib (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hnadj : ¬ (cycleGraph (m + 4))ᶜ.Adj 0 (Fin.last (m + 3)) := by
    rw [compl_adj, not_and, not_not, cycleGraph_compl_four_not_adj, Fin.val_last]
    exact fun _ ↦ Or.inr rfl
  have hrec := graphicalTwoBell_eq_sup_edge_add_mergeVertices (cycleGraph (m + 4))ᶜ
    (zero_ne_last_fin_four_add m) hnadj
  rw [compl_cycleGraph_sup_edge_eq_compl_pathGraph m, (isoComplCycleMerge m).graphicalTwoBell_eq,
    graphicalTwoBell_join, graphicalBell_unique (⊤ : SimpleGraph Unit),
    graphicalTwoBell_unique (⊤ : SimpleGraph Unit), mul_one, mul_one,
    graphicalBell_compl_pathGraph, show m + 2 + 1 = m + 3 by omega] at hrec
  have h5_1 := five_mul_graphicalTwoBell_compl_pathGraph (n := m + 4) (by omega)
  have h5_2 := five_mul_graphicalTwoBell_compl_pathGraph (n := m + 2) (by omega)
  have h5 : 5 * (cycleGraph (m + 4))ᶜ.graphicalTwoBell =
      5 * ((m + 4) * Nat.fib (m + 4 + 1)) := by
    have hmul : 5 * (cycleGraph (m + 4))ᶜ.graphicalTwoBell =
        5 * (pathGraph (m + 4))ᶜ.graphicalTwoBell +
          5 * (pathGraph (m + 2))ᶜ.graphicalTwoBell + 5 * Nat.fib (m + 3) := by omega
    rw [hmul, h5_1, h5_2]
    have hmul1 : 2 * (m + 4) - 1 = 2 * m + 7 := by omega
    have hmul2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    rw [hmul1, hmul2, show m + 4 + 2 = m + 6 by omega, show m + 4 + 1 = m + 5 by omega,
      show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
      show m + 6 = m + 4 + 2 by omega, show m + 5 = m + 3 + 2 by omega,
      Nat.fib_add_two (n := m + 4), Nat.fib_add_two (n := m + 3)]
    ring
  exact Nat.mul_left_cancel (by decide : 0 < 5) h5

/-- Average color count of the cycle complement $\overline{C_n}$ ($4 \le n$):
$\mathcal{A}(\overline{C_n}) = \frac{n\,F_{n + 1}}{F_{n + 1} + F_{n - 1}}$. -/
theorem avgColorCount_compl_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n)ᶜ.avgColorCount =
      ((n * Nat.fib (n + 1) : ℕ) : ℚ) / ((Nat.fib (n + 1) + Nat.fib (n - 1) : ℕ) : ℚ) := by
  rw [avgColorCount_def, graphicalTwoBell_compl_cycleGraph hn, graphicalBell_compl_cycleGraph hn]

/-- Average color count of $\overline{C_n}$ ($4 \le n$) expressed with Lucas numbers
`LinearRecurrence.lucasV 1 (-1) n`. -/
theorem avgColorCount_compl_cycleGraph_eq_lucasV {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n)ᶜ.avgColorCount =
      ((n * Nat.fib (n + 1) : ℕ) : ℚ) / ((LinearRecurrence.lucasV (1 : ℤ) (-1) n : ℤ) : ℚ) := by
  rw [avgColorCount_def, graphicalTwoBell_compl_cycleGraph hn]
  congr 1
  exact_mod_cast graphicalBell_compl_cycleGraph_eq_lucasV hn

end Complements

end SimpleGraph

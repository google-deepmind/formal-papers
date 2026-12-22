module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graphical Bell Invariants of Cycle Graphs

This module establishes vertex-identification and edge-deletion recurrences for cycle graphs
$C_n$ ($n \ge 3$) and computes alternating Bell sums for the graphical Bell number, graphical
$2$-Bell number, and average color count of $C_n \oplus_g p K_1$.

## Main declarations

* `SimpleGraph.Iso.sumMergeVerticesLeft`: isomorphism
  `(G ⊕g H).mergeVertices (.inl u) (.inl v) ≃g G.mergeVertices u v ⊕g H`.
* `SimpleGraph.deleteEdges_cycleGraph_zero_last`: deleting `{s(0, Fin.last (m + 2))}` from
  `cycleGraph (m + 3)` leaves `pathGraph (m + 3)`.
* `SimpleGraph.Iso.mergeVerticesCycleGraphThree`, `SimpleGraph.Iso.mergeVerticesCycleGraphSucc`:
  cycle contraction isomorphisms $(C_3)_{|0,2} \simeq_g P_2$ and $(C_{m+4})_{|0,m+3} \simeq_g
  C_{m+3}$.
* `SimpleGraph.colorPartitionCount_cycleGraph_three_sum`,
  `SimpleGraph.colorPartitionCount_cycleGraph_add_four_sum`,
  `SimpleGraph.colorPartitionCount_cycleGraph_of_four_le`,
  `SimpleGraph.graphicalBell_cycleGraph_sum_bot`,
  `SimpleGraph.graphicalTwoBell_cycleGraph_sum_bot`,
  `SimpleGraph.avgColorCount_cycleGraph_sum_bot`: deletion-contraction recurrences and alternating
  Bell sum formulas for $C_n$ and $C_n \oplus_g p K_1$.

## Source correspondence

* `prop:sg_gb_basic_families`: `SimpleGraph.colorPartitionCount_cycleGraph_of_four_le`,
  `SimpleGraph.colorPartitionCount_cycleGraph_add_four_sum`,
  `SimpleGraph.graphicalBell_cycleGraph_sum_bot`,
  `SimpleGraph.graphicalTwoBell_cycleGraph_sum_bot`,
  `SimpleGraph.avgColorCount_cycleGraph_sum_bot`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat Finset

namespace SimpleGraph

section SumMergeLeft

variable {V W : Type*}

/-- Canonical isomorphism identifying two vertices inside the left summand of a disjoint sum:
`(G ⊕g H).mergeVertices (.inl u) (.inl v) ≃g G.mergeVertices u v ⊕g H`. -/
def Iso.sumMergeVerticesLeft (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (G ⊕g H).mergeVertices (.inl u) (.inl v) ≃g G.mergeVertices u v ⊕g H where
  toFun := fun
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, fun ha ↦ h (congrArg Sum.inl ha)⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr b
  invFun := fun
    | Sum.inl a => ⟨Sum.inl a.val, fun ha ↦ a.property (Sum.inl.inj ha)⟩
    | Sum.inr b => ⟨Sum.inr b, Sum.inr_ne_inl⟩
  left_inv := by
    rintro ⟨a | b, h⟩ <;> rfl
  right_inv := by
    rintro (⟨a, ha⟩ | b) <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨a₁ | b₁, h₁⟩ <;> rcases y with ⟨a₂ | b₂, h₂⟩
    · change (G.mergeVertices u v ⊕g H).Adj
          (Sum.inl ⟨a₁, fun ha ↦ h₁ (congrArg Sum.inl ha)⟩)
          (Sum.inl ⟨a₂, fun ha ↦ h₂ (congrArg Sum.inl ha)⟩) ↔
        ((G ⊕g H).mergeVertices (.inl u) (.inl v)).Adj ⟨.inl a₁, h₁⟩ ⟨.inl a₂, h₂⟩
      rw [sum_adj_inl, mergeVertices_adj, mergeVertices_adj]
      simp only [ne_eq, Subtype.mk.injEq, Sum.inl.injEq, sum_adj_inl]
    · refine ⟨fun h ↦ False.elim (by simp at h), fun h ↦ False.elim ?_⟩
      rw [mergeVertices_adj] at h
      rcases h with ⟨_, ⟨_, hx | hx⟩ | ⟨hy, _⟩ | ⟨_, _, hx⟩⟩
      · simp at hx
      · simp at hx
      · simp at hy
      · simp at hx
    · refine ⟨fun h ↦ False.elim (by simp at h), fun h ↦ False.elim ?_⟩
      rw [mergeVertices_adj] at h
      rcases h with ⟨_, ⟨hx, _⟩ | ⟨_, hx | hx⟩ | ⟨_, _, hx⟩⟩
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
    · have hb1 : (⟨Sum.inr b₁, h₁⟩ : {z : V ⊕ W // z ≠ .inl v}).val ≠ .inl u := Sum.inr_ne_inl
      have hb2 : (⟨Sum.inr b₂, h₂⟩ : {z : V ⊕ W // z ≠ .inl v}).val ≠ .inl u := Sum.inr_ne_inl
      simp [hb1, hb2]

end SumMergeLeft

section CycleGraphs

variable {W : Type*}

private lemma add_one_eq_zero_iff_fin {m : ℕ} (u : Fin (m + 3)) :
    u + 1 = 0 ↔ u = Fin.last (m + 2) := by
  have h1 : (1 : Fin (m + 3)).val = 1 := by simp
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, h1, Fin.val_zero] at hv
    have hu : u.val < m + 3 := u.isLt
    have hu_eq : u.val = m + 2 := by
      rcases lt_or_eq_of_le (by omega : u.val ≤ m + 2) with hlt | heq
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · exact heq
    exact Fin.ext (hu_eq.trans (Fin.val_last (m + 2)).symm)
  · intro h
    subst h
    apply Fin.ext
    rw [Fin.val_add, h1, Fin.val_last, Fin.val_zero, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]

private lemma add_one_val_of_ne_last {m : ℕ} {u : Fin (m + 3)} (hu : u ≠ Fin.last (m + 2)) :
    (u + 1).val = u.val + 1 := by
  have h1 : (1 : Fin (m + 3)).val = 1 := by simp
  have hne : u.val ≠ m + 2 := fun h ↦ hu (Fin.ext (h.trans (Fin.val_last (m + 2)).symm))
  have hlt : u.val < m + 3 := u.isLt
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

/-- Deleting `{s(0, Fin.last (m + 2))}` from `cycleGraph (m + 3)` leaves `pathGraph (m + 3)`. -/
@[simp]
theorem deleteEdges_cycleGraph_zero_last (m : ℕ) :
    (cycleGraph (m + 3)).deleteEdges {s(0, Fin.last (m + 2))} = pathGraph (m + 3) := by
  ext u v
  rw [deleteEdges_adj, Set.mem_singleton_iff, pathGraph_adj]
  constructor
  · rintro ⟨hadj, hs⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · by_cases hu : u = Fin.last (m + 2)
      · subst hu
        rw [(add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl] at hs
        exact False.elim (hs (Sym2.eq_swap))
      · left
        exact (add_one_val_of_ne_last hu).symm
    · by_cases hv : v = Fin.last (m + 2)
      · subst hv
        rw [(add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl] at hs
        exact False.elim (hs rfl)
      · right
        exact (add_one_val_of_ne_last hv).symm
  · rintro (huv | hvu)
    · have hv : v = u + 1 := Fin.ext (by
        have hlt : u.val + 1 < m + 3 := huv ▸ v.isLt
        rw [add_one_val_of_ne_last (fun hu ↦ by
          have := (congrArg Fin.val hu).trans (Fin.val_last _)
          omega)]
        exact huv.symm)
      refine ⟨hv ▸ TauCeti.cycleGraph_adj_add_one (by omega) u, fun hs ↦ ?_⟩
      rcases Sym2.eq_iff.1 hs with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
      · have hu' : u.val = 0 := congrArg Fin.val hu0
        have hv' : v.val = m + 2 := (congrArg Fin.val hv0).trans (Fin.val_last _)
        omega
      · have hu' : u.val = m + 2 := (congrArg Fin.val hu0).trans (Fin.val_last _)
        have hv' : v.val = 0 := congrArg Fin.val hv0
        omega
    · have hu : u = v + 1 := Fin.ext (by
        have hlt : v.val + 1 < m + 3 := hvu ▸ u.isLt
        rw [add_one_val_of_ne_last (fun hv ↦ by
          have := (congrArg Fin.val hv).trans (Fin.val_last _)
          omega)]
        exact hvu.symm)
      refine ⟨(hu ▸ TauCeti.cycleGraph_adj_add_one (by omega) v).symm, fun hs ↦ ?_⟩
      rcases Sym2.eq_iff.1 hs with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
      · have hu' : u.val = 0 := congrArg Fin.val hu0
        have hv' : v.val = m + 2 := (congrArg Fin.val hv0).trans (Fin.val_last _)
        omega
      · have hu' : u.val = m + 2 := (congrArg Fin.val hu0).trans (Fin.val_last _)
        have hv' : v.val = 0 := congrArg Fin.val hv0
        omega

private def mergeCycleEquivFin {n : ℕ} :
    {x : Fin (n + 1) // x ≠ Fin.last n} ≃ Fin n where
  toFun x := ⟨x.val.val, by
    have hlt : x.val.val < n + 1 := x.val.isLt
    have hne : x.val.val ≠ n := fun h ↦ x.property (Fin.ext (h.trans (Fin.val_last n).symm))
    omega⟩
  invFun i := ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
  left_inv x := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

@[simp]
private lemma mergeCycleEquivFin_val {n : ℕ} (x : {x : Fin (n + 1) // x ≠ Fin.last n}) :
    (mergeCycleEquivFin x).val = x.val.val := rfl

/-- Merging `0` and `Fin.last 2` in `cycleGraph 3` gives a graph isomorphic to `pathGraph 2`. -/
def Iso.mergeVerticesCycleGraphThree :
    (cycleGraph 3).mergeVertices 0 (Fin.last 2) ≃g pathGraph 2 where
  toEquiv := mergeCycleEquivFin
  map_rel_iff' {x y} := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    fin_cases x <;> fin_cases y
    · simp [mergeCycleEquivFin]
    · simp only [Fin.reduceLast, ne_eq, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero,
        not_false_eq_true, mergeVertices_adj_left, pathGraph_adj, mergeCycleEquivFin_val,
        Fin.val_zero, Fin.val_one]
      clear hx hy
      decide
    · exact False.elim (hy rfl)
    · simp only [Fin.reduceLast, ne_eq, Fin.isValue, Fin.mk_one, Fin.zero_eta, one_ne_zero,
        not_false_eq_true, mergeVertices_adj_right, pathGraph_adj, mergeCycleEquivFin_val,
        Fin.val_one, Fin.val_zero]
      clear hx hy
      decide
    · simp [mergeCycleEquivFin]
    · exact False.elim (hy rfl)
    · exact False.elim (hx rfl)
    · exact False.elim (hx rfl)
    · exact False.elim (hx rfl)

private lemma cycleGraph_four_adj_iff_val {m : ℕ} (x y : Fin (m + 4)) :
    (cycleGraph (m + 4)).Adj x y ↔
      (x.val + 1 = y.val ∨ (x.val = m + 3 ∧ y.val = 0)) ∨
      (y.val + 1 = x.val ∨ (y.val = m + 3 ∧ x.val = 0)) := by
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · left
      by_cases hx : x = Fin.last (m + 3)
      · right
        rw [hx, (add_one_eq_zero_iff_fin (Fin.last (m + 3))).2 rfl, Fin.val_last, Fin.val_zero]
        exact ⟨rfl, rfl⟩
      · left
        exact (add_one_val_of_ne_last hx).symm
    · right
      by_cases hy : y = Fin.last (m + 3)
      · right
        rw [hy, (add_one_eq_zero_iff_fin (Fin.last (m + 3))).2 rfl, Fin.val_last, Fin.val_zero]
        exact ⟨rfl, rfl⟩
      · left
        exact (add_one_val_of_ne_last hy).symm
  · intro h
    rcases h with (hxy | ⟨hx, hy⟩) | (hyx | ⟨hy, hx⟩)
    · have hy_eq : y = x + 1 := Fin.ext (by
        have hlt : x.val + 1 < m + 4 := hxy ▸ y.isLt
        rw [add_one_val_of_ne_last (fun hx ↦ by
          have := (congrArg Fin.val hx).trans (Fin.val_last _)
          omega)]
        exact hxy.symm)
      exact hy_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) x
    · have hx_eq : x = Fin.last (m + 3) := Fin.ext (hx.trans (Fin.val_last _).symm)
      have hy_eq : y = x + 1 := by
        rw [hx_eq, (add_one_eq_zero_iff_fin (Fin.last (m + 3))).2 rfl]
        exact Fin.ext hy
      exact hy_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) x
    · have hx_eq : x = y + 1 := Fin.ext (by
        have hlt : y.val + 1 < m + 4 := hyx ▸ x.isLt
        rw [add_one_val_of_ne_last (fun hy ↦ by
          have := (congrArg Fin.val hy).trans (Fin.val_last _)
          omega)]
        exact hyx.symm)
      exact (hx_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) y).symm
    · have hy_eq : y = Fin.last (m + 3) := Fin.ext (hy.trans (Fin.val_last _).symm)
      have hx_eq : x = y + 1 := by
        rw [hy_eq, (add_one_eq_zero_iff_fin (Fin.last (m + 3))).2 rfl]
        exact Fin.ext hx
      exact (hx_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) y).symm

/-- Merging `0` and `Fin.last (m + 3)` in `cycleGraph (m + 4)` gives a graph isomorphic to
`cycleGraph (m + 3)`. -/
def Iso.mergeVerticesCycleGraphSucc (m : ℕ) :
    (cycleGraph (m + 4)).mergeVertices 0 (Fin.last (m + 3)) ≃g cycleGraph (m + 3) where
  toEquiv := mergeCycleEquivFin
  map_rel_iff' {x y} := by
    have h0last : (0 : Fin (m + 4)) ≠ Fin.last (m + 3) := by simp [Fin.ext_iff]
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    have hxlt : x.val ≤ m + 2 := by
      have : x.val < m + 4 := x.isLt
      have : x.val ≠ m + 3 := fun h ↦ hx (Fin.ext (h.trans (Fin.val_last _).symm))
      omega
    have hylt : y.val ≤ m + 2 := by
      have : y.val < m + 4 := y.isLt
      have : y.val ≠ m + 3 := fun h ↦ hy (Fin.ext (h.trans (Fin.val_last _).symm))
      omega
    have hcycle_lt : ∀ a b : Fin (m + 3), (cycleGraph (m + 3)).Adj a b ↔
        (a.val + 1 = b.val ∨ (a.val = m + 2 ∧ b.val = 0)) ∨
        (b.val + 1 = a.val ∨ (b.val = m + 2 ∧ a.val = 0)) := by
      intro a b
      constructor
      · intro h
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
        · left
          by_cases ha : a = Fin.last (m + 2)
          · right
            rw [ha, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl,
              Fin.val_last, Fin.val_zero]
            exact ⟨rfl, rfl⟩
          · left
            exact (add_one_val_of_ne_last ha).symm
        · right
          by_cases hb : b = Fin.last (m + 2)
          · right
            rw [hb, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl,
              Fin.val_last, Fin.val_zero]
            exact ⟨rfl, rfl⟩
          · left
            exact (add_one_val_of_ne_last hb).symm
      · intro h
        rcases h with (hab | ⟨ha, hb⟩) | (hba | ⟨hb, ha⟩)
        · have hb_eq : b = a + 1 := Fin.ext (by
            have hlt : a.val + 1 < m + 3 := hab ▸ b.isLt
            rw [add_one_val_of_ne_last (fun ha ↦ by
              have := (congrArg Fin.val ha).trans (Fin.val_last _)
              omega)]
            exact hab.symm)
          exact hb_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) a
        · have ha_eq : a = Fin.last (m + 2) := Fin.ext (ha.trans (Fin.val_last _).symm)
          have hb_eq : b = a + 1 := by
            rw [ha_eq, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl]
            exact Fin.ext hb
          exact hb_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) a
        · have ha_eq : a = b + 1 := Fin.ext (by
            have hlt : b.val + 1 < m + 3 := hba ▸ a.isLt
            rw [add_one_val_of_ne_last (fun hb ↦ by
              have := (congrArg Fin.val hb).trans (Fin.val_last _)
              omega)]
            exact hba.symm)
          exact (ha_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) b).symm
        · have hb_eq : b = Fin.last (m + 2) := Fin.ext (hb.trans (Fin.val_last _).symm)
          have ha_eq : a = b + 1 := by
            rw [hb_eq, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl]
            exact Fin.ext ha
          exact (ha_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) b).symm
    have h0_three : ∀ a : Fin (m + 3),
        (cycleGraph (m + 3)).Adj 0 a ↔ a.val = 1 ∨ a.val = m + 2 := fun a ↦ by
      rw [hcycle_lt]
      have hz : (0 : Fin (m + 3)).val = 0 := rfl
      rw [hz]
      omega
    have h0_four : ∀ a : Fin (m + 4),
        (cycleGraph (m + 4)).Adj 0 a ↔ a.val = 1 ∨ a.val = m + 3 := fun a ↦ by
      rw [cycleGraph_four_adj_iff_val]
      have hz : (0 : Fin (m + 4)).val = 0 := rfl
      rw [hz]
      omega
    have hlast_four : ∀ a : Fin (m + 4),
        (cycleGraph (m + 4)).Adj (Fin.last (m + 3)) a ↔ a.val = 0 ∨ a.val = m + 2 := fun a ↦ by
      rw [cycleGraph_four_adj_iff_val, Fin.val_last]
      omega
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · subst hx0 hy0
      simp
    · rw [show (⟨x, hx⟩ : {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) = ⟨0, h0last⟩ from
          Subtype.ext hx0,
        mergeVertices_adj_left h0last (fun h ↦ hy0 h)]
      subst hx0
      have hm0 : mergeCycleEquivFin ⟨(0 : Fin (m + 4)), hx⟩ = 0 := Fin.ext rfl
      rw [hm0, h0_three, h0_four, hlast_four, mergeCycleEquivFin_val]
      dsimp only
      have hy0' : y.val ≠ 0 := fun h ↦ hy0 (Fin.ext h)
      omega
    · rw [show (⟨y, hy⟩ : {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) = ⟨0, h0last⟩ from
          Subtype.ext hy0,
        mergeVertices_adj_right h0last (fun h ↦ hx0 h)]
      subst hy0
      have hm0 : mergeCycleEquivFin ⟨(0 : Fin (m + 4)), hy⟩ = 0 := Fin.ext rfl
      rw [hm0, adj_comm (cycleGraph (m + 3)), h0_three,
        adj_comm (cycleGraph (m + 4)) x 0, h0_four,
        adj_comm (cycleGraph (m + 4)) x (Fin.last (m + 3)), hlast_four,
        mergeCycleEquivFin_val]
      dsimp only
      have hx0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      omega
    · rw [mergeVertices_adj_of_ne hx0 hy0, hcycle_lt, cycleGraph_four_adj_iff_val]
      simp only [mergeCycleEquivFin_val]
      have hx0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      have hy0' : y.val ≠ 0 := fun h ↦ hy0 (Fin.ext h)
      omega

private lemma deleteEdges_cycleGraph_sum (m : ℕ) (H : SimpleGraph W) :
    ((cycleGraph (m + 3)) ⊕g H).deleteEdges {s(Sum.inl 0, Sum.inl (Fin.last (m + 2)))} =
      pathGraph (m + 3) ⊕g H := by
  ext x y
  rcases x with u | u <;> rcases y with v | v
  · rw [deleteEdges_adj, Set.mem_singleton_iff, sum_adj_inl, sum_adj_inl,
      ← deleteEdges_cycleGraph_zero_last m, deleteEdges_adj, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ ?_
    simp
  · simp [deleteEdges_adj]
  · simp [deleteEdges_adj]
  · simp [deleteEdges_adj]

private def isoSumCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    (G₁ ⊕g H₁) ≃g (G₂ ⊕g H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · exact e₁.map_rel_iff
    · simp
    · simp
    · exact e₂.map_rel_iff

private def isoMergeCycleThreeSum (H : SimpleGraph W) :
    ((cycleGraph 3) ⊕g H).mergeVertices (Sum.inl 0) (Sum.inl (Fin.last 2)) ≃g
      pathGraph 2 ⊕g H :=
  (Iso.sumMergeVerticesLeft (cycleGraph 3) H 0 (Fin.last 2)).trans
    (isoSumCongr Iso.mergeVerticesCycleGraphThree Iso.refl)

private def isoMergeCycleSuccSum (m : ℕ) (H : SimpleGraph W) :
    ((cycleGraph (m + 4)) ⊕g H).mergeVertices (Sum.inl 0) (Sum.inl (Fin.last (m + 3))) ≃g
      cycleGraph (m + 3) ⊕g H :=
  (Iso.sumMergeVerticesLeft (cycleGraph (m + 4)) H 0 (Fin.last (m + 3))).trans
    (isoSumCongr (Iso.mergeVerticesCycleGraphSucc m) Iso.refl)

/-- Additive deletion-contraction recurrence for $C_3 \oplus_g H$:
$S(C_3 \oplus_g H, k) + S(P_2 \oplus_g H, k) = S(P_3 \oplus_g H, k)$. -/
theorem colorPartitionCount_cycleGraph_three_sum [Finite W] (H : SimpleGraph W) (k : ℕ) :
    (cycleGraph 3 ⊕g H).colorPartitionCount k + (pathGraph 2 ⊕g H).colorPartitionCount k =
      (pathGraph 3 ⊕g H).colorPartitionCount k := by
  have hadj : (cycleGraph 3 ⊕g H).Adj (Sum.inl 0) (Sum.inl (Fin.last 2)) :=
    sum_adj_inl.2 (by decide)
  have h := colorPartitionCount_add_mergeVertices_eq_deleteEdges (cycleGraph 3 ⊕g H) hadj k
  rwa [(isoMergeCycleThreeSum H).colorPartitionCount_eq, deleteEdges_cycleGraph_sum] at h

/-- Additive deletion-contraction recurrence for $C_{m+4} \oplus_g H$:
$S(C_{m + 4} \oplus_g H, k) + S(C_{m + 3} \oplus_g H, k) = S(P_{m + 4} \oplus_g H, k)$. -/
theorem colorPartitionCount_cycleGraph_add_four_sum [Finite W] (m : ℕ) (H : SimpleGraph W)
    (k : ℕ) :
    (cycleGraph (m + 4) ⊕g H).colorPartitionCount k +
        (cycleGraph (m + 3) ⊕g H).colorPartitionCount k =
      (pathGraph (m + 4) ⊕g H).colorPartitionCount k := by
  have hadj : (cycleGraph (m + 4) ⊕g H).Adj (Sum.inl 0) (Sum.inl (Fin.last (m + 3))) := by
    refine sum_adj_inl.2 ?_
    have h1 := (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ m + 4) (Fin.last (m + 3))).symm
    rwa [(add_one_eq_zero_iff_fin (Fin.last (m + 3))).2 rfl] at h1
  have h := colorPartitionCount_add_mergeVertices_eq_deleteEdges (cycleGraph (m + 4) ⊕g H) hadj k
  rwa [(isoMergeCycleSuccSum m H).colorPartitionCount_eq, deleteEdges_cycleGraph_sum] at h

/-- Subtractive deletion-contraction recurrence for $S(C_n, k)$ when $n \ge 4$:
$S(C_n, k) = S(P_n, k) - S(C_{n - 1}, k)$. -/
theorem colorPartitionCount_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (cycleGraph n).colorPartitionCount k =
      (pathGraph n).colorPartitionCount k - (cycleGraph (n - 1)).colorPartitionCount k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := colorPartitionCount_cycleGraph_add_four_sum m (⊥ : SimpleGraph (Fin 0)) k
  have he : ∀ {a : ℕ}, (cycleGraph a ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g cycleGraph a := fun {a} ↦
    { toFun := Sum.elim id Fin.elim0
      invFun := Sum.inl
      left_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro (x | i) <;> rintro (y | j)
        · rfl
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i }
  have hp : (pathGraph (m + 4) ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g pathGraph (m + 4) :=
    { toFun := Sum.elim id Fin.elim0
      invFun := Sum.inl
      left_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro (x | i) <;> rintro (y | j)
        · rfl
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i }
  rw [he.colorPartitionCount_eq, he.colorPartitionCount_eq, hp.colorPartitionCount_eq] at h
  rw [show m + 4 - 1 = m + 3 by omega]
  omega

/-- Graphical Bell deletion-contraction recurrence for $C_3 \oplus_g H$. -/
theorem graphicalBell_cycleGraph_three_sum [Finite W] (H : SimpleGraph W) :
    (cycleGraph 3 ⊕g H).graphicalBell + (pathGraph 2 ⊕g H).graphicalBell =
      (pathGraph 3 ⊕g H).graphicalBell := by
  have hadj : (cycleGraph 3 ⊕g H).Adj (Sum.inl 0) (Sum.inl (Fin.last 2)) :=
    sum_adj_inl.2 (by decide)
  have h := graphicalBell_add_mergeVertices_eq_deleteEdges (cycleGraph 3 ⊕g H) hadj
  rwa [(isoMergeCycleThreeSum H).graphicalBell_eq, deleteEdges_cycleGraph_sum] at h

/-- Graphical Bell deletion-contraction recurrence for $C_{m + 4} \oplus_g H$. -/
theorem graphicalBell_cycleGraph_add_four_sum [Finite W] (m : ℕ) (H : SimpleGraph W) :
    (cycleGraph (m + 4) ⊕g H).graphicalBell + (cycleGraph (m + 3) ⊕g H).graphicalBell =
      (pathGraph (m + 4) ⊕g H).graphicalBell := by
  have hadj : (cycleGraph (m + 4) ⊕g H).Adj (Sum.inl 0) (Sum.inl (Fin.last (m + 3))) := by
    refine sum_adj_inl.2 ?_
    have h1 := (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ m + 4) (Fin.last (m + 3))).symm
    rwa [(add_one_eq_zero_iff_fin (Fin.last (m + 3))).2 rfl] at h1
  have h := graphicalBell_add_mergeVertices_eq_deleteEdges (cycleGraph (m + 4) ⊕g H) hadj
  rwa [(isoMergeCycleSuccSum m H).graphicalBell_eq, deleteEdges_cycleGraph_sum] at h

/-- Graphical $2$-Bell deletion-contraction recurrence for $C_3 \oplus_g H$. -/
theorem graphicalTwoBell_cycleGraph_three_sum [Finite W] (H : SimpleGraph W) :
    (cycleGraph 3 ⊕g H).graphicalTwoBell + (pathGraph 2 ⊕g H).graphicalTwoBell =
      (pathGraph 3 ⊕g H).graphicalTwoBell := by
  have hadj : (cycleGraph 3 ⊕g H).Adj (Sum.inl 0) (Sum.inl (Fin.last 2)) :=
    sum_adj_inl.2 (by decide)
  have h := graphicalTwoBell_add_mergeVertices_eq_deleteEdges (cycleGraph 3 ⊕g H) hadj
  rwa [(isoMergeCycleThreeSum H).graphicalTwoBell_eq, deleteEdges_cycleGraph_sum] at h

/-- Graphical $2$-Bell deletion-contraction recurrence for $C_{m + 4} \oplus_g H$. -/
theorem graphicalTwoBell_cycleGraph_add_four_sum [Finite W] (m : ℕ) (H : SimpleGraph W) :
    (cycleGraph (m + 4) ⊕g H).graphicalTwoBell + (cycleGraph (m + 3) ⊕g H).graphicalTwoBell =
      (pathGraph (m + 4) ⊕g H).graphicalTwoBell := by
  have hadj : (cycleGraph (m + 4) ⊕g H).Adj (Sum.inl 0) (Sum.inl (Fin.last (m + 3))) := by
    refine sum_adj_inl.2 ?_
    have h1 := (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ m + 4) (Fin.last (m + 3))).symm
    rwa [(add_one_eq_zero_iff_fin (Fin.last (m + 3))).2 rfl] at h1
  have h := graphicalTwoBell_add_mergeVertices_eq_deleteEdges (cycleGraph (m + 4) ⊕g H) hadj
  rwa [(isoMergeCycleSuccSum m H).graphicalTwoBell_eq, deleteEdges_cycleGraph_sum] at h

private lemma alternating_cycle_sum_aux (u F : ℕ → ℤ) (h3 : u 3 = F 3 - F 2)
    (hstep : ∀ m : ℕ, u (m + 4) = F (m + 4) - u (m + 3)) (m : ℕ) :
    u (m + 3) = ∑ j ∈ Finset.Icc 1 (m + 2), (-1 : ℤ) ^ (j + 1) * F (m + 4 - j) := by
  induction m with
  | zero =>
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [zero_add, h3, show 0 + 2 = 2 by omega, hIcc, Finset.sum_pair (by decide)]
    ring
  | succ m ih =>
    have hIco : Finset.Icc 1 (m + 3) = Finset.Ico 1 (m + 4) :=
      Finset.ext fun _ ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [show m + 1 + 3 = m + 4 by omega, hstep m, ih, show m + 1 + 2 = m + 3 by omega,
      show m + 4 + 1 = m + 5 by omega, hIco,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 4)]
    have hshift :
        ∑ j ∈ Finset.Ico 2 (m + 4), (-1 : ℤ) ^ (j + 1) * F (m + 5 - j) =
          - ∑ r ∈ Finset.Icc 1 (m + 2), (-1 : ℤ) ^ (r + 1) * F (m + 4 - r) := by
      have hbij : Finset.Ico 2 (m + 4) = (Finset.Icc 1 (m + 2)).image (· + 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨h2, hx⟩ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨y, ⟨h1, hy⟩, hyx⟩ ↦ hyx ▸ ⟨by omega, by omega⟩⟩
      rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ_injective hab),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show m + 5 - (r + 1) = m + 4 - r by omega, pow_succ]
      ring
    rw [hshift, show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_mul, show m + 5 - 1 = m + 4 by omega]
    ring

/-- Alternating Bell sum for $\mathcal{B}(C_n \oplus_g p K_1)$ ($n \ge 3$):
$\mathcal{B}(C_n \oplus_g p K_1) = \sum_{j=1}^{n - 1} (-1)^{j + 1} \sum_{i=0}^{p}
\binom{p}{i} B_{n + i - j}$. -/
theorem graphicalBell_cycleGraph_sum_bot [Finite W] {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (Nat.card W + 1),
            ((Nat.card W).choose i * (n + i - j).bell : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hP : ∀ k : ℕ, 1 ≤ k →
      ((pathGraph k ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) =
        ∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (k - 1 + i).bell : ℤ) :=
    fun k hk ↦ by
      rw [graphicalBell_pathGraph_sum_bot hk]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + i - 1 = k - 1 + i by omega]
  have h3 : ((cycleGraph 3 ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) =
      (∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (3 - 1 + i).bell : ℤ)) -
      ∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (2 - 1 + i).bell : ℤ) := by
    have hrec := graphicalBell_cycleGraph_three_sum (⊥ : SimpleGraph W)
    have h1 := hP 3 (by omega)
    have h2 := hP 2 (by omega)
    omega
  have hstep : ∀ k : ℕ, ((cycleGraph (k + 4) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) =
      (∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (k + 4 - 1 + i).bell : ℤ)) -
      ((cycleGraph (k + 3) ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ) := fun k ↦ by
    have hrec := graphicalBell_cycleGraph_add_four_sum k (⊥ : SimpleGraph W)
    have hk := hP (k + 4) (by omega)
    omega
  have hmain := alternating_cycle_sum_aux
    (fun k ↦ ((cycleGraph k ⊕g (⊥ : SimpleGraph W)).graphicalBell : ℤ))
    (fun k ↦ ∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (k - 1 + i).bell : ℤ))
    h3 hstep m
  rw [hmain, show m + 3 - 1 = m + 2 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m + 2 := (Finset.mem_Icc.1 hj).2
  have hj_ge : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show m + 4 - j - 1 + i = m + 3 + i - j by omega]

/-- Alternating Bell sum for $\mathcal{T}(C_n \oplus_g p K_1)$ ($n \ge 3$):
$\mathcal{T}(C_n \oplus_g p K_1) = \sum_{j=1}^{n - 1} (-1)^{j + 1} \sum_{i=0}^{p}
\binom{p}{i} B_{n + i - j + 1}$. -/
theorem graphicalTwoBell_cycleGraph_sum_bot [Finite W] {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (Nat.card W + 1),
            ((Nat.card W).choose i * (n + i - j + 1).bell : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hP : ∀ k : ℕ, 1 ≤ k →
      ((pathGraph k ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) =
        ∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (k + i).bell : ℤ) :=
    fun k hk ↦ by
      rw [graphicalTwoBell_pathGraph_sum_bot hk]
      push_cast
      rfl
  have h3 : ((cycleGraph 3 ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) =
      (∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (3 + i).bell : ℤ)) -
      ∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (2 + i).bell : ℤ) := by
    have hrec := graphicalTwoBell_cycleGraph_three_sum (⊥ : SimpleGraph W)
    have h1 := hP 3 (by omega)
    have h2 := hP 2 (by omega)
    omega
  have hstep : ∀ k : ℕ, ((cycleGraph (k + 4) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) =
      (∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (k + 4 + i).bell : ℤ)) -
      ((cycleGraph (k + 3) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ) := fun k ↦ by
    have hrec := graphicalTwoBell_cycleGraph_add_four_sum k (⊥ : SimpleGraph W)
    have hk := hP (k + 4) (by omega)
    omega
  have hmain := alternating_cycle_sum_aux
    (fun k ↦ ((cycleGraph k ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell : ℤ))
    (fun k ↦ ∑ i ∈ Finset.range (Nat.card W + 1), ((Nat.card W).choose i * (k + i).bell : ℤ))
    h3 hstep m
  rw [hmain, show m + 3 - 1 = m + 2 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m + 2 := (Finset.mem_Icc.1 hj).2
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show m + 4 - j + i = m + 3 + i - j + 1 by omega]

/-- Average color count of $C_n \oplus_g p K_1$ ($n \ge 3$). -/
theorem avgColorCount_cycleGraph_sum_bot [Finite W] {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount : ℚ) =
      ((∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (Nat.card W + 1),
            ((Nat.card W).choose i * (n + i - j + 1).bell : ℤ) : ℤ) : ℚ) /
      ((∑ j ∈ Finset.Icc 1 (n - 1),
        (-1 : ℤ) ^ (j + 1) *
          ∑ i ∈ Finset.range (Nat.card W + 1),
            ((Nat.card W).choose i * (n + i - j).bell : ℤ) : ℤ) : ℚ) := by
  rw [avgColorCount_def]
  congr 1
  · exact_mod_cast graphicalTwoBell_cycleGraph_sum_bot (W := W) hn
  · exact_mod_cast graphicalBell_cycleGraph_sum_bot (W := W) hn

end CycleGraphs

end SimpleGraph

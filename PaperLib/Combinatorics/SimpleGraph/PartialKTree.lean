module

public import PaperLib.Combinatorics.SimpleGraph.KTree
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partial `k`-Trees and Edge Bounds

This module defines **partial `k`-trees** (`SimpleGraph.IsPartialKTree`) on finite simple graphs
(`SimpleGraph V`) as spanning subgraphs of `k`-trees, establishes their foundational API
(characterization, downward closure under spanning subgraphs, vertex lower bound, and graph
isomorphism invariance), proves the exact edge-count formula for `k`-trees and upper bound for
partial `k`-trees, and provides concrete positive and negative witnesses.

## Main declarations

* **Definition and foundational API**: `SimpleGraph.IsPartialKTree`,
  `SimpleGraph.isPartialKTree_def`, `SimpleGraph.isPartialKTree_iff`,
  `SimpleGraph.IsKTree.isPartialKTree`, `SimpleGraph.IsPartialKTree.anti`,
  `SimpleGraph.IsPartialKTree.card_ge`, `SimpleGraph.Iso.isPartialKTree_iff`.
* **Edge-count bounds**: `SimpleGraph.IsKTree.card_edgeFinset`,
  `SimpleGraph.IsPartialKTree.card_edgeFinset_le`.
* **Concrete witnesses**: `SimpleGraph.isPartialKTree_bot`,
  `SimpleGraph.not_isPartialKTree_empty`, `SimpleGraph.isPartialKTree_top_fin_four`,
  `SimpleGraph.not_isPartialKTree_top_fin_four`.

## References

* Mehul Bafna, Shaghik Amirian, *Computation of Graph Polynomials via Tree Decomposition:
  Theory, Algorithms, and Python Implementation*, arXiv:2509.16816 (2025) (source licensed under
  CC BY 4.0).
-/

public section

universe u v

namespace SimpleGraph

/-! ### 1. Partial `k`-Trees and Foundational API -/

section IsPartialKTree

/-- A finite simple graph `G` is a **partial `k`-tree** (`SimpleGraph.IsPartialKTree`) if it is a
spanning subgraph of some `k`-tree on the same vertex set. -/
@[expose]
def IsPartialKTree {V : Type u} (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H.IsKTree k ∧ G ≤ H

/-- Definitional expansion of `SimpleGraph.IsPartialKTree`. -/
theorem isPartialKTree_def {V : Type u} (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.IsPartialKTree k = (∃ H : SimpleGraph V, H.IsKTree k ∧ G ≤ H) :=
  rfl

/-- Characterization of `SimpleGraph.IsPartialKTree`. -/
theorem isPartialKTree_iff {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.IsPartialKTree k ↔ ∃ H : SimpleGraph V, H.IsKTree k ∧ G ≤ H :=
  Iff.rfl

/-- Every `k`-tree is a partial `k`-tree. -/
theorem IsKTree.isPartialKTree {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsKTree k) : G.IsPartialKTree k :=
  ⟨G, hG, le_rfl⟩

/-- Any spanning subgraph of a partial `k`-tree is a partial `k`-tree. -/
theorem IsPartialKTree.anti {V : Type u} [Finite V] {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (hle : G₁ ≤ G₂) (h : G₂.IsPartialKTree k) : G₁.IsPartialKTree k := by
  rcases h with ⟨H, hH, hG₂H⟩
  exact ⟨H, hH, hle.trans hG₂H⟩

/-- Every partial `k`-tree has at least `k + 1` vertices. -/
theorem IsPartialKTree.card_ge {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsPartialKTree k) : k + 1 ≤ Nat.card V := by
  rcases h with ⟨H, hH, _⟩
  exact hH.card_ge

private lemma isPartialKTree_of_iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {k : ℕ} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (hG : G.IsPartialKTree k) : G'.IsPartialKTree k := by
  rcases hG with ⟨H, hH, hGH⟩
  let eH : H ≃g H.comap e.symm :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        dsimp
        rw [comap_adj, e.symm_apply_apply, e.symm_apply_apply] }
  refine ⟨H.comap e.symm, eH.isKTree_iff.mp hH, fun u v huv ↦ ?_⟩
  exact hGH (e.symm.map_adj_iff.mpr huv)

/-- Being a partial `k`-tree is invariant under graph isomorphism across arbitrary universes. -/
theorem Iso.isPartialKTree_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {k : ℕ} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.IsPartialKTree k ↔ G'.IsPartialKTree k :=
  ⟨isPartialKTree_of_iso e, isPartialKTree_of_iso e.symm⟩

end IsPartialKTree

/-! ### 2. Edge-Count Bounds -/

section EdgeBounds

/-- Edge-count formula for finite `k`-trees:
`G.edgeFinset.card = k * Fintype.card V - (k + 1).choose 2`. -/
theorem IsKTree.card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsKTree k) :
    G.edgeFinset.card = k * Fintype.card V - (k + 1).choose 2 := by
  have h2 := hG.two_mul_card_edgeFinset
  have hch : 2 * (k + 1).choose 2 = k * (k + 1) := by
    rw [Nat.choose_two_right (k + 1), Nat.add_sub_cancel]
    have hdiv := Nat.div_add_mod ((k + 1) * k) 2
    have hmod : (k + 1) * k % 2 = 0 := by
      rw [Nat.mul_mod, Nat.add_mod]
      have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hk with hk | hk <;> simp [hk]
    have hcomm : (k + 1) * k = k * (k + 1) := by ring
    omega
  have hmul : 2 * k * Fintype.card V = 2 * (k * Fintype.card V) := by ring
  omega

/-- Edge-count upper bound for finite partial `k`-trees:
`G.edgeFinset.card ≤ k * Fintype.card V - (k + 1).choose 2`. -/
theorem IsPartialKTree.card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartialKTree k) :
    G.edgeFinset.card ≤ k * Fintype.card V - (k + 1).choose 2 := by
  rcases hG with ⟨H, hH, hGH⟩
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hsub : G.edgeFinset ⊆ H.edgeFinset := edgeFinset_subset_edgeFinset.mpr hGH
  exact (Finset.card_le_card hsub).trans hH.card_edgeFinset.le

end EdgeBounds

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- The empty graph `⊥` on `Fin (k + 1)` is a partial `k`-tree. -/
theorem isPartialKTree_bot (k : ℕ) :
    (⊥ : SimpleGraph (Fin (k + 1))).IsPartialKTree k :=
  (isKTree_top_of_card (V := Fin (k + 1)) (by simp)).isPartialKTree.anti bot_le

/-- The empty graph `⊥` on `Empty` is not a partial `k`-tree for any `k`. -/
theorem not_isPartialKTree_empty (k : ℕ) :
    ¬ (⊥ : SimpleGraph Empty).IsPartialKTree k := by
  intro h
  have hge := h.card_ge
  rw [Nat.card_eq_fintype_card, Fintype.card_empty] at hge
  omega

/-- The complete graph `⊤` on `Fin 4` is a partial `3`-tree. -/
theorem isPartialKTree_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsPartialKTree 3 :=
  isKTree_three_top_fin_four.isPartialKTree

/-- The complete graph `⊤` on `Fin 4` is not a partial `2`-tree. -/
theorem not_isPartialKTree_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsPartialKTree 2 := by
  intro h
  have hle := h.card_edgeFinset_le
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hle
  norm_num [Nat.choose_two_right] at hle

end Witnesses

end SimpleGraph

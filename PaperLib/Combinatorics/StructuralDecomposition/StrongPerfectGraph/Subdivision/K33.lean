/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.TypeStar

/-!
# The graph `K₃,₃`

This file shows that `K₃,₃` is 3-connected, that each of its vertices has three neighbours, and that
it is not isomorphic to `K₄`.

## Main results

* `isVertexConnected_completeBipartiteGraph`: a complete bipartite graph with at least `k` vertices
  on each side is `k`-connected
* `k33_three_connected`: `K₃,₃` is 3-connected
* `ncard_neighborSet_k33`: every vertex of `K₃,₃` has three neighbours
* `not_nonempty_iso_top_four_of_iso_k33`: `K₃,₃` is not isomorphic to `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Every vertex of `K₃,₃` has exactly three neighbours. -/
theorem ncard_neighborSet_k33 (x : Fin 3 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet x).ncard = 3 := by
  rcases x with i | i
  · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inl i) =
        Set.range Sum.inr := by
      ext y
      cases y <;> simp
    rw [h, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inr i) =
        Set.range Sum.inl := by
      ext y
      cases y <;> simp
    rw [h, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- A graph isomorphic to `K₃,₃` is not isomorphic to `K₄`, since it has six vertices. -/
theorem not_nonempty_iso_top_four_of_iso_k33 {U : Type*} {J : SimpleGraph U}
    (h : Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    ¬ Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  rintro ⟨e⟩
  simpa using Fintype.card_congr (e.symm.trans h.some).toEquiv

/-- Let `k` be positive. If both sides of a complete bipartite graph have at least `k` vertices,
then the graph is `k`-connected. After deleting fewer than `k` vertices each side still has a vertex
left, and every other vertex is joined to one of these two by an edge. -/
theorem isVertexConnected_completeBipartiteGraph {α β : Type*} {k : ℕ} (hk : 1 ≤ k)
    (hα : k ≤ ENat.card α) (hβ : k ≤ ENat.card β) :
    (completeBipartiteGraph α β).IsVertexConnected k := by
  refine SimpleGraph.isVertexConnected_iff.mpr ⟨?_, fun S hS => ?_⟩
  · rw [ENat.card_sum]
    exact (add_le_add_right (by exact_mod_cast hk) _).trans (add_le_add hα hβ)
  have left_over : ∀ {T : Set (α ⊕ β)}, k ≤ T.encard → ∃ x ∈ T, x ∉ S := by
    intro T hT
    by_contra! h
    exact absurd ((hT.trans (Set.encard_le_encard h)).trans_lt hS) (lt_irrefl _)
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := left_over (T := Set.range Sum.inl) (by
    rwa [← Set.image_univ, Sum.inl_injective.encard_image, Set.encard_univ])
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := left_over (T := Set.range Sum.inr) (by
    rwa [← Set.image_univ, Sum.inr_injective.encard_image, Set.encard_univ])
  have key : ∀ x : ↥(Sᶜ), ((completeBipartiteGraph α β).induce Sᶜ).Reachable x ⟨.inr j, hj⟩ := by
    rintro ⟨a | b, h⟩
    · exact SimpleGraph.Adj.reachable (by simp)
    · exact (SimpleGraph.Adj.reachable
        (by simp : (SimpleGraph.induce Sᶜ _).Adj _ ⟨.inl i, hi⟩)).trans
          (SimpleGraph.Adj.reachable (by simp))
  exact fun x y => (key x).trans (key y).symm

/-- `K₃,₃` is 3-connected. -/
theorem k33_three_connected :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexConnected 3 :=
  isVertexConnected_completeBipartiteGraph (by norm_num) (by simp) (by simp)

end PaperLib.PerfectGraph

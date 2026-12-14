/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.TypeStar

/-!
# A spanning `K₃,₃` subgraph

If a bipartite graph has a subgraph isomorphic to `K₃,₃` that contains every vertex, then the graph
is `K₃,₃`. An extra edge would join two vertices on one side of `K₃,₃`, which have a common
neighbour on the other side, and this gives a triangle. This file proves this.

## Main results

* `iso_k33_of_spanning`: the graph is `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Two vertices of `K₃,₃` that are non-adjacent lie on the same side, and therefore have a
common neighbour on the other side. -/
private theorem exists_common_nbr (a b : Fin 3 ⊕ Fin 3)
    (h : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b) :
    ∃ z, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a z ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj b z := by
  cases a with
  | inl i =>
      cases b with
      | inl j =>
          exact ⟨Sum.inr 0, by simp [_root_.completeBipartiteGraph_adj],
            by simp [_root_.completeBipartiteGraph_adj]⟩
      | inr j => exact absurd (by simp [_root_.completeBipartiteGraph_adj]) h
  | inr i =>
      cases b with
      | inl j => exact absurd (by simp [_root_.completeBipartiteGraph_adj]) h
      | inr j =>
          exact ⟨Sum.inl 0, by simp [_root_.completeBipartiteGraph_adj],
            by simp [_root_.completeBipartiteGraph_adj]⟩

/-- A bipartite graph has no triangle. -/
private theorem no_triangle {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite) {x y z : W}
    (h1 : H.Adj x y) (h2 : H.Adj x z) (h3 : H.Adj y z) : False := by
  obtain ⟨col⟩ := hbip
  have v1 := (col x).isLt
  have v2 := (col y).isLt
  have v3 := (col z).isLt
  have n1 : ((col x : ℕ)) ≠ ((col y : ℕ)) := fun h => col.valid h1 (Fin.val_injective h)
  have n2 : ((col x : ℕ)) ≠ ((col z : ℕ)) := fun h => col.valid h2 (Fin.val_injective h)
  have n3 : ((col y : ℕ)) ≠ ((col z : ℕ)) := fun h => col.valid h3 (Fin.val_injective h)
  omega

/-- If `H` is bipartite and has a subgraph with all vertices of `H` that is isomorphic to `K₃,₃`,
then `H` is isomorphic to `K₃,₃`. -/
theorem iso_k33_of_spanning {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite)
    (J : H.Subgraph)
    (hJ : Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (hverts : J.verts = Set.univ) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨φ⟩ := hJ
  -- `H` has no edge beyond those of `J`.
  have hfull : ∀ x y : ↥J.verts, H.Adj ↑x ↑y → J.coe.Adj x y := by
    intro x y hxy
    by_contra hnadj
    have hφ : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (φ x) (φ y) := by
      rw [φ.map_adj_iff]; exact hnadj
    obtain ⟨z, hz1, hz2⟩ := exists_common_nbr (φ x) (φ y) hφ
    have hxz : J.coe.Adj x (φ.symm z) := by rw [← φ.map_adj_iff]; simpa using hz1
    have hyz : J.coe.Adj y (φ.symm z) := by rw [← φ.map_adj_iff]; simpa using hz2
    exact no_triangle hbip hxy (J.adj_sub hxz) (J.adj_sub hyz)
  -- and it has all of `J`'s vertices, so the inclusion is an isomorphism.
  have einc : H ≃g J.coe := by
    refine ⟨⟨fun w => ⟨w, by rw [hverts]; trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro a b
    exact ⟨fun h => J.adj_sub h, fun h => hfull _ _ h⟩
  exact ⟨einc.trans φ⟩

end PaperLib.PerfectGraph

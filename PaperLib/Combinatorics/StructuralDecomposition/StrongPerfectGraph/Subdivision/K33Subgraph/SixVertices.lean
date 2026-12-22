/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Tactic.TypeStar

/-!
# A `K₃,₃` subgraph as six vertices

This file gives two tools for working with a subgraph `J` of `H` isomorphic to `K₃,₃`. The first
reads a subgraph of a smaller graph as a subgraph of a larger one. The second names the six vertices
of `J`: three vertices `a i` and three vertices `b j`, all distinct, with every `a i` adjacent to
every `b j`.

## Main definitions

* `transferSubgraph`: a subgraph of a smaller graph seen in a larger one

## Main results

* `exists_k33_vertices`: the six vertices of a `K₃,₃` subgraph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-! ### Reading a subgraph of `D` as a subgraph of `H` -/

/-- If `D ≤ H`, then a subgraph of `D` is also a subgraph of `H`, with the same vertices and edges.
-/
private def transferSubgraph {D H : SimpleGraph W} (hle : D ≤ H) (S : D.Subgraph) : H.Subgraph where
  verts := S.verts
  Adj := S.Adj
  adj_sub := fun h => hle (S.adj_sub h)
  edge_vert := fun h => S.edge_vert h
  symm := S.symm

/-- The moved subgraph has the same vertex set. -/
private theorem transferSubgraph_verts {D H : SimpleGraph W} (hle : D ≤ H) (S : D.Subgraph) :
    (transferSubgraph hle S).verts = S.verts := rfl

/-- The moved subgraph has the same edges. -/
private theorem transferSubgraph_adj {D H : SimpleGraph W} (hle : D ≤ H) (S : D.Subgraph)
    (x y : W) : (transferSubgraph hle S).Adj x y ↔ S.Adj x y := Iff.rfl

/-- The transferred subgraph has the same coerced graph, so properties of `S.coe` transport
directly. -/
private theorem transferSubgraph_coe {D H : SimpleGraph W} (hle : D ≤ H) (S : D.Subgraph) :
    (transferSubgraph hle S).coe = S.coe := rfl

/-! ### Naming the six vertices of a `K₃,₃` subgraph -/

/-- A subgraph `J` of `H` isomorphic to `K₃,₃` has six distinct vertices `a 0, a 1, a 2, b 0, b 1, b
2`, with every `a i` adjacent in `H` to every `b j`, and these are all the vertices of `J`. -/
theorem exists_k33_vertices {H : SimpleGraph W} (J : H.Subgraph)
    (hJ : Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    ∃ a b : Fin 3 → W,
      (∀ i, a i ∈ J.verts) ∧ (∀ j, b j ∈ J.verts) ∧
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ i j, H.Adj (a i) (b j)) ∧
      (∀ w ∈ J.verts, (∃ i, w = a i) ∨ (∃ j, w = b j)) := by
  obtain ⟨φ⟩ := hJ
  have hinj : Function.Injective (fun s : Fin 3 ⊕ Fin 3 => ((φ.symm s : ↥J.verts) : W)) := by
    intro s t hst
    exact EquivLike.injective φ.symm (Subtype.val_injective hst)
  refine ⟨fun i => ((φ.symm (Sum.inl i) : ↥J.verts) : W),
    fun j => ((φ.symm (Sum.inr j) : ↥J.verts) : W), fun i => (φ.symm (Sum.inl i)).property,
    fun j => (φ.symm (Sum.inr j)).property, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact Sum.inl_injective (hinj h)
  · intro i j h
    exact Sum.inr_injective (hinj h)
  · intro i j h
    exact Sum.inl_ne_inr (hinj h)
  · intro i j
    have hK : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) := by
      simp [_root_.completeBipartiteGraph_adj]
    have h : J.coe.Adj (φ.symm (Sum.inl i)) (φ.symm (Sum.inr j)) :=
      φ.symm.map_adj_iff.mpr hK
    exact J.adj_sub h
  · intro w hw
    have hback : ((φ.symm (φ ⟨w, hw⟩) : ↥J.verts) : W) = w := by
      rw [φ.symm_apply_apply]
    cases hcase : φ ⟨w, hw⟩ with
    | inl i =>
        refine Or.inl ⟨i, ?_⟩
        rw [← hback, hcase]
    | inr j =>
        refine Or.inr ⟨j, ?_⟩
        rw [← hback, hcase]

end PaperLib.PerfectGraph

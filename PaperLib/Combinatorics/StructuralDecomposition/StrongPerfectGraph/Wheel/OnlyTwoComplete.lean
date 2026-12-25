/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheelParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import Mathlib.Tactic.TypeStar

/-!
# Only two complete vertices on a hole

Let `G` be a Berge graph with no odd wheel, let `Y` be a nonempty anticonnected set, and let `C` be
a hole of length at least six that is disjoint from `Y`. Let `u` and `v` be adjacent `Y`-complete
vertices of `C` whose other neighbours on `C` are not `Y`-complete. This file shows that `u` and `v`
are the only `Y`-complete vertices of `C`. Otherwise `C` has an even number of `Y`-complete edges.
The path of `C` from the vertex before `u` to the vertex after `v` has exactly one such edge, so its
two ends have opposite wheel parity. They are not `Y`-complete, so `(C, Y)` would be an odd wheel.

## Main results

* `only_two_complete`: `u` and `v` are the only complete vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge with no odd wheel, let `Y` be anticonnected, and let `C` be a hole off `Y` of
length at least six. Let `u` and `v` be adjacent `Y`-complete vertices of `C` such that no other
neighbour of `u` or `v` on `C` is `Y`-complete. Then `u` and `v` are the only `Y`-complete vertices
of `C`. -/
theorem only_two_complete [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    (hno : ¬ ∃ (C' : List V) (Y' : Set V), IsOddWheel G C' Y')
    {C : List V} {Y : Set V} (hC : IsHoleList G C) (h6 : 6 ≤ C.length)
    (hYanti : AnticonnectedSet G Y) (hCY : ∀ w ∈ C, w ∉ Y)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (huv : G.Adj u v)
    (hcu : VertexComplete G u Y) (hcv : VertexComplete G v Y)
    (hnbr : ∀ w ∈ C, (G.Adj w u ∨ G.Adj w v) → VertexComplete G w Y → w = u ∨ w = v) :
    ∀ w ∈ C, VertexComplete G w Y → w = u ∨ w = v := by
  intro w hw hcw
  by_contra! hne
  have hwu : ¬ G.Adj w u := fun h => (hnbr w hw (Or.inl h) hcw).elim hne.1 hne.2
  have heven := even_completeEdges_of_not_adj hBerge hYanti hC ⟨hw, hcw⟩ ⟨hu, hcu⟩ hne.1 hwu
  -- walk along the hole from the vertex `a` before `u` to the vertex `b` after `v`
  have huvC : ∀ x ∈ [u, v], x ∈ C := by simp [hu, hv]
  obtain ⟨a, ha, haP⟩ := hC.exists_isPathList_cons (isPathFrom_pair huv).isPathList huvC
    (by simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]; omega)
  have haC : ∀ x ∈ [a, u, v], x ∈ C := List.forall_mem_cons.mpr ⟨ha, huvC⟩
  obtain ⟨b, hb, hP⟩ := hC.exists_isPathList_concat haP haC (by grind)
  have hau : G.Adj a u := hP.adj_succ (i := 0) (by simp)
  have hvb : G.Adj v b := hP.adj_succ (i := 2) (by simp)
  have hnd := hP.nodup
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hnd
  obtain ⟨⟨hau', hav', -⟩, ⟨-, hub'⟩, hvb', -⟩ := hnd
  have haY : ¬ VertexComplete G a Y := fun h =>
    (hnbr a ha (Or.inl hau) h).elim hau' hav'
  have hbY : ¬ VertexComplete G b Y := fun h =>
    (hnbr b hb (Or.inr hvb.symm) h).elim (Ne.symm hub') (Ne.symm hvb')
  -- `uv` is the only complete edge of this path, so `a` and `b` have opposite wheel parity
  refine hno ⟨C, Y, hC.isOddWheel_of_opposite h6 hYanti hCY heven
    ((hC.oppositeWheelParity_iff_odd heven ⟨hP, rfl, rfl⟩
      (List.forall_mem_append.mpr ⟨haC, by simpa using hb⟩)).mpr ?_) haY hbY⟩
  have : listCompleteEdges G Y ([a, u, v] ++ [b]) = {s(u, v)} := by
    refine (listCompleteEdges_subset_singleton fun x hx hxY => ?_).antisymm
      (Set.singleton_subset_iff.mpr ⟨u, by simp, v, by simp, rfl, huv, hcu, hcv⟩)
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | h | h | rfl
    exacts [(haY hxY).elim, Or.inl h, Or.inr h, (hbY hxY).elim]
  rw [this, Set.ncard_singleton]
  decide

end PaperLib.PerfectGraph

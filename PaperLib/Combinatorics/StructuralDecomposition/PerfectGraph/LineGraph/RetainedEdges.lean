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
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Induced subgraphs of line graphs

Let `X` be a set of edges of `H`. The line graph of `H` restricted to `X` is the line graph of the
spanning subgraph of `H` that keeps exactly the edges in `X`. This file defines that subgraph and
proves the isomorphism. The subgraph is bipartite when `H` is, so induced subgraphs of line graphs
of bipartite graphs are again of this kind.

## Main definitions

* `retainedEdgeGraph`: the subgraph keeping the edges in `X`

## Main results

* `exists_iso_induce_lineGraph_retainedEdgeGraph`: the isomorphism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The spanning graph obtained by retaining exactly the `H`-edges selected by `X`. -/
def retainedEdgeGraph {W : Type*} (H : SimpleGraph W) (X : Set H.edgeSet) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (⟨e, he⟩ : H.edgeSet) ∈ X}

/-- For a set `X` of edges of `H`, the graph `retainedEdgeGraph H X` is a subgraph of `H`, and there
is an isomorphism from the line graph of `H` restricted to `X` to the line graph of
`retainedEdgeGraph H X` that keeps each edge. If `H` is bipartite, so is `retainedEdgeGraph H X`. -/
theorem exists_iso_induce_lineGraph_retainedEdgeGraph
    {W : Type*} [Finite W]
    (H : SimpleGraph W) (X : Set H.edgeSet) :
    retainedEdgeGraph H X ≤ H ∧
      ∃ φ : (H.lineGraph).induce X ≃g (retainedEdgeGraph H X).lineGraph,
        (∀ e : X, (φ e).val = e.val.val) ∧
          (H.IsBipartite → (retainedEdgeGraph H X).IsBipartite) := by
  classical
  have := Fintype.ofFinite W
  let S : Set (Sym2 W) :=
    {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (⟨e, he⟩ : H.edgeSet) ∈ X}
  have hret : retainedEdgeGraph H X = SimpleGraph.fromEdgeSet S := rfl
  have hmem (e : Sym2 W) :
      e ∈ (retainedEdgeGraph H X).edgeSet ↔
        ∃ he : e ∈ H.edgeSet, (⟨e, he⟩ : H.edgeSet) ∈ X := by
    rw [hret, SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · exact fun he => he.1
    · intro h
      obtain ⟨he, _⟩ := h
      refine ⟨⟨he, by assumption⟩, ?_⟩
      simpa only [Sym2.mem_diagSet] using H.not_isDiag_of_mem_edgeSet he
  have hle : retainedEdgeGraph H X ≤ H := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet]
    intro e he
    exact (hmem e).mp he |>.choose
  let toRetained : X → (retainedEdgeGraph H X).edgeSet := fun e =>
    ⟨e.val.val, (hmem e.val.val).mpr ⟨e.val.property, e.property⟩⟩
  let fromRetained : (retainedEdgeGraph H X).edgeSet → X := fun e =>
    ⟨⟨e.val, ((hmem e.val).mp e.property).choose⟩,
      ((hmem e.val).mp e.property).choose_spec⟩
  let φ : (H.lineGraph).induce X ≃g (retainedEdgeGraph H X).lineGraph :=
    { toFun := toRetained
      invFun := fromRetained
      left_inv := by
        intro e
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro e
        apply Subtype.ext
        rfl
      map_rel_iff' := by
        intro e f
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun hef => h1 ?_, h2⟩
          exact Subtype.ext (congrArg (fun z : H.edgeSet => (z : Sym2 W)) hef)
        · rintro ⟨h1, h2⟩
          refine ⟨fun hef => h1 ?_, h2⟩
          exact Subtype.ext (congrArg (fun z : (retainedEdgeGraph H X).edgeSet =>
            (z : Sym2 W)) hef) }
  refine ⟨hle, φ, ?_, fun h => SimpleGraph.Colorable.mono_left hle h⟩
  intro e
  rfl

end PaperLib.PerfectGraph

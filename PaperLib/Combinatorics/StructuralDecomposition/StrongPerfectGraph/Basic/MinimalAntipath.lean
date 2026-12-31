/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Order.Preorder.Finite

/-!
# A minimal anticonnected set is an antipath

Let `R` be a set of edges `ab` of `G`, and let `Y` be an anticonnected set such that for some edge
of `R` neither end is complete to `Y`. This file shows that a minimal such set is the vertex set of
an antipath.

## Main results

* `exists_minimal_antipath`: an antipath with its vertices in `Y` that has the same property

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `R` be a relation between adjacent vertices of `G`, and let `Y` be an anticonnected set such
that for some pair of `R` neither vertex is `Y`-complete. Then some antipath `Q` in `Y` has the same
property, but loses it when its first or its last vertex is removed. -/
theorem exists_minimal_antipath {V : Type*} [Finite V] {G : SimpleGraph V} {R : V → V → Prop}
    (hR : ∀ a b, R a b → G.Adj a b) {Y : Set V} (hY : AnticonnectedSet G Y)
    (h : ∃ a b, R a b ∧ ¬ VertexComplete G a Y ∧ ¬ VertexComplete G b Y) :
    ∃ Q y₁ y₂, IsAntipathFrom G Q y₁ y₂ ∧ {y | y ∈ Q} ⊆ Y ∧
      (∃ a b, R a b ∧ ¬ VertexComplete G a {y | y ∈ Q} ∧ ¬ VertexComplete G b {y | y ∈ Q}) ∧
      ∀ z, z = y₁ ∨ z = y₂ → ∀ a b, R a b →
        VertexComplete G a ({y | y ∈ Q} \ {z}) ∨ VertexComplete G b ({y | y ∈ Q} \ {z}) := by
  obtain ⟨Z, ⟨hZY, hZ, a, b, hab, ha, hb⟩, hmin⟩ := (Set.toFinite {Z : Set V | Z ⊆ Y ∧
    AnticonnectedSet G Z ∧ ∃ a b, R a b ∧ ¬ VertexComplete G a Z ∧
      ¬ VertexComplete G b Z}).exists_minimal ⟨Y, subset_rfl, hY, h⟩
  obtain ⟨q, hq, hqZ⟩ := hZ.exists_antipath_interior_in ha hb
  have h3 := hq.three_le_length_of_adj (hR a b hab)
  have hQ := hq.isPathList.isPathFrom_interior h3
  have hQa := List.mem_of_mem_head? hQ.head?_eq
  have hQb := List.mem_of_mem_getLast? hQ.getLast?_eq
  have hbad : ∃ a b, R a b ∧ ¬ VertexComplete G a {y | y ∈ interior q} ∧
      ¬ VertexComplete G b {y | y ∈ interior q} := ⟨a, b, hab,
    fun hc => ((hq.adj_head_interior_iff h3 hQa).mpr rfl).2 (hc _ hQa),
    fun hc => ((hq.adj_last_interior_iff h3 hQb).mpr rfl).2 (hc _ hQb)⟩
  have hsub : {y | y ∈ interior q} ⊆ Z := hqZ
  have hZq : Z ⊆ {y | y ∈ interior q} :=
    hmin ⟨hsub.trans hZY, IsAntipathList.anticonnectedSet_setOf_mem hQ.isPathList, hbad⟩ hsub
  refine ⟨interior q, _, _, hQ, hsub.trans hZY, hbad, fun z hz a b hab => ?_⟩
  by_contra! hc
  have hzQ : z ∈ interior q := by rcases hz with rfl | rfl <;> assumption
  refine (hmin ⟨Set.sdiff_subset.trans (hsub.trans hZY), ?_, a, b, hab, hc⟩
    (Set.sdiff_subset.trans hsub) (hsub hzQ)).2 rfl
  rcases hz with rfl | rfl
  exacts [hQ.connectedSet_sdiff_first, hQ.connectedSet_sdiff_last]

end PaperLib.PerfectGraph

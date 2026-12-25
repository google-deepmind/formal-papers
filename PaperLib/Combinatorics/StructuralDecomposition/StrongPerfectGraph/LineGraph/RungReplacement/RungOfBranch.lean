/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdgeAt
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# The rung of a branch

Let a choice of rungs in a `J`-strip system form a line graph `L(H)`, where `J` is 3-connected. This
file shows that every branch of `H` is sent onto a rung, with the ends of the branch in the given
order.

## Main results

* `exists_rung_of_branch`: the rung of a branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Let `q` be a branch of `H` from `a` to `b`. Then for some edge `uv` of `J`, the
edges of `q` are sent onto the vertices of the rung `R u v`, and the edges at `a` and at `b` are the
edges that `φ` sends into `N u` and into `N v`. -/
theorem exists_rung_of_branch {V U W : Type*} [Finite U] [Finite W] {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} {R : U → U → List V}
    {H : SimpleGraph W} (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (rungUnion J R)) {q : List W} {a b : W} (hq : IsBranch H q)
    (hqab : IsTrackFrom H q a b) :
    ∃ u v : U, J.Adj u v ∧ (∀ e : H.edgeSet, a ∈ (e : Sym2 W) ↔ (φ e : V) ∈ N u) ∧
      (∀ e : H.edgeSet, b ∈ (e : Sym2 W) ↔ (φ e : V) ∈ N v) ∧
      edgeImage φ (trackEdges q) = {x : V | x ∈ R u v} ∧
      pathLength q = pathLength (R u v) + 1 := by
  obtain ⟨ι, B, hB⟩ := exists_branch_dictionary hJ hSN hForms φ
  obtain ⟨u, v, huv, hqB⟩ := hB.exists_trackEdges_eq q hq
  have htrack := hB.isTrackFrom huv
  -- the ends of the branch of `R u v` are branch-vertices on `q`, so they are the ends of `q`
  have hend : ∀ w e, e ∈ trackEdges (B u v) → ι w ∈ e → ι w = a ∨ ι w = b := fun w e he hw =>
    hqab.eq_or_eq_of_notMem_interior (ends_mem_of_mem_trackEdges (hqB ▸ he) hw)
      fun hint => hq.notMem_branchVertices _ hint (hB.mem_branchVertices w)
  have h2 := CyclicallyThreeConnected.two_le_length_of_isBranch
    (hForms.isAppearance.isBipartiteSubdivision.1.cyclicallyThreeConnected hJ) (hB.isBranch huv)
  have hu := hend u _ (firstTrackEdge_mem_trackEdges h2) (htrack.mem_firstTrackEdge h2)
  have hv := hend v _ (lastTrackEdge_mem_trackEdges h2) (htrack.mem_lastTrackEdge h2)
  have hne : ι u ≠ ι v := fun h => huv.ne (hB.injective h)
  have himage := hB.edgeImage_eq huv
  have hlen' : pathLength q = pathLength (R u v) + 1 := by
    rw [← hB.pathLength_eq huv, ← ncard_trackEdges q hqab.nodup,
      ← ncard_trackEdges _ htrack.nodup, hqB]
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact absurd (hu.trans hv.symm) hne
  · subst hu hv
    exact ⟨u, v, huv, hB.mem_iff u, hB.mem_iff v, hqB ▸ himage, hlen'⟩
  · subst hu hv
    have hrev := (rungChoice_of_formsLineGraph hJ hSN hForms).reverse u v huv
    refine ⟨v, u, huv.symm, hB.mem_iff v, hB.mem_iff u,
      hqB ▸ himage.trans (Set.ext fun x => ?_), ?_⟩
    · rw [hrev, Set.mem_ofPred_eq, Set.mem_ofPred_eq, List.mem_reverse]
    · rw [hrev, pathLength_reverse, hlen']
  · exact absurd (hu.trans hv.symm) hne

end PaperLib.PerfectGraph

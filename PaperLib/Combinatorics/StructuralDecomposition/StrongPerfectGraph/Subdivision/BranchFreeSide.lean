/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# A side with no branch-vertex lies in a branch

This file shows that, after deleting at most two vertices of a cyclically 3-connected graph, a
nonempty closed side containing no branch-vertex lies in a single branch. A vertex of the side is an
internal vertex of some track. It cannot reach the ends of the track after the deletion, so both
deleted vertices lie on this track, on different sides of the vertex.

## Main results

* `branchless_side_contained`: a side with no branch-vertex lies in one branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Any edge of `H` whose endpoints lie in a subset contained in a subdividing track `T a b` belongs
to `trackEdges (T a b)`. -/
private theorem edges_subset_trackEdges_of_subset
    {U : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
    (hSdata : IsSubdivisionWith J H ι T) {a b : U} (hab : J.Adj a b)
    {M : Set W} (hVsub : M ⊆ {w : W | w ∈ T a b}) :
    {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ M} ⊆ trackEdges (T a b) := by
  rintro e ⟨heH, heEnds⟩
  obtain ⟨c, d, hcd, m, hm, rfl⟩ := hSdata.mem_edgeSet_iff.mp heH
  rw [hSdata.toSubdivWitness.trackEdges_eq_of_sym2_eq hcd
    (hSdata.toSubdivWitness.same_original_edge_of_two_common hcd hab
      ((hSdata.track c d hcd).adj m hm).ne (List.getElem_mem _) (List.getElem_mem _)
      (hVsub (heEnds _ (Sym2.mem_mk_left _ _))) (hVsub (heEnds _ (Sym2.mem_mk_right _ _))))]
  exact ⟨m, hm, rfl⟩

/-- Let `H` be cyclically 3-connected, and let `S` have at most two vertices. Let `E` be a nonempty
set of vertices outside `S` that contains every neighbour outside `S` of its vertices, and suppose
that `E` has no branch-vertex. Then some branch contains all vertices of `E` and `S` and all edges
between them. -/
theorem branchless_side_contained [Finite W]
    (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    (S E : Set W) (hScard : S.ncard ≤ 2)
    (hEne : E.Nonempty) (hES : E ⊆ Sᶜ)
    (hEcl : ∀ e ∈ E, ∀ w ∈ Sᶜ, H.Adj e w → w ∈ E)
    (hEnb : ∀ e ∈ E, e ∉ branchVertices H) :
    ∃ q : List W, IsBranch H q ∧ E ∪ S ⊆ {v : W | v ∈ q} ∧
      {e ∈ H.edgeSet | ∀ w ∈ e, w ∈ E ∪ S} ⊆ trackEdges q := by
  obtain ⟨n, J, hJ, ι, T, hSdata⟩ := hc3
  -- every vertex of `E` is on a track that contains `S`, and `S` has two vertices
  have hkey : ∀ w ∈ E, ∃ c d, J.Adj c d ∧ w ∈ T c d ∧ S ⊆ {t | t ∈ T c d} ∧
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
    intro w hw
    rcases hSdata.cover w with ⟨c, rfl⟩ | ⟨c, d, hcd, hint⟩
    · exact absurd (branch_eq_range hJ hSdata ▸ ⟨c, rfl⟩) (hEnb _ hw)
    -- with at most one vertex of `S` on its track, `w` would reach an end of the track
    have hns : ¬ {t | t ∈ T c d ∧ t ∉ Sᶜ}.Subsingleton := fun hsub => by
      rcases (hSdata.track c d hcd).reachableIn_or_reachableIn hsub (interior_subset hint) (hES hw)
        with h | h <;>
      exact hEnb _ (h.mem_of_closed hEcl hw) (branch_eq_range hJ hSdata ▸ ⟨_, rfl⟩)
    obtain ⟨x, ⟨hxT, hxS⟩, y, ⟨hyT, hyS⟩, hxy⟩ := Set.not_subsingleton_iff.mp hns
    have hxS := not_not.mp hxS
    have hyS := not_not.mp hyS
    refine ⟨c, d, hcd, interior_subset hint, ?_, x, hxS, y, hyS, hxy⟩
    rw [← Set.eq_of_subset_of_ncard_le (Set.pair_subset hxS hyS) (by rwa [Set.ncard_pair hxy])]
    exact Set.pair_subset hxT hyT
  obtain ⟨z, hz⟩ := hEne
  obtain ⟨a, b, hab, -, hS, x, hx, y, hy, hxy⟩ := hkey z hz
  -- two tracks that both contain `S` belong to the same edge
  have hVsub : E ∪ S ⊆ {w : W | w ∈ T a b} := by
    refine Set.union_subset (fun w hw => ?_) hS
    obtain ⟨c, d, hcd, hwT, hS', -⟩ := hkey w hw
    exact hSdata.toSubdivWitness.mem_track_of_sym2_eq hcd
      (hSdata.toSubdivWitness.same_original_edge_of_two_common hcd hab hxy (hS' hx) (hS' hy) (hS hx)
      (hS hy)) hwT
  exact ⟨T a b, isBranch_of_isSubdivisionWith hJ.three_le_ncard_neighborSet hSdata hab, hVsub,
    edges_subset_trackEdges_of_subset hSdata hab hVsub⟩

end PaperLib.PerfectGraph

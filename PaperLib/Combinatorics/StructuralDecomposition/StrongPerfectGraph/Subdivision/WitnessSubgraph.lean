/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TopologicalMinor
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# The subgraph spanned by the tracks of a subdivision

A branch map and tracks that place a subdivision of `J` inside `H` need not use every vertex and
every edge of `H`. The vertices and edges they use form a subgraph of `H`, and this subgraph is a
subdivision of `J`. It follows that `J` is a topological minor of `H` exactly when some subgraph of
`H` is a subdivision of `J`.

## Main definitions

* `SubdivWitness.subgraph`: the subgraph of the branch-vertices and tracks

## Main results

* `SubdivWitness.exists_isSubdivisionWith_subgraph`: this subgraph is a subdivision of `J` with the
  same branch map and tracks
* `SubdivWitness.isSubdivision_subgraph`: this subgraph is a subdivision of `J`
* `isTopologicalMinor_iff_exists_subgraph_isSubdivision`: topological minors are the graphs with a
  subdivision among the subgraphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- The subgraph of `H` formed by the vertices `ι u`, the vertices of the tracks and the edges of
the tracks. -/
@[expose] def SubdivWitness.subgraph (hS : SubdivWitness J H ι T) : H.Subgraph where
  verts := {w | (∃ u, w = ι u) ∨ ∃ u v, J.Adj u v ∧ w ∈ T u v}
  Adj x y := ∃ u v, J.Adj u v ∧ s(x, y) ∈ trackEdges (T u v)
  adj_sub := by
    rintro x y ⟨u, v, huv, i, hi, heq⟩
    rw [← SimpleGraph.mem_edgeSet, heq]
    exact (hS.track u v huv).adj i hi
  edge_vert := by
    rintro x y ⟨u, v, huv, i, hi, heq⟩
    refine Or.inr ⟨u, v, huv, ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact List.getElem_mem _
  symm.symm x y := fun ⟨u, v, huv, he⟩ => ⟨u, v, huv, by rwa [Sym2.eq_swap]⟩

/-- The subgraph spanned by the branch-vertices and the tracks is a subdivision of `J`. Its branch
map is `ι`, and its tracks are the lists `T u v`, read inside the subgraph. -/
theorem SubdivWitness.exists_isSubdivisionWith_subgraph (hS : SubdivWitness J H ι T) :
    ∃ P : U → U → List hS.subgraph.verts, (∀ u v, J.Adj u v → (P u v).map Subtype.val = T u v) ∧
      IsSubdivisionWith J hS.subgraph.coe (fun u => ⟨ι u, Or.inl ⟨u, rfl⟩⟩) P := by
  -- read each track inside the subgraph
  have hlift : ∀ u v, J.Adj u v → ∃ q : List hS.subgraph.verts, q.map Subtype.val = T u v :=
    fun u v huv => CanLift.prf (T u v) fun w hw => Or.inr ⟨u, v, huv, hw⟩
  choose! P hP using hlift
  have hmem : ∀ {u v}, J.Adj u v → ∀ {w : hS.subgraph.verts}, w ∈ P u v ↔ (w : W) ∈ T u v :=
    fun {u v} huv w => by
      rw [← hP u v huv, List.mem_map_of_injective Subtype.val_injective]
  have hint : ∀ {u v}, J.Adj u v → ∀ {w : hS.subgraph.verts},
      w ∈ interior (P u v) ↔ (w : W) ∈ interior (T u v) := fun {u v} huv w => by
    rw [← hP u v huv, interior_map, List.mem_map_of_injective Subtype.val_injective]
  refine ⟨P, hP, SubdivWitness.isSubdivisionWith ⟨fun u v h => hS.inj (congrArg Subtype.val h),
    fun u v huv => ⟨⟨?_, ?_, fun i hi => ?_⟩, ?_, ?_⟩, fun u v huv => ?_, fun u v huv => ?_,
    fun u v u' v' huv huv' hs w hw hw' => ?_, fun u v huv w hw ⟨k, hk⟩ => ?_⟩ (fun w => ?_) ?_⟩
  · intro h0
    exact (hS.track u v huv).ne_nil (by rw [← hP u v huv, h0, List.map_nil])
  · exact List.Nodup.of_map _ (hP u v huv ▸ (hS.track u v huv).nodup)
  · refine ⟨u, v, huv, ?_⟩
    rw [← hP u v huv, trackEdges_map]
    exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  · refine Option.map_injective Subtype.val_injective ?_
    rw [← List.head?_map, hP u v huv, (hS.track u v huv).head?_eq, Option.map_some]
  · refine Option.map_injective Subtype.val_injective ?_
    rw [← List.getLast?_map, hP u v huv, (hS.track u v huv).getLast?_eq, Option.map_some]
  · have h := hS.len u v huv
    rwa [← hP u v huv, pathLength, List.length_map] at h
  · refine List.map_injective_iff.mpr Subtype.val_injective ?_
    rw [hP v u huv.symm, List.map_reverse, hP u v huv, hS.rev u v huv]
  · exact hS.disj u v u' v' huv huv' hs w ((hint huv).mp hw) ((hmem huv').mp hw')
  · exact hS.new u v huv w ((hint huv).mp hw) ⟨k, congrArg Subtype.val hk⟩
  · exact w.property.imp (fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu.symm⟩) fun ⟨u, v, huv, hw⟩ =>
      ⟨u, v, huv, (hmem huv).mpr hw⟩
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      rintro ⟨u, v, huv, he⟩
      refine ⟨u, v, huv, ?_⟩
      rwa [← hP u v huv, trackEdges_map, ← Sym2.map_mk,
        (Sym2.map.injective Subtype.val_injective).mem_set_image] at he

/-- The subgraph spanned by the branch-vertices and the tracks is a subdivision of `J`. -/
theorem SubdivWitness.isSubdivision_subgraph (hS : SubdivWitness J H ι T) :
    IsSubdivision J hS.subgraph.coe :=
  have ⟨P, _, hP⟩ := hS.exists_isSubdivisionWith_subgraph
  ⟨_, P, hP⟩

/-- The graph `J` is a topological minor of `H` if and only if some subgraph of `H` is a subdivision
of `J`. -/
theorem isTopologicalMinor_iff_exists_subgraph_isSubdivision :
    J.IsTopologicalMinor H ↔ ∃ S : H.Subgraph, IsSubdivision J S.coe := by
  refine ⟨fun h => ?_, fun ⟨S, ι, T, hS⟩ => ?_⟩
  · obtain ⟨ι, T, hS⟩ := isTopologicalMinor_iff_exists_subdivWitness.mp h
    exact ⟨hS.subgraph, hS.isSubdivision_subgraph⟩
  · exact .trans ⟨ι, hS.isTopologicalMinorModel⟩ (SimpleGraph.Copy.isTopologicalMinor S.coeCopy)

end PaperLib.PerfectGraph

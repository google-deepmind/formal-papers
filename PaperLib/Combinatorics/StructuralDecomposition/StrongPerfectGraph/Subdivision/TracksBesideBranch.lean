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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.ThreeTracksFromEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Tracks beside a branch

Let `H` be a cyclically 3-connected graph, let `B` be a branch of `H` from `c₁` to `c₂`, and let `e`
and `f` be two edges at `c₁` that are not on `B`. This file finds two tracks from `c₁` to `c₂` that
start with `e` and `f`, so that `B` and the two tracks meet only at `c₁` and `c₂`.

## Main results

* `CyclicallyThreeConnected.exists_two_tracks_beside_branch`: the two tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Let `B` be a branch from `c₁` to `c₂` of a cyclically 3-connected graph, and let `e` and `f` be
distinct edges at `c₁` that are not on `B`. Then there are two tracks from `c₁` to `c₂`, one through
`e` and one through `f`, such that `B` and these tracks pairwise meet only at `c₁` and `c₂`. -/
theorem CyclicallyThreeConnected.exists_two_tracks_beside_branch (hc3 : CyclicallyThreeConnected H)
    {B : List W} {c₁ c₂ : W} (hB : IsBranch H B) (hBf : IsTrackFrom H B c₁ c₂) {e f : Sym2 W}
    (he : e ∈ H.incidenceSet c₁) (hf : f ∈ H.incidenceSet c₁) (hef : e ≠ f) (heB : e ∉ trackEdges B)
    (hfB : f ∉ trackEdges B) : ∃ P Q : List W, IsTrackFrom H P c₁ c₂ ∧ IsTrackFrom H Q c₁ c₂ ∧
      e ∈ trackEdges P ∧ f ∈ trackEdges Q ∧ (∀ z ∈ P, z ∈ Q → z = c₁ ∨ z = c₂) ∧
      (∀ z ∈ P, z ∈ B → z = c₁ ∨ z = c₂) ∧ ∀ z ∈ Q, z ∈ B → z = c₁ ∨ z = c₂ := by
  have hB2 := hc3.two_le_length_of_isBranch hB
  obtain ⟨n, J, hJ, ι, T, hT⟩ := hc3
  have hS := hT.toSubdivWitness
  obtain ⟨u, v, huv, rfl, rfl, rfl⟩ :=
    hT.exists_eq_track_of_isBranch hJ.three_le_ncard_neighborSet hB hB2 hBf
  obtain ⟨x, hx, hex⟩ := hT.edge_at_embedded_vertex he.1 he.2
  obtain ⟨y, hy, hfy⟩ := hT.edge_at_embedded_vertex hf.1 hf.2
  have hxv : x ≠ v := fun h => heB (h ▸ hex)
  have hyv : y ≠ v := fun h => hfB (h ▸ hfy)
  have hxy : x ≠ y := by
    rintro rfl
    exact hef ((hS.track u x hx).edge_eq_of_first_mem hex hfy he.2 hf.2)
  obtain ⟨P, Q, hP, hQ, hPx, hQy, hPQ⟩ :=
    exists_two_tracks_beside_edge hJ huv.ne hx hy hxv hyv hxy
  obtain ⟨P, rfl⟩ := List.head?_eq_some_iff.mp hPx
  obtain ⟨Q, rfl⟩ := List.head?_eq_some_iff.mp hQy
  have hmeet : ∀ z ∈ u :: x :: P, z ∈ u :: y :: Q → z = u ∨ z = v := fun z hz hz' =>
    or_iff_not_imp_left.mpr fun h =>
      hPQ z ((List.mem_cons.mp hz).resolve_left h) ((List.mem_cons.mp hz').resolve_left h)
  have hoff : ∀ {w : Fin n} {R : List (Fin n)}, IsTrackFrom J (u :: w :: R) u v → w ≠ v →
      s(u, v) ∉ trackEdges (u :: w :: R) := fun hR hwv =>
    hR.ends_edge_notMem (Nat.succ_le_succ (hR.tail.two_le_length_iff.mpr hwv))
  have hbase : ∀ {w : Fin n} {R : List (Fin n)}, IsTrackFrom J (u :: w :: R) u v → w ≠ v →
      ∀ z ∈ expandTracks ι T (u :: w :: R), z ∈ T u v → z = ι u ∨ z = ι v := fun hR hwv =>
    hS.expandTracks_pair huv ▸ hS.expandTracks_meet_only_ends hR (isTrackFrom_pair huv) (by simp)
      (Or.inl (hoff hR hwv))
  refine ⟨_, _, hS.isTrackFrom_expandTracks hP, hS.isTrackFrom_expandTracks hQ,
    (hS.mem_trackEdges_expandTracks hP.isTrackList.isChain).mpr
      ⟨u, x, trackEdges_cons_cons u x P ▸ Or.inl rfl, hx, hex⟩,
    (hS.mem_trackEdges_expandTracks hQ.isTrackList.isChain).mpr
      ⟨u, y, trackEdges_cons_cons u y Q ▸ Or.inl rfl, hy, hfy⟩,
    hS.expandTracks_meet_only_ends hP hQ hmeet (Or.inl (hoff hP hxv)), hbase hP hxv, hbase hQ hyv⟩

end PaperLib.PerfectGraph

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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Deleting a branch keeps the graph connected

In a cyclically 3-connected graph `H`, deleting all vertices of a branch leaves a connected set. The
branch comes from an edge `ab` of a 3-connected graph `J`. Every other vertex of `J` gives a
branch-vertex that survives, any two of these are joined because `J` minus `a` and `b` is connected,
and every other subdividing track survives whole.

## Main results

* `CyclicallyThreeConnected.connectedSet_compl_of_isBranch`: the vertices off a branch form a
  connected set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- In a cyclically 3-connected graph, the vertices that are not on a given branch form a connected
set. -/
theorem CyclicallyThreeConnected.connectedSet_compl_of_isBranch {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H)
    {q : List W} (hq : IsBranch H q) :
    ConnectedSet H ({x : W | x ∈ q}ᶜ) := by
  have hq2 := hc3.two_le_length_of_isBranch hq
  obtain ⟨M, J, hJ, ι, T, hS⟩ := hc3
  obtain ⟨a, b, hab, hE⟩ :=
    hS.exists_trackEdges_eq_of_isBranch hJ.three_le_ncard_neighborSet hq hq2
  -- the branch has the same vertices as the track `T a b`
  have hX : {x : W | x ∈ q}ᶜ = {x : W | x ∉ T a b} := by
    ext z
    exact not_congr ⟨mem_of_trackEdges_subset hq2 hE.le,
      mem_of_trackEdges_subset (hS.toSubdivWitness.two_le_track_length hab) hE.ge⟩
  rw [hX]
  have hιa : ι a ∈ T a b := List.mem_of_head? (hS.track a b hab).head?_eq
  have hιb : ι b ∈ T a b := List.mem_of_getLast? (hS.track a b hab).getLast?_eq
  -- every vertex off the track reaches the image of a vertex of `J`
  have hreach : ∀ z ∉ T a b, ∃ c, ReachableIn H {x : W | x ∉ T a b} z (ι c) := by
    intro z hz
    rcases hS.cover z with ⟨c, rfl⟩ | ⟨c, d, hcd, hint⟩
    · exact ⟨c, .refl hz⟩
    have hne : s(c, d) ≠ s(a, b) := fun h =>
      hz (hS.toSubdivWitness.mem_track_of_sym2_eq hcd h (interior_subset hint))
    rcases (hS.track c d hcd).reachableIn_or_reachableIn (X := {x : W | x ∉ T a b})
        (fun x hx y hy => by_contra fun hxy => hne
        (hS.toSubdivWitness.same_original_edge_of_two_common hcd hab hxy hx.1 hy.1 (not_not.mp hx.2)
        (not_not.mp hy.2))) (interior_subset hint) hz with h | h
    exacts [⟨c, h⟩, ⟨d, h⟩]
  -- a track between two vertices other than `a` and `b` does not meet `T a b`
  have hedge : ∀ c ∉ ({a, b} : Set (Fin M)), ∀ d ∉ ({a, b} : Set (Fin M)), J.Adj c d →
      ReachableIn H {x : W | x ∉ T a b} (ι c) (ι d) := by
    intro c hc d hd hcd
    refine (hS.track c d hcd).reachableIn fun w hw hwT => ?_
    have hne : s(a, b) ≠ s(c, d) := fun h =>
      (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left a b)).elim (fun h => hc (Or.inl h.symm))
        fun h => hd (Or.inl h.symm)
    rcases (hS.track a b hab).eq_or_eq_of_notMem_interior hwT
      (fun h => hS.disj a b c d hab hcd hne w h hw) with rfl | rfl
    · exact (hS.eq_or_eq_of_mem hcd hw).elim (fun h => hc (Or.inl h.symm))
        fun h => hd (Or.inl h.symm)
    · exact (hS.eq_or_eq_of_mem hcd hw).elim (fun h => hc (Or.inr h.symm))
        fun h => hd (Or.inr h.symm)
  have hend : ∀ c, ι c ∉ T a b → c ∉ ({a, b} : Set (Fin M)) := by
    rintro c hc (rfl | rfl)
    exacts [hc hιa, hc hιb]
  refine connectedSet_of_forall_reachableIn fun u hu v hv => ?_
  obtain ⟨c, hc⟩ := hreach u hu
  obtain ⟨d, hd⟩ := hreach v hv
  refine hc.trans (.trans ?_ hd.symm)
  exact reachableIn_of_deleted hJ ι (A := {a, b}) (E := ∅)
    (by simpa using (encard_pair_le_two a b).trans_lt (by norm_num))
    (fun c hc h => (hS.eq_or_eq_of_mem hab h).elim (fun h => hc (Or.inl h)) fun h => hc (Or.inr h))
    (fun c hc d hd hcd _ => hedge c hc d hd hcd) (hend c hc.mem_right) (hend d hd.mem_right)

end PaperLib.PerfectGraph

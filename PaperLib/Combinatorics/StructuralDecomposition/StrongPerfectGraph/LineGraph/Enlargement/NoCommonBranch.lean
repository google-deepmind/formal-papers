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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchFreeSide
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.PairComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import Mathlib.Tactic.TypeStar

/-!
# Two vertices on no common branch

Let `a` and `b` be two vertices of a cyclically 3-connected graph that lie on no common branch. This
file shows that they are far apart in two ways. If they are nonadjacent, then some track between
them has length at least three. If moreover every other vertex is a branch-vertex, then adding the
edge `ab` gives a 3-connected graph. The first fact fixes the parity of a new track between `a` and
`b`, and the second one gives the skeleton of an enlargement.

## Main results

* `CyclicallyThreeConnected.exists_long_track`: the long track
* `CyclicallyThreeConnected.isVertexConnected_sup_edge`: the graph with the new edge is 3-connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Finite W]

/-- Let `H` be cyclically 3-connected, and let `a` and `b` lie on no common branch. Then
there is a track from `a` to `b` of length at least three. -/
theorem CyclicallyThreeConnected.exists_long_track {H : SimpleGraph W}
    (hc : CyclicallyThreeConnected H) {a b : W} (hnb : ¬ ∃ q, IsBranch H q ∧ a ∈ q ∧ b ∈ q) :
    ∃ q, IsTrackFrom H q a b ∧ 3 ≤ pathLength q := by
  obtain ⟨hab, hnadj⟩ := hc.ne_and_not_adj_of_no_common_branch hnb
  have hdeg := hc.two_le_ncard_neighborSet
  obtain ⟨y, hy⟩ : (H.neighborSet b).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by have := hdeg b; omega)
  obtain ⟨x, hx, hxy⟩ := Set.exists_ne_of_one_lt_ncard
    (s := H.neighborSet a) (by have := hdeg a; omega) y
  have hxs : x ∈ ({a, b} : Set W)ᶜ := by
    rintro (h | h)
    · exact hx.ne h.symm
    · exact hnadj (h ▸ hx)
  have hys : y ∈ ({a, b} : Set W)ᶜ := by
    rintro (h | h)
    · exact hnadj (h ▸ hy.symm)
    · exact hy.ne h.symm
  obtain ⟨q, hq, hqs⟩ := ConnectedSet.exists_isTrackFrom
    (hc.connectedSet_compl_pair_of_no_common_branch hnb) hxs hys
  have ha : a ∉ q := fun h => hqs a h (Or.inl rfl)
  have hb : b ∉ q := fun h => hqs b h (Or.inr rfl)
  have hq2 : 2 ≤ q.length := hq.two_le_length_iff.mpr hxy
  exact ⟨_, hq.cons_concat hx hy.symm ha hb hab, by grind [pathLength]⟩

/-- Let `B` be cyclically 3-connected, and let `a` and `b` lie on no common branch. Suppose every
other vertex of `B` is a branch-vertex. Then `B` with the edge `ab` added is 3-connected. Deleting
at most two vertices leaves the branch-vertices connected, and a remaining component would lie
inside one branch together with `a` and `b`. -/
theorem CyclicallyThreeConnected.isVertexConnected_sup_edge {B : SimpleGraph W}
    (hc : CyclicallyThreeConnected B) {a b : W}
    (hcover : ∀ v, v ∈ branchVertices B ∨ v = a ∨ v = b)
    (hnb : ¬ ∃ q, IsBranch B q ∧ a ∈ q ∧ b ∈ q) :
    (B ⊔ SimpleGraph.edge a b).IsVertexConnected 3 := by
  classical
  have hab := (hc.ne_and_not_adj_of_no_common_branch hnb).1
  let C := B ⊔ SimpleGraph.edge a b
  have hCab : C.Adj a b := Or.inr (by simp [SimpleGraph.edge_adj, hab])
  have hbranch : 3 < (branchVertices B).ncard := by
    obtain ⟨n, J, hJ, ι, T, hT⟩ := hc
    rw [branch_eq_range hJ hT, Set.ncard_range_of_injective hT.inj]
    exact hJ.add_one_le_natCard
  refine SimpleGraph.isVertexConnected_iff.mpr ⟨?_, fun S hS => ?_⟩
  · rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hbranch.trans_le (Set.ncard_le_card _)
  replace hS : S.ncard < 3 := by
    rw [← S.toFinite.cast_ncard_eq] at hS
    exact_mod_cast hS
  have hS2 : S.encard ≤ 2 := by
    rw [← S.toFinite.cast_ncard_eq]
    exact_mod_cast Nat.le_of_lt_succ hS
  obtain ⟨z, hzb, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (hS.trans hbranch)
  refine connectedSet_of_reachableIn (b := z) fun x hx => ?_
  by_contra hxz
  -- `E` is the set of vertices that do not reach the branch-vertex `z`
  let E : Set W := {v | v ∈ Sᶜ ∧ ¬ ReachableIn C Sᶜ v z}
  have hxE : x ∈ E := ⟨hx, hxz⟩
  have hclosed : ∀ v ∈ E, ∀ w ∈ Sᶜ, C.Adj v w → w ∈ E := fun v hv w hw hvw =>
    ⟨hw, fun h => hv.2 ((ReachableIn.of_adj hv.1 hw hvw).trans h)⟩
  have hnobranch : ∀ v ∈ E, v ∉ branchVertices B := fun v hv hvb =>
    hv.2 ((hc.reachableIn_compl hS2 hvb hzb hv.1 hz).mono le_sup_left subset_rfl)
  have hES : ∀ v ∈ E, ∀ w, C.Adj v w → w ∈ E ∪ S := fun v hv w hvw =>
    (em (w ∈ S)).elim Or.inr fun hw => Or.inl (hclosed v hv w hw hvw)
  have habES : a ∈ E ∪ S ∧ b ∈ E ∪ S := by
    rcases hcover x with h | h | h
    · exact (hnobranch x hxE h).elim
    · exact ⟨Or.inl (h ▸ hxE), hES a (h ▸ hxE) b hCab⟩
    · exact ⟨hES b (h ▸ hxE) a hCab.symm, Or.inl (h ▸ hxE)⟩
  obtain ⟨q, hq, hqs, -⟩ := branchless_side_contained B hc S E (Nat.le_of_lt_succ hS) ⟨x, hxE⟩
    (fun _ h => h.1) (fun v hv w hw hvw => hclosed v hv w hw (Or.inl hvw)) hnobranch
  exact hnb ⟨q, hq, hqs habES.1, hqs habES.2⟩

end PaperLib.PerfectGraph

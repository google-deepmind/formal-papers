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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.SmallSeparation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import Mathlib.Tactic.TypeStar

/-!
# Deleting two vertices of a cyclically 3-connected graph

Let `H` be cyclically 3-connected. If deleting two vertices `u, v` disconnects `H`, then one side,
together with `u` and `v`, lies in a branch. So if no branch contains both `u` and `v`, then the
other vertices form a connected set. The same holds if `uv` is an edge. Then `u` and `v` are
consecutive on the branch, so the side contains an end `b` of the branch. This is impossible, since
`b` has a neighbour off the branch.

## Main results

* `CyclicallyThreeConnected.connectedSet_compl_pair_of_no_common_branch`: deleting two vertices not
  in a common branch
* `CyclicallyThreeConnected.connectedSet_compl_pair_of_adj`: deleting the ends of an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Let `uv` be an edge of a cyclically 3-connected graph, and let `q` be a branch that contains
`u`, `v` and a nonempty set `P` with neither. Then some neighbour of `P` is not in `P ∪ {u, v}`.
Otherwise `P` contains an end `b` of `q`, and all neighbours of `b` lie on `q`. -/
private theorem false_of_closed_of_adj (hc3 : CyclicallyThreeConnected H) {u v : W}
    (huv : H.Adj u v) {P : Set W} (hP : P.Nonempty) (hPS : P ⊆ ({u, v} : Set W)ᶜ)
    (hcl : ∀ x ∈ P, ∀ y ∈ ({u, v} : Set W)ᶜ, H.Adj x y → y ∈ P) {q : List W} (hq : IsBranch H q)
    (hPq : P ∪ {u, v} ⊆ {x | x ∈ q}) : False := by
  obtain ⟨p, hp⟩ := hP
  have hfrom := hq.isTrackList.isTrackFrom (List.length_pos_of_mem (hPq (Or.inl hp)))
  -- `P` does not contain the first vertex of a branch through `u`, `v` and `P`
  have hend : ∀ {r : List W} {b b' : W}, IsBranch H r → IsTrackFrom H r b b' →
      P ∪ {u, v} ⊆ {x | x ∈ r} → b ∉ P := by
    intro r b b' hr hrb hPr hb
    obtain ⟨y, hyr, -, hby⟩ := hc3.exists_adj_notMem_of_isBranch hr hrb b
    exact hyr (hPr (or_iff_not_imp_right.mpr fun h => hcl b hb y h hby))
  -- cut `q` at `p`: the edge `uv` lies on one part, so the other part avoids `u` and `v`
  obtain ⟨A, R, hA, hR, hAR, -, hE, -⟩ := hfrom.exists_split (hPq (Or.inl hp))
  have hpu : p ≠ u ∧ p ≠ v := by simpa using hPS hp
  rcases hE.le (hc3.mem_trackEdges_of_adj hq (hPq (by simp)) (hPq (by simp)) huv) with h | h <;>
    obtain ⟨hu, hv⟩ := mem_of_mem_trackEdges h
  · refine hend hq.reverse hfrom.reverse (by simpa using hPq)
      ((hR.reachableIn fun z hz hzS => ?_).mem_of_closed hcl hp)
    rcases hzS with rfl | rfl
    exacts [hpu.1 (hAR z hu hz).symm, hpu.2 (hAR z hv hz).symm]
  · refine hend hq hfrom hPq ((hA.reachableIn fun z hz hzS => ?_).symm.mem_of_closed hcl hp)
    rcases hzS with rfl | rfl
    exacts [hpu.1 (hAR z hz hu).symm, hpu.2 (hAR z hz hv).symm]

variable [Finite W]

/-- If two vertices of a cyclically 3-connected graph are not in a common branch, then the other
vertices form a connected set. -/
theorem CyclicallyThreeConnected.connectedSet_compl_pair_of_no_common_branch
    (hc3 : CyclicallyThreeConnected H) {c₁ c₂ : W}
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) :
    ConnectedSet H ({c₁, c₂} : Set W)ᶜ := by
  by_contra hcon
  obtain ⟨C, hC, hne, x, hx, hxC⟩ := exists_isComponent_sdiff_nonempty hcon
  rcases hc3.exists_branch_of_closed (encard_pair_le_two c₁ c₂) hC.subset hne
    ⟨x, fun h => h.elim hxC hx⟩ (fun _ ha _ hb hab => hC.mem_of_adj ha hb hab) with
    ⟨q, hq, hV, -⟩ | ⟨q, hq, hV, -⟩
  · exact hnb ⟨q, hq, hV (by simp), hV (by simp)⟩
  · exact hnb ⟨q, hq, hV fun h => hC.subset h (by simp), hV fun h => hC.subset h (by simp)⟩

/-- Deleting the two ends of an edge of a cyclically 3-connected graph leaves a connected set. -/
theorem CyclicallyThreeConnected.connectedSet_compl_pair_of_adj (hc3 : CyclicallyThreeConnected H)
    {u v : W} (huv : H.Adj u v) : ConnectedSet H ({u, v} : Set W)ᶜ := by
  by_contra hcon
  obtain ⟨C, hC, hne, x, hx, hxC⟩ := exists_isComponent_sdiff_nonempty hcon
  have hcl : ∀ a ∈ C, ∀ b ∈ ({u, v} : Set W)ᶜ, H.Adj a b → b ∈ C :=
    fun _ ha _ hb hab => hC.mem_of_adj ha hb hab
  rcases hc3.exists_branch_of_closed (encard_pair_le_two u v) hC.subset hne
    ⟨x, fun h => h.elim hxC hx⟩ hcl with ⟨q, hq, hV, -⟩ | ⟨q, hq, hV, -⟩
  · exact false_of_closed_of_adj hc3 huv hne hC.subset hcl hq hV
  · refine false_of_closed_of_adj hc3 huv (P := {u, v}ᶜ \ C) ⟨x, hx, hxC⟩ Set.sdiff_subset
      (fun a ha b hb hab => ⟨hb, fun h => ha.2 (hcl b h a ha.1 hab.symm)⟩) hq fun y hy => hV ?_
    exact hy.elim (fun h => h.2) fun h h' => hC.subset h' h

end PaperLib.PerfectGraph

/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# No cross track gives a subdivision of `K₄`

Let `P` and `Q` be disjoint tracks with at least three vertices in a cyclically 3-connected graph
`H`, with both ends of `P` adjacent to both ends of `Q`. Suppose every track from `P` to `Q` uses
one of those four edges. This file shows that `H` is then a subdivision of `K₄`.

Let `P` run from `x` to `y` and `Q` from `z` to `w`. Any other branch-vertex `v` still reaches `z`
after `x` and `y` are deleted, and still reaches `x` after `z` and `w` are deleted. Neither
connection uses one of the four edges, so together they join `x` to `z` without these edges, which
is impossible. So `x, y, z, w` are the only branch-vertices, and a 3-connected graph with four
vertices is `K₄`.

## Main results

* `CyclicallyThreeConnected.isSubdivision_k4_of_no_cross_track`: the subdivision of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `H` be cyclically 3-connected, and let `P` and `Q` be disjoint tracks with at least three
vertices each whose ends are joined by four edges. If every track from `P` to `Q` uses one of these
four edges, then `H` is a subdivision of `K₄`. -/
theorem CyclicallyThreeConnected.isSubdivision_k4_of_no_cross_track {W : Type*} {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) {P Q : List W} {x y z w : W} (h : EndsJoined H P Q x y z w)
    (hno : ∀ (R : List W) (a b : W), IsTrackFrom H R a b → a ∈ P → b ∈ Q →
      ∃ p ∈ ({x, y} : Set W), ∃ q ∈ ({z, w} : Set W), s(p, q) ∈ trackEdges R) :
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) H := by
  have hxy : x ≠ y := h.left.two_le_length_iff.mp (by have := h.left_len; omega)
  have hzw : z ≠ w := h.right.two_le_length_iff.mp (by have := h.right_len; omega)
  -- the first vertices are branch-vertices, since they also have a neighbour on their own track
  have hb : ∀ {P Q : List W} {x y z w : W}, EndsJoined H P Q x y z w → z ≠ w →
      x ∈ branchVertices H := by
    intro P Q x y z w h hzw
    obtain ⟨v, l, rfl, hv⟩ := h.left.exists_eq_cons_cons
      (h.left.two_le_length_iff.mp (by have := h.left_len; omega))
    exact mem_branchVertices_of_three_adj hv h.adj₁₁ h.adj₁₂
      (fun he => h.disjoint (a := v) (by simp) (he ▸ List.mem_of_mem_head? h.right.head?_eq))
      (fun he => h.disjoint (a := v) (by simp) (he ▸ List.mem_of_getLast? h.right.getLast?_eq)) hzw
  have hxb := hb h hzw
  have hzb := hb h.symm hxy
  -- `E` is the set of the four edges, and `x` does not reach `z` without them
  let E : Set (Sym2 W) := {e | ∃ p ∈ ({x, y} : Set W), ∃ q ∈ ({z, w} : Set W), s(p, q) = e}
  have hnot : ¬ ReachableIn (H.deleteEdges E) Set.univ x z := by
    intro hr
    obtain ⟨R, hR, -⟩ := hr.exists_isTrackFrom
    obtain ⟨p, hp, q, hq, he⟩ := hno R x z (hR.mono (H.deleteEdges_le E))
      (List.mem_of_mem_head? h.left.head?_eq) (List.mem_of_mem_head? h.right.head?_eq)
    exact (SimpleGraph.deleteEdges_adj.mp (hR.isTrackList.trackEdges_subset_edgeSet he)).2
      ⟨p, hp, q, hq, rfl⟩
  -- a connection that avoids an end of each of the four edges does not use them
  have hlift : ∀ {a b : W} {S : Set W}, (∀ e ∈ E, ∃ c ∈ e, c ∈ S) → ReachableIn H Sᶜ a b →
      ReachableIn (H.deleteEdges E) Set.univ a b := by
    intro a b S hS h
    refine h.map id (fun _ _ => Set.mem_univ _) fun c hc d hd hcd => .of_adj (Set.mem_univ _)
      (Set.mem_univ _) (SimpleGraph.deleteEdges_adj.mpr ⟨hcd, fun he => ?_⟩)
    obtain ⟨t, ht, htS⟩ := hS _ he
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    exacts [hc htS, hd htS]
  have hcover : ∀ v ∈ branchVertices H, v = x ∨ v = y ∨ v = z ∨ v = w := by
    intro v hv
    by_contra! hne
    obtain ⟨hvx, hvy, hvz, hvw⟩ := hne
    have hvz' : ReachableIn H ({x, y} : Set W)ᶜ v z :=
      hc3.reachableIn_compl (encard_pair_le_two x y) hv hzb (not_or.mpr ⟨hvx, hvy⟩)
        (not_or.mpr ⟨h.adj₁₁.ne', h.adj₂₁.ne'⟩)
    have hvx' : ReachableIn H ({z, w} : Set W)ᶜ v x :=
      hc3.reachableIn_compl (encard_pair_le_two z w) hv hxb (not_or.mpr ⟨hvz, hvw⟩)
        (not_or.mpr ⟨h.adj₁₁.ne, h.adj₁₂.ne⟩)
    refine hnot ((hlift ?_ hvx').symm.trans (hlift ?_ hvz'))
    · rintro _ ⟨p, -, q, hq, rfl⟩
      exact ⟨q, Sym2.mem_mk_right p q, hq⟩
    · rintro _ ⟨p, hp, q, -, rfl⟩
      exact ⟨p, Sym2.mem_mk_left p q, hp⟩
  obtain ⟨n, J, hJ, ι, T, hS⟩ := hc3
  obtain ⟨e⟩ := hJ.nonempty_iso_top_of_injective hS.inj fun u => hcover _
    (hS.toSubdivWitness.range_subset_branchVertices hJ.three_le_ncard_neighborSet ⟨u, rfl⟩)
  exact IsSubdivision.of_iso_base e ⟨ι, T, hS⟩

end PaperLib.PerfectGraph
